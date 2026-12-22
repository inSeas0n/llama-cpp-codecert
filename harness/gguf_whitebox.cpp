// Real-upstream white-box translation unit for ggml/src/gguf.cpp (5ceda6d).
// Standard headers are included before bracketing SIZE_MAX so only gguf.cpp's own
// SIZE_MAX overflow guards observe g_gguf_size_max (defaults to real SIZE_MAX = UINT64_MAX).

#include "whitebox_api.h"

#include "ggml.h"
#include "ggml-backend.h"
#include "ggml-impl.h"
#include "gguf.h"

#include <algorithm>
#include <cerrno>
#include <cinttypes>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <new>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
static constexpr size_t kRealSizeMax = std::numeric_limits<size_t>::max();
static size_t g_gguf_size_max = kRealSizeMax;
} // namespace

#undef SIZE_MAX
#define SIZE_MAX (g_gguf_size_max)

#include "gguf.cpp"

#undef SIZE_MAX
#define SIZE_MAX (std::numeric_limits<size_t>::max())

namespace cc_wb {

size_t wb_sizeof_gguf_tensor_info() {
    return sizeof(gguf_tensor_info);
}

size_t wb_sizeof_gguf_kv() {
    return sizeof(gguf_kv);
}

GgufSizeMaxGuard::GgufSizeMaxGuard(size_t val) : prev(g_gguf_size_max) {
    g_gguf_size_max = val;
}

GgufSizeMaxGuard::~GgufSizeMaxGuard() {
    g_gguf_size_max = prev;
}

namespace {

struct VirtualStrStream {
    uint64_t cur_off;
    uint64_t str_len;
    uint64_t file_len;
    const std::vector<uint8_t> * payload;
    bool zero_fill_large;
};

static size_t virtual_str_cb(void * ud, void * out, uint64_t offset, size_t len) {
    auto * st = static_cast<VirtualStrStream *>(ud);
    if (offset >= st->file_len) {
        return 0;
    }
    const uint64_t avail = st->file_len - offset;
    const size_t to_read = static_cast<size_t>(std::min<uint64_t>(len, avail));
    auto * dst = static_cast<uint8_t *>(out);
    uint8_t hdr[8];
    std::memcpy(hdr, &st->str_len, 8);

    // Fast path for huge synthetic string payload (>= cur_off + 8)
    if (st->zero_fill_large && offset >= st->cur_off + 8 && st->payload->empty()) {
        std::memset(dst, 'a', to_read);
        return to_read;
    }

    for (size_t i = 0; i < to_read; ++i) {
        const uint64_t pos = offset + i;
        if (pos >= st->cur_off && pos < st->cur_off + 8) {
            dst[i] = hdr[pos - st->cur_off];
        } else if (pos >= st->cur_off + 8) {
            const uint64_t pidx = pos - (st->cur_off + 8);
            if (pidx < st->payload->size()) {
                dst[i] = (*st->payload)[static_cast<size_t>(pidx)];
            } else {
                dst[i] = static_cast<uint8_t>('a');
            }
        } else {
            dst[i] = 0;
        }
    }
    return to_read;
}

struct VirtualArrStream {
    uint64_t total_len;
    bool probe_large_guards_only;
    bool callback_invoked = false;
};

static size_t virtual_arr_cb(void * ud, void * out, uint64_t offset, size_t len) {
    auto * st = static_cast<VirtualArrStream *>(ud);
    st->callback_invoked = true;
    if (st->probe_large_guards_only) {
        // Returning 0 stops the element loop on element 0 AFTER all pre-resize guards passed.
        return 0;
    }
    if (offset >= st->total_len) {
        return 0;
    }
    const size_t to_read = static_cast<size_t>(std::min<uint64_t>(len, st->total_len - offset));
    std::memset(out, 0, to_read);
    return to_read;
}

template <typename T>
static ArrayReadOutcome run_typed_array(const gguf_reader & gr, uint64_t n, VirtualArrStream & st) {
    ArrayReadOutcome res;
    std::vector<T> vec;
    res.ok = gr.read(vec, static_cast<size_t>(n));
    res.allocated_elems = vec.size();
    res.callback_invoked = st.callback_invoked;
    return res;
}

} // namespace

StrReadOutcome wb_gguf_read_str(
    uint64_t cur_off,
    uint64_t str_len,
    uint64_t file_len,
    const std::vector<uint8_t> & payload_bytes,
    bool zero_fill_large) {
    StrReadOutcome res;
    if (cur_off > file_len) {
        return res;
    }
    VirtualStrStream st{cur_off, str_len, file_len, &payload_bytes, zero_fill_large};
    const uint64_t remain = file_len - cur_off;
    const gguf_reader gr(virtual_str_cb, &st, 16ULL * 1024ULL * 1024ULL, cur_off, remain);
    std::string dst;
    res.ok = gr.read(dst);
    res.allocated_size = dst.size();
    if (dst.size() <= 4096) {
        res.value = std::move(dst);
    }
    return res;
}

ArrayReadOutcome wb_gguf_read_array(
    uint32_t elem_type,
    uint64_t n,
    uint64_t nbytes_remain,
    size_t size_max,
    bool probe_large_guards_only) {
    GgufSizeMaxGuard guard(size_max);
    VirtualArrStream st{nbytes_remain, probe_large_guards_only, false};
    const gguf_reader gr(virtual_arr_cb, &st, 1024ULL * 1024ULL, 0, nbytes_remain);
    switch (elem_type) {
        case GGUF_TYPE_UINT8:   return run_typed_array<uint8_t>(gr, n, st);
        case GGUF_TYPE_INT8:    return run_typed_array<int8_t>(gr, n, st);
        case GGUF_TYPE_UINT16:  return run_typed_array<uint16_t>(gr, n, st);
        case GGUF_TYPE_INT16:   return run_typed_array<int16_t>(gr, n, st);
        case GGUF_TYPE_UINT32:  return run_typed_array<uint32_t>(gr, n, st);
        case GGUF_TYPE_INT32:   return run_typed_array<int32_t>(gr, n, st);
        case GGUF_TYPE_FLOAT32: return run_typed_array<float>(gr, n, st);
        case GGUF_TYPE_BOOL:    return run_typed_array<bool>(gr, n, st);
        case GGUF_TYPE_STRING:  return run_typed_array<std::string>(gr, n, st);
        case GGUF_TYPE_UINT64:  return run_typed_array<uint64_t>(gr, n, st);
        case GGUF_TYPE_INT64:   return run_typed_array<int64_t>(gr, n, st);
        case GGUF_TYPE_FLOAT64: return run_typed_array<double>(gr, n, st);
        default:                return ArrayReadOutcome{};
    }
}

bool wb_gguf_strides_monotonic(const gguf_context * ctx, size_t tensor_idx) {
    if (!ctx || tensor_idx >= ctx->info.size()) {
        return false;
    }
    const auto & t = ctx->info[tensor_idx].t;
    return t.nb[0] > 0 && t.nb[0] <= t.nb[1] && t.nb[1] <= t.nb[2] && t.nb[2] <= t.nb[3];
}

size_t wb_gguf_data_size(const gguf_context * ctx) {
    return ctx ? ctx->size : 0;
}

} // namespace cc_wb
