// Real-upstream white-box translation unit for ggml/src/ggml-rpc/ggml-rpc.cpp (5ceda6d).
// Standard & ggml headers are included cleanly BEFORE exposing rpc_server private members
// strictly to this white-box harness TU (zero edits to third_party/llama.cpp).

#include "whitebox_api.h"

#include "ggml-rpc.h"
#include "ggml-impl.h"
#include "ggml-backend-impl.h"
#include "ggml-cpp.h"
#include "transport.h"
#include "log.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cinttypes>
#include <condition_variable>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <future>
#include <memory>
#include <mutex>
#include <optional>
#include <queue>
#include <string>
#include <thread>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#define private public
#include "ggml-rpc.cpp"
#undef private

namespace cc_wb {

bool wb_rpc_check_region(
    bool tensor_valid,
    uint64_t tensor_nbytes,
    uint64_t offset,
    uint64_t size,
    uint64_t n_copies,
    uint64_t stride) {
    if (!tensor_valid) {
        return rpc_check_region("set_tensor", nullptr, offset, size, n_copies, stride);
    }
    ggml_init_params params{
        /*.mem_size   =*/ ggml_tensor_overhead() * 4,
        /*.mem_buffer =*/ nullptr,
        /*.no_alloc   =*/ true,
    };
    ggml_context * ctx = ggml_init(params);
    if (!ctx) {
        return false;
    }
    ggml_tensor * t = ggml_new_tensor_1d(ctx, GGML_TYPE_I8, static_cast<int64_t>(tensor_nbytes));
    ggml_backend_buffer dummy_buf{};
    std::vector<uint8_t> backing(static_cast<size_t>(std::max<uint64_t>(1, tensor_nbytes)), 0);
    t->buffer = &dummy_buf;
    t->data = backing.data();
    const bool ok = rpc_check_region("set_tensor", t, offset, size, n_copies, stride);
    ggml_free(ctx);
    return ok;
}

bool wb_rpc_set_tensor_hdr_check(uint64_t input_size) {
    rpc_server srv({}, nullptr);
    socket_ptr null_sock;
    // When input_size < sizeof(rpc_msg_set_tensor_req), real rpc_server::set_tensor
    // rejects immediately BEFORE dereferencing sock (ggml-rpc.cpp:2095).
    if (input_size < sizeof(rpc_msg_set_tensor_req)) {
        return srv.set_tensor(null_sock, input_size);
    }
    return true;
}

bool wb_rpc_tensor_nbytes_check(
    uint32_t type,
    const uint32_t ne[4],
    const uint32_t nb[4],
    uint64_t & out_nbytes) {
    rpc_tensor wt{};
    wt.type = type;
    for (int i = 0; i < GGML_MAX_DIMS; ++i) {
        wt.ne[i] = ne[i];
        wt.nb[i] = nb[i];
    }
    return rpc_tensor_nbytes(wt, out_nbytes);
}

bool wb_rpc_check_node_op(uint32_t op_id) {
    if (op_id >= GGML_OP_COUNT) {
        return false;
    }
    ggml_init_params params{
        /*.mem_size   =*/ ggml_tensor_overhead() * 4,
        /*.mem_buffer =*/ nullptr,
        /*.no_alloc   =*/ true,
    };
    ggml_context * ctx = ggml_init(params);
    if (!ctx) {
        return false;
    }
    ggml_tensor * node = ggml_new_tensor_1d(ctx, GGML_TYPE_F32, 4);
    ggml_backend_buffer dummy_buf{};
    float backing[4] = {0, 0, 0, 0};
    node->buffer = &dummy_buf;
    node->data = backing;
    node->op = static_cast<ggml_op>(op_id);
    const bool ok = rpc_check_node(node);
    ggml_free(ctx);
    return ok;
}

bool wb_rpc_eval_graph_node(
    uint64_t id,
    uint32_t op_id,
    uint32_t cur_idx,
    uint32_t n_tensors,
    uint32_t src_idx,
    bool has_buf,
    bool has_data,
    bool has_src,
    bool is_duplicate_id) {
    if (cur_idx >= n_tensors) {
        return false;
    }

    rpc_server srv({}, nullptr);
    ggml_backend_buffer_type_t cpu_buft = ggml_backend_cpu_buffer_type();
    ggml_backend_buffer_t real_buf = ggml_backend_buft_alloc_buffer(cpu_buft, 4096);
    if (!real_buf) {
        return false;
    }
    srv.buffers.insert(real_buf);
    const uint64_t buf_handle = reinterpret_cast<uint64_t>(real_buf);
    const uint64_t buf_base = reinterpret_cast<uint64_t>(ggml_backend_buffer_get_base(real_buf));

    std::vector<rpc_tensor> wire_list(n_tensors);
    std::memset(wire_list.data(), 0, wire_list.size() * sizeof(rpc_tensor));

    for (uint32_t i = 0; i < n_tensors; ++i) {
        rpc_tensor & w = wire_list[i];
        w.id = 10000ULL + i;
        w.type = GGML_TYPE_F32;
        w.ne[0] = 4; w.ne[1] = 1; w.ne[2] = 1; w.ne[3] = 1;
        w.nb[0] = 4; w.nb[1] = 16; w.nb[2] = 16; w.nb[3] = 16;
        w.op = GGML_OP_NONE;
        w.buffer = buf_handle;
        w.data = buf_base;
        std::snprintf(w.name, sizeof(w.name), "t%u", i);
    }

    if (is_duplicate_id && cur_idx > 0) {
        wire_list[0].id = id;
    }

    rpc_tensor & cur = wire_list[cur_idx];
    cur.id = id;
    cur.op = op_id;
    cur.buffer = has_buf ? buf_handle : 0;
    cur.data = has_data ? buf_base : 0;
    if (has_buf && !has_data) {
        // A server-allocated buffer with null data pointer is valid in deserialize_tensor
        // only when nbytes == 0 (zero-element tensor, ggml-rpc.cpp:2013).
        cur.ne[0] = 0;
        cur.nb[1] = 0; cur.nb[2] = 0; cur.nb[3] = 0;
    } else if (!has_buf && !has_data) {
        cur.ne[0] = 0;
        cur.nb[1] = 0; cur.nb[2] = 0; cur.nb[3] = 0;
    }
    if (has_src) {
        if (src_idx < cur_idx) {
            cur.src[0] = wire_list[src_idx].id;
        } else if (src_idx < n_tensors) {
            cur.src[0] = wire_list[src_idx].id;
            if (src_idx == cur_idx) {
                // Forward/self ref to an unseen tensor id (not yet inserted before cur_idx)
                cur.src[0] = 888888ULL;
            }
        } else {
            cur.src[0] = 999999ULL;
        }
    }

    ggml_init_params gparams{
        /*.mem_size   =*/ ggml_tensor_overhead() * (static_cast<size_t>(n_tensors) + 2),
        /*.mem_buffer =*/ nullptr,
        /*.no_alloc   =*/ true,
    };
    ggml_context * ctx = ggml_init(gparams);
    std::vector<ggml_tensor *> created;
    std::unordered_map<uint64_t, uint32_t> tensor_idx;

    bool ok = srv.deserialize_tensors(ctx, wire_list.data(), n_tensors, created, tensor_idx);
    if (ok && cur_idx < created.size() && created[cur_idx] != nullptr) {
        ok = ok && rpc_check_node(created[cur_idx]);
    }

    ggml_free(ctx);
    // srv.~rpc_server() frees all buffers in srv.buffers automatically
    return ok;
}

} // namespace cc_wb
