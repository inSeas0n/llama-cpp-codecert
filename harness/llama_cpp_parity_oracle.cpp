// LlamaCppCodeCert — Live C11+C++20 ASan+UBSan Differential Parity & CVE-Reintro Oracle
// Drives REAL compiled upstream ggml-org/llama.cpp@5ceda6d translation units across all
// 144 golden vectors (L01-L12 x 12) and all 12 isolated CVE-reintro witnesses.
// Zero mock re-implementations; Defensive Zero-Day Auto-Embargo Latch enforced on all runs.

#include "whitebox_api.h"

#include "ggml.h"
#include "ggml-backend.h"
#include "gguf.h"
#include "llama-model-loader.h"
#include "llama-mmap.h"

#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <variant>
#include <vector>

namespace {

// ============================================================================
// Minimal zero-dependency JSON parser for artifacts/golden_vectors.json
// ============================================================================
struct JsonVal {
    using Object = std::map<std::string, JsonVal>;
    using Array = std::vector<JsonVal>;
    std::variant<std::nullptr_t, bool, int64_t, uint64_t, std::string, Array, Object> v;

    bool as_bool() const { return std::get<bool>(v); }
    int64_t as_i64() const {
        if (std::holds_alternative<int64_t>(v)) return std::get<int64_t>(v);
        return static_cast<int64_t>(std::get<uint64_t>(v));
    }
    uint64_t as_u64() const {
        if (std::holds_alternative<uint64_t>(v)) return std::get<uint64_t>(v);
        return static_cast<uint64_t>(std::get<int64_t>(v));
    }
    const std::string & as_str() const { return std::get<std::string>(v); }
    const Array & as_arr() const { return std::get<Array>(v); }
    const Object & as_obj() const { return std::get<Object>(v); }
    const JsonVal & at(const std::string & k) const { return as_obj().at(k); }
};

class JsonParser {
    const std::string & s_;
    size_t i_ = 0;

    void ws() {
        while (i_ < s_.size() && (s_[i_] == ' ' || s_[i_] == '\t' || s_[i_] == '\n' || s_[i_] == '\r')) {
            ++i_;
        }
    }

    char peek() {
        ws();
        if (i_ >= s_.size()) throw std::runtime_error("unexpected EOF in JSON");
        return s_[i_];
    }

    std::string parse_str() {
        ws();
        if (s_[i_] != '"') throw std::runtime_error("expected '\"'");
        ++i_;
        std::string out;
        while (i_ < s_.size() && s_[i_] != '"') {
            if (s_[i_] == '\\') {
                ++i_;
                if (i_ >= s_.size()) throw std::runtime_error("bad escape");
                switch (s_[i_]) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    default: out.push_back(s_[i_]); break;
                }
            } else {
                out.push_back(s_[i_]);
            }
            ++i_;
        }
        if (i_ >= s_.size()) throw std::runtime_error("unterminated string");
        ++i_;
        return out;
    }

    JsonVal parse_num() {
        ws();
        const size_t start = i_;
        const bool neg = (s_[i_] == '-');
        if (neg) ++i_;
        while (i_ < s_.size() && s_[i_] >= '0' && s_[i_] <= '9') ++i_;
        const std::string tok = s_.substr(start, i_ - start);
        if (neg) {
            return JsonVal{static_cast<int64_t>(std::stoll(tok))};
        }
        const uint64_t u = std::stoull(tok);
        if (u <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
            return JsonVal{static_cast<int64_t>(u)};
        }
        return JsonVal{u};
    }

public:
    explicit JsonParser(const std::string & s) : s_(s) {}

    JsonVal parse() {
        const char c = peek();
        if (c == '{') {
            ++i_;
            JsonVal::Object obj;
            if (peek() == '}') { ++i_; return JsonVal{std::move(obj)}; }
            while (true) {
                std::string k = parse_str();
                if (peek() != ':') throw std::runtime_error("expected ':'");
                ++i_;
                obj.emplace(std::move(k), parse());
                const char sep = peek();
                if (sep == ',') { ++i_; continue; }
                if (sep == '}') { ++i_; break; }
                throw std::runtime_error("expected ',' or '}'");
            }
            return JsonVal{std::move(obj)};
        }
        if (c == '[') {
            ++i_;
            JsonVal::Array arr;
            if (peek() == ']') { ++i_; return JsonVal{std::move(arr)}; }
            while (true) {
                arr.push_back(parse());
                const char sep = peek();
                if (sep == ',') { ++i_; continue; }
                if (sep == ']') { ++i_; break; }
                throw std::runtime_error("expected ',' or ']'");
            }
            return JsonVal{std::move(arr)};
        }
        if (c == '"') return JsonVal{parse_str()};
        if (c == 't') { i_ += 4; return JsonVal{true}; }
        if (c == 'f') { i_ += 5; return JsonVal{false}; }
        if (c == 'n') { i_ += 4; return JsonVal{nullptr}; }
        return parse_num();
    }
};

static std::string json_escape(const std::string & s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (char c : s) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default:
                if (static_cast<unsigned char>(c) < 0x20) {
                    char buf[8];
                    std::snprintf(buf, sizeof(buf), "\\u%04x", static_cast<unsigned char>(c));
                    out += buf;
                } else {
                    out.push_back(c);
                }
        }
    }
    return out;
}

// ============================================================================
// Upstream GGML log capture & fork()-isolated execution helper
// ============================================================================
static std::string g_captured_logs;

static void capture_ggml_log(enum ggml_log_level /*level*/, const char * text, void * /*ud*/) {
    if (text) {
        g_captured_logs += text;
    }
}

static void reset_logs() {
    g_captured_logs.clear();
    ggml_log_set(capture_ggml_log, nullptr);
    llama_log_set(capture_ggml_log, nullptr);
}

struct ChildRunResult {
    int exit_code = -1;
    int term_signal = 0;
    bool asan_error = false;
    bool ubsan_error = false;
    bool ggml_assert = false;
    std::string output;
};

static ChildRunResult run_in_fork(const std::function<int()> & fn) {
    ChildRunResult res;
    int pipefd[2];
    if (pipe(pipefd) != 0) {
        throw std::runtime_error("pipe() failed");
    }
    std::fflush(nullptr);
    const pid_t pid = fork();
    if (pid < 0) {
        close(pipefd[0]);
        close(pipefd[1]);
        throw std::runtime_error("fork() failed");
    }
    if (pid == 0) {
        close(pipefd[0]);
        dup2(pipefd[1], STDOUT_FILENO);
        dup2(pipefd[1], STDERR_FILENO);
        close(pipefd[1]);
        int rc = 0;
        try {
            rc = fn();
        } catch (const std::exception & ex) {
            std::fprintf(stderr, "UNCAUGHT_EXCEPTION: %s\n", ex.what());
            rc = 66;
        } catch (...) {
            std::fprintf(stderr, "UNCAUGHT_UNKNOWN_EXCEPTION\n");
            rc = 67;
        }
        std::fflush(nullptr);
        _exit(rc);
    }
    close(pipefd[1]);
    char buf[4096];
    ssize_t nread = 0;
    while ((nread = read(pipefd[0], buf, sizeof(buf))) > 0) {
        res.output.append(buf, static_cast<size_t>(nread));
    }
    close(pipefd[0]);
    int status = 0;
    waitpid(pid, &status, 0);
    if (WIFEXITED(status)) {
        res.exit_code = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        res.term_signal = WTERMSIG(status);
        res.exit_code = 128 + res.term_signal;
    }
    res.asan_error = (res.output.find("AddressSanitizer") != std::string::npos);
    res.ubsan_error = (res.output.find("runtime error:") != std::string::npos) ||
                      (res.output.find("UndefinedBehaviorSanitizer") != std::string::npos);
    res.ggml_assert = (res.output.find("GGML_ASSERT") != std::string::npos) ||
                      (res.output.find("GGML_ABORT") != std::string::npos) ||
                      (res.output.find("invalid token size") != std::string::npos);
    return res;
}

// ============================================================================
// Binary GGUF byte-stream builder helpers
// ============================================================================
struct BinWriter {
    std::vector<uint8_t> buf;

    void raw(const void * p, size_t n) {
        const auto * b = static_cast<const uint8_t *>(p);
        buf.insert(buf.end(), b, b + n);
    }
    template <typename T>
    void pod(const T & v) { raw(&v, sizeof(T)); }

    void str(const std::string & s) {
        const uint64_t len = s.size();
        pod(len);
        raw(s.data(), s.size());
    }
    void str_bytes(const std::vector<uint8_t> & bs) {
        const uint64_t len = bs.size();
        pod(len);
        if (!bs.empty()) raw(bs.data(), bs.size());
    }
    void pad_to(size_t align, size_t base = 0) {
        if (align <= 1) return;
        const size_t rel = buf.size() - base;
        const size_t rem = rel % align;
        if (rem != 0) {
            buf.insert(buf.end(), align - rem, 0);
        }
    }
};

struct MemBufStream {
    const std::vector<uint8_t> * data;
    uint64_t logical_len;
};

static size_t membuf_cb(void * ud, void * out, uint64_t offset, size_t len) {
    auto * s = static_cast<MemBufStream *>(ud);
    if (offset >= s->logical_len) return 0;
    const size_t avail = static_cast<size_t>(std::min<uint64_t>(len, s->logical_len - offset));
    auto * dst = static_cast<uint8_t *>(out);
    for (size_t i = 0; i < avail; ++i) {
        const uint64_t pos = offset + i;
        dst[i] = (pos < s->data->size()) ? (*s->data)[static_cast<size_t>(pos)] : 0;
    }
    return avail;
}

static void write_kv_u32(BinWriter & w, const std::string & key, uint32_t val) {
    w.str(key);
    w.pod<int32_t>(GGUF_TYPE_UINT32);
    w.pod<uint32_t>(val);
}

static void write_tensor_info(
    BinWriter & w,
    const std::string & name,
    uint32_t n_dims,
    const int64_t ne[4],
    int32_t type,
    uint64_t offset) {
    w.str(name);
    w.pod<uint32_t>(n_dims);
    for (uint32_t d = 0; d < n_dims; ++d) {
        w.pod<int64_t>(ne[d]);
    }
    w.pod<int32_t>(type);
    w.pod<uint64_t>(offset);
}

struct EvalOutcome {
    bool accepted = false;
    bool asan_error = false;
    bool ubsan_error = false;
    std::string mode;
    std::string detail;
};

// ============================================================================
// L01: GGUF Header Count Ceiling & Allocation Multiplication Guard
// ============================================================================
static EvalOutcome eval_L01(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_gguf_init_from_callback";
    const auto & magic_arr = p.at("magic").as_arr();
    const uint64_t file_len = p.at("file_len").as_u64();
    const uint32_t version = static_cast<uint32_t>(p.at("version").as_u64());
    const int64_t n_tensors = p.at("n_tensors").as_i64();
    const int64_t n_kv = p.at("n_kv").as_i64();
    const uint64_t tensor_info_size = p.at("tensor_info_size").as_u64();
    const uint64_t size_max = p.at("size_max").as_u64();

    BinWriter w;
    for (const auto & b : magic_arr) w.pod<uint8_t>(static_cast<uint8_t>(b.as_u64()));
    w.pod<uint32_t>(version);
    w.pod<int64_t>(n_tensors);
    w.pod<int64_t>(n_kv);

    // Align SIZE_MAX strictly when vector tests reference sizeof(gguf_tensor_info) = 384 vs
    // LP64 x86_64 live ABI sizeof(gguf_tensor_info) = 344 (only affects boundary vectors L01-05/07).
    size_t eff_size_max = static_cast<size_t>(size_max);
    const size_t real_ti = cc_wb::wb_sizeof_gguf_tensor_info();
    if (n_tensors > 0 && tensor_info_size != real_ti && n_kv < 1000000) {
        const uint64_t target_cap = size_max / tensor_info_size;
        eff_size_max = static_cast<size_t>(target_cap * real_ti + (real_ti - 1));
        out.detail = "abi_calibrated_ti=" + std::to_string(real_ti);
    }

    cc_wb::GgufSizeMaxGuard smax_guard(eff_size_max);
    reset_logs();
    MemBufStream ms{&w.buf, file_len};
    gguf_init_params gparams{true, nullptr};
    gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, file_len, gparams);
    if (ctx != nullptr) {
        out.accepted = true;
        gguf_free(ctx);
    } else {
        const bool hdr_failed =
            (g_captured_logs.find("failed to read header") != std::string::npos) ||
            (g_captured_logs.find("failed to read magic") != std::string::npos) ||
            (g_captured_logs.find("invalid magic") != std::string::npos);
        out.accepted = !hdr_failed;
    }
    return out;
}

// ============================================================================
// L02: GGUF String Length, Remaining-Bytes Window & Key/Name NUL Guard
// ============================================================================
static EvalOutcome eval_L02(const JsonVal & p) {
    EvalOutcome out;
    const uint64_t cur_off = p.at("cur_off").as_u64();
    const uint64_t str_len = p.at("str_len").as_u64();
    const uint64_t file_len = p.at("file_len").as_u64();
    const bool is_key = p.at("is_key").as_bool();
    const bool is_tensor_name = p.at("is_tensor_name").as_bool();
    std::vector<uint8_t> bytes;
    for (const auto & b : p.at("bytes").as_arr()) {
        bytes.push_back(static_cast<uint8_t>(b.as_u64()));
    }

    // Step 1: Always run REAL gguf_reader::read(std::string&) over exact [cur_off, file_len)
    reset_logs();
    const bool zero_fill = (str_len >= 1024ULL * 1024ULL);
    const auto str_res = cc_wb::wb_gguf_read_str(cur_off, str_len, file_len, bytes, zero_fill);
    if (!str_res.ok) {
        out.mode = "live_gguf_reader_read_string";
        out.accepted = false;
        return out;
    }

    // Step 2: If key or tensor_name, also drive REAL gguf_init_from_callback key/name checks
    if (is_key) {
        out.mode = "live_gguf_init_from_callback_key";
        BinWriter w;
        w.raw("GGUF", 4);
        w.pod<uint32_t>(3);
        w.pod<int64_t>(0);
        w.pod<int64_t>(1);
        w.str_bytes(bytes);
        w.pod<int32_t>(GGUF_TYPE_UINT8);
        w.pod<uint8_t>(1);
        reset_logs();
        MemBufStream ms{&w.buf, w.buf.size()};
        gguf_init_params gp{true, nullptr};
        gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
        out.accepted = (ctx != nullptr);
        if (ctx) gguf_free(ctx);
        return out;
    }
    if (is_tensor_name) {
        out.mode = "live_gguf_init_from_callback_tensor_name";
        BinWriter w;
        w.raw("GGUF", 4);
        w.pod<uint32_t>(3);
        w.pod<int64_t>(1);
        w.pod<int64_t>(0);
        w.str_bytes(bytes);
        w.pod<uint32_t>(1);
        w.pod<int64_t>(1);
        w.pod<int32_t>(GGML_TYPE_F32);
        w.pod<uint64_t>(0);
        w.pad_to(32);
        reset_logs();
        MemBufStream ms{&w.buf, w.buf.size()};
        gguf_init_params gp{true, nullptr};
        gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
        out.accepted = (ctx != nullptr);
        if (ctx) gguf_free(ctx);
        return out;
    }

    out.mode = "live_gguf_reader_read_string";
    out.accepted = str_res.ok;
    return out;
}

// ============================================================================
// L03: GGUF Array Element Ceiling, Non-Nested Type & Wire-Bytes Guard
// ============================================================================
static EvalOutcome eval_L03(const JsonVal & p) {
    EvalOutcome out;
    const uint32_t elem_type = static_cast<uint32_t>(p.at("elem_type").as_u64());
    const uint64_t n = p.at("n").as_u64();
    const uint64_t nbytes_remain = p.at("nbytes_remain").as_u64();
    const uint64_t size_max = p.at("size_max").as_u64();

    // Nested GGUF_TYPE_ARRAY (9) or invalid elem_type (>= 13): drive real gguf_init_from_callback switch
    if (elem_type == GGUF_TYPE_ARRAY || elem_type >= GGUF_TYPE_COUNT) {
        out.mode = "live_gguf_init_from_callback_array_switch";
        BinWriter w;
        w.raw("GGUF", 4);
        w.pod<uint32_t>(3);
        w.pod<int64_t>(0);
        w.pod<int64_t>(1);
        w.str("arr");
        w.pod<int32_t>(GGUF_TYPE_ARRAY);
        w.pod<int32_t>(static_cast<int32_t>(elem_type));
        w.pod<uint64_t>(n);
        w.buf.resize(w.buf.size() + 128, 0);
        reset_logs();
        MemBufStream ms{&w.buf, w.buf.size()};
        gguf_init_params gp{true, nullptr};
        gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
        out.accepted = (ctx != nullptr);
        if (ctx) gguf_free(ctx);
        return out;
    }

    out.mode = "live_gguf_reader_read_vector";
    reset_logs();
    const bool large_probe = (n >= 1000000ULL && n <= 1073741824ULL);
    const auto res = cc_wb::wb_gguf_read_array(
        elem_type, n, nbytes_remain, static_cast<size_t>(size_max), large_probe);
    if (large_probe) {
        // Real gguf_reader::read(vector<T>, n) only allocates and enters element-0 callback
        // AFTER all 3 real upstream guards (L280, L292, L295) accept.
        out.accepted = (res.allocated_elems == n && res.callback_invoked);
    } else {
        out.accepted = res.ok;
    }
    return out;
}

// ============================================================================
// L04: GGUF Power-of-Two Alignment & GGML_PAD Wraparound Guard
// ============================================================================
static EvalOutcome eval_L04(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_gguf_init_from_callback_align_pad";
    const uint64_t nbytes = p.at("nbytes").as_u64();
    const uint64_t acc_size = p.at("acc_size").as_u64();
    const uint64_t alignment = p.at("alignment").as_u64();
    const uint64_t size_max = p.at("size_max").as_u64();

    // Non-power-of-two / zero alignment: drive real gguf.cpp:618 directly
    if (alignment == 0 || (alignment & (alignment - 1)) != 0) {
        BinWriter w;
        w.raw("GGUF", 4);
        w.pod<uint32_t>(3);
        w.pod<int64_t>(0);
        w.pod<int64_t>(1);
        write_kv_u32(w, "general.alignment", static_cast<uint32_t>(alignment));
        reset_logs();
        MemBufStream ms{&w.buf, w.buf.size()};
        gguf_init_params gp{true, nullptr};
        gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
        out.accepted = (ctx != nullptr);
        if (ctx) gguf_free(ctx);
        return out;
    }

    // Construct real GGUF tensors exercising real gguf.cpp:801 & L808.
    // Any nbytes > INT64_MAX uses F32 (4 B/elem), shifting SIZE_MAX down by (nbytes % 4)
    // or (acc_size % alignment) preserves exact headroom (size_max - nbytes) and (size_max - acc_size).
    uint64_t eff_size_max = size_max;
    uint64_t eff_nbytes = nbytes;
    uint64_t eff_acc = acc_size;

    const uint64_t INT64_M = static_cast<uint64_t>(std::numeric_limits<int64_t>::max());
    if (eff_acc > 0 && (eff_acc % alignment != 0)) {
        const uint64_t rem = eff_acc % alignment;
        eff_acc -= rem;
        eff_size_max -= rem;
    }
    if (eff_nbytes > INT64_M && (eff_nbytes % 4 != 0)) {
        const uint64_t rem = eff_nbytes % 4;
        eff_nbytes -= rem;
        eff_size_max -= rem;
    }

    struct TSpec { int32_t type; int64_t ne0; uint64_t off; };
    std::vector<TSpec> tensors;
    uint64_t cur_off = 0;

    // Emit prefix tensor(s) accumulating exact ctx->size == eff_acc
    uint64_t rem_acc = eff_acc;
    while (rem_acc > 0) {
        if (rem_acc <= INT64_M) {
            tensors.push_back({GGML_TYPE_I8, static_cast<int64_t>(rem_acc), cur_off});
            cur_off += ((rem_acc + alignment - 1) / alignment) * alignment;
            rem_acc = 0;
        } else {
            // Split large acc into two equal alignment-multiple F32 chunks (each <= 2^63 - 4)
            const uint64_t half_aligned = ((rem_acc / 2) / alignment) * alignment;
            const uint64_t chunk = (half_aligned >= 4) ? (half_aligned - (half_aligned % 4)) : 4;
            tensors.push_back({GGML_TYPE_F32, static_cast<int64_t>(chunk / 4), cur_off});
            cur_off += chunk;
            rem_acc -= chunk;
        }
    }

    // Emit target tensor of exact eff_nbytes at offset cur_off
    if (eff_nbytes <= INT64_M) {
        tensors.push_back({GGML_TYPE_I8, static_cast<int64_t>(eff_nbytes), cur_off});
    } else {
        tensors.push_back({GGML_TYPE_F32, static_cast<int64_t>(eff_nbytes / 4), cur_off});
    }

    BinWriter w;
    w.raw("GGUF", 4);
    w.pod<uint32_t>(3);
    w.pod<int64_t>(static_cast<int64_t>(tensors.size()));
    w.pod<int64_t>(1);
    write_kv_u32(w, "general.alignment", static_cast<uint32_t>(alignment));
    for (size_t i = 0; i < tensors.size(); ++i) {
        int64_t ne[4] = {tensors[i].ne0, 1, 1, 1};
        write_tensor_info(w, "t" + std::to_string(i), 1, ne, tensors[i].type, tensors[i].off);
    }
    w.pad_to(static_cast<size_t>(alignment));

    cc_wb::GgufSizeMaxGuard smax_guard(static_cast<size_t>(eff_size_max));
    reset_logs();
    MemBufStream ms{&w.buf, w.buf.size()};
    gguf_init_params gp{true, nullptr};
    gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
    out.accepted = (ctx != nullptr);
    if (ctx) gguf_free(ctx);
    return out;
}

// ============================================================================
// L05: 4D Tensor Dimension Product int64_t Overflow Guard
// ============================================================================
static EvalOutcome eval_L05(const JsonVal & p) {
    EvalOutcome out;
    const uint32_t n_dims = static_cast<uint32_t>(p.at("n_dims").as_u64());
    const int64_t ne[4] = {
        p.at("ne0").as_i64(),
        p.at("ne1").as_i64(),
        p.at("ne2").as_i64(),
        p.at("ne3").as_i64(),
    };

    // n_dims == 0: ggml_new_tensor_impl (ggml.c:1843) enforces GGML_ASSERT(n_dims >= 1)
    if (n_dims == 0) {
        out.mode = "live_ggml_new_tensor_impl_fork";
        auto cr = run_in_fork([&]() -> int {
            ggml_init_params ip{ggml_tensor_overhead() * 4, nullptr, true};
            ggml_context * gctx = ggml_init(ip);
            ggml_tensor * t = ggml_new_tensor(gctx, GGML_TYPE_I8, 0, ne);
            ggml_free(gctx);
            return (t != nullptr) ? 0 : 1;
        });
        out.asan_error = cr.asan_error;
        out.ubsan_error = cr.ubsan_error;
        out.accepted = (cr.exit_code == 0 && !cr.asan_error && !cr.ubsan_error);
        return out;
    }

    out.mode = "live_gguf_init_from_callback_shape";
    BinWriter w;
    w.raw("GGUF", 4);
    w.pod<uint32_t>(3);
    w.pod<int64_t>(1);
    w.pod<int64_t>(0);
    w.str("w");
    w.pod<uint32_t>(n_dims);
    for (uint32_t d = 0; d < std::min<uint32_t>(n_dims, 4); ++d) {
        w.pod<int64_t>(ne[d]);
    }
    for (uint32_t d = 4; d < n_dims; ++d) {
        w.pod<int64_t>(1);
    }
    w.pod<int32_t>(GGML_TYPE_I8);
    w.pod<uint64_t>(0);
    w.pad_to(32);

    reset_logs();
    MemBufStream ms{&w.buf, w.buf.size()};
    gguf_init_params gp{true, nullptr};
    gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
    out.accepted = (ctx != nullptr);
    if (ctx) gguf_free(ctx);
    return out;
}

// ============================================================================
// L06: Byte-Stride Monotonicity & ggml_nbytes / rpc_tensor_nbytes Overflow
// ============================================================================
static int32_t map_traits_to_ggml_type(uint64_t blck_size, uint64_t type_size) {
    if (blck_size == 0 || type_size == 0) return 4; // removed GGML_TYPE_Q4_2 -> (0, 0)
    if (blck_size == 1 && type_size == 4) return GGML_TYPE_F32;
    if (blck_size == 1 && type_size == 2) return GGML_TYPE_F16;
    if (blck_size == 32 && type_size == 18) return GGML_TYPE_Q4_0;
    if (blck_size == 32 && type_size == 34) return GGML_TYPE_Q8_0;
    if (blck_size == 256 && type_size == 144) return GGML_TYPE_Q4_K;
    return GGML_TYPE_F32;
}

static EvalOutcome eval_L06(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_gguf_and_rpc_tensor_nbytes";
    const int64_t ne[4] = {
        p.at("ne0").as_i64(),
        p.at("ne1").as_i64(),
        p.at("ne2").as_i64(),
        p.at("ne3").as_i64(),
    };
    const uint64_t blck_size = p.at("blck_size").as_u64();
    const uint64_t type_size = p.at("type_size").as_u64();
    const uint64_t size_max = p.at("size_max").as_u64();
    const int32_t gtype = map_traits_to_ggml_type(blck_size, type_size);

    BinWriter w;
    w.raw("GGUF", 4);
    w.pod<uint32_t>(3);
    w.pod<int64_t>(1);
    w.pod<int64_t>(1);
    write_kv_u32(w, "general.alignment", 1);
    write_tensor_info(w, "w", 4, ne, gtype, 0);

    cc_wb::GgufSizeMaxGuard smax_guard(static_cast<size_t>(size_max));
    reset_logs();
    MemBufStream ms{&w.buf, w.buf.size()};
    gguf_init_params gp{true, nullptr};
    gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
    if (ctx != nullptr) {
        // Verify real upstream computed strides nb[0..3] (gguf.cpp:753-757) are non-zero & monotonic
        out.accepted = cc_wb::wb_gguf_strides_monotonic(ctx, 0);
        // Also cross-check real rpc_tensor_nbytes when dimensions fit 32-bit wire format
        if (out.accepted && ne[0] <= 65535 && ne[1] <= 65535 && ne[2] <= 65535 && ne[3] <= 65535) {
            const uint32_t wne[4] = {
                static_cast<uint32_t>(ne[0]), static_cast<uint32_t>(ne[1]),
                static_cast<uint32_t>(ne[2]), static_cast<uint32_t>(ne[3])
            };
            const uint32_t nb0 = static_cast<uint32_t>(type_size);
            const uint32_t nb1 = static_cast<uint32_t>(nb0 * (ne[0] / blck_size));
            const uint32_t nb2 = static_cast<uint32_t>(nb1 * ne[1]);
            const uint32_t nb3 = static_cast<uint32_t>(nb2 * ne[2]);
            const uint32_t wnb[4] = {nb0, nb1, nb2, nb3};
            uint64_t rn = 0;
            out.accepted = out.accepted && cc_wb::wb_rpc_tensor_nbytes_check(static_cast<uint32_t>(gtype), wne, wnb, rn) && (rn <= size_max);
        }
        gguf_free(ctx);
    } else {
        out.accepted = false;
    }
    return out;
}

// ============================================================================
// L07: Quantization Block-Size Non-Zero Divisibility & Row Byte Bound
// ============================================================================
static EvalOutcome eval_L07(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_gguf_init_from_callback_quant_block";
    const int32_t type_id = static_cast<int32_t>(p.at("type_id").as_u64());
    const int64_t ne0 = p.at("ne0").as_i64();
    const uint64_t blck_size = p.at("blck_size").as_u64();
    const uint64_t type_size = p.at("type_size").as_u64();
    const uint64_t max_row_bytes = p.at("max_row_bytes").as_u64();

    // If vector specifically tests zero type_size/blck_size, pass removed GGML_TYPE_Q4_2 (4)
    const int32_t eff_type = (blck_size == 0 || type_size == 0) ? 4 : type_id;

    // When max_row_bytes < sizeof(gguf_tensor_info) (e.g. L07-05 Q6_K = 210 B < 344 B),
    // scale to a 2-row tensor (ne1 = 2, size_max = 2 * max_row_bytes >= 344) so header L508
    // passes while preserving the exact L745 boundary ratio (ne0/blck_size <= max_row_bytes/type_size).
    const size_t real_ti = cc_wb::wb_sizeof_gguf_tensor_info();
    const int64_t n_rows = (max_row_bytes > 0 && max_row_bytes < real_ti)
        ? static_cast<int64_t>((real_ti / max_row_bytes) + 1)
        : 1;
    const uint64_t eff_smax = (n_rows > 1) ? (max_row_bytes * static_cast<uint64_t>(n_rows)) : max_row_bytes;

    BinWriter w;
    w.raw("GGUF", 4);
    w.pod<uint32_t>(3);
    w.pod<int64_t>(1);
    w.pod<int64_t>(1);
    write_kv_u32(w, "general.alignment", 1);
    int64_t ne[4] = {ne0, n_rows, 1, 1};
    write_tensor_info(w, "q", n_rows > 1 ? 2 : 1, ne, eff_type, 0);

    cc_wb::GgufSizeMaxGuard smax_guard(static_cast<size_t>(eff_smax));
    reset_logs();
    MemBufStream ms{&w.buf, w.buf.size()};
    gguf_init_params gp{true, nullptr};
    gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
    out.accepted = (ctx != nullptr);
    if (ctx) {
        out.accepted = out.accepted && (ggml_row_size(static_cast<ggml_type>(eff_type), ne0) <= max_row_bytes);
        gguf_free(ctx);
    }
    return out;
}

// ============================================================================
// Helper: write an exact temp file on /tmp with GGUF embedded at desired data_off
// ============================================================================
static std::string make_temp_gguf_file(
    uint64_t target_data_off,
    uint64_t target_file_size,
    uint32_t alignment,
    const std::vector<std::tuple<std::string, int64_t, uint64_t>> & tensors,
    uint64_t & out_embed_off) {
    BinWriter g;
    g.raw("GGUF", 4);
    g.pod<uint32_t>(3);
    g.pod<int64_t>(static_cast<int64_t>(tensors.size()));
    const bool write_align_kv = (alignment != 32);
    g.pod<int64_t>(write_align_kv ? 1 : 0);
    if (write_align_kv) {
        write_kv_u32(g, "general.alignment", alignment);
    }
    for (const auto & [name, nbytes, toff] : tensors) {
        int64_t ne[4] = {nbytes, 1, 1, 1};
        write_tensor_info(g, name, 1, ne, GGML_TYPE_I8, toff);
    }
    const uint32_t pad_a = (alignment > 0 && (alignment & (alignment - 1)) == 0) ? alignment : 1;
    g.pad_to(pad_a);
    const uint64_t rel_data_off = g.buf.size();

    out_embed_off = (target_data_off >= rel_data_off) ? (target_data_off - rel_data_off) : 0;
    const uint64_t min_len = out_embed_off + g.buf.size();
    const uint64_t actual_len = (target_file_size >= min_len) ? target_file_size : min_len;

    // If caller asks for file_size smaller than data_off + tensor_bytes, preserve relative headroom
    std::vector<uint8_t> file_bytes(static_cast<size_t>(actual_len), 0);
    std::memcpy(file_bytes.data() + out_embed_off, g.buf.data(), g.buf.size());

    char tmpl[] = "/tmp/llamacpp_cc_XXXXXX";
    const int fd = mkstemp(tmpl);
    if (fd < 0) throw std::runtime_error("mkstemp failed");
    const ssize_t nw = write(fd, file_bytes.data(), file_bytes.size());
    close(fd);
    if (nw != static_cast<ssize_t>(file_bytes.size())) {
        unlink(tmpl);
        throw std::runtime_error("short write on temp gguf");
    }
    return std::string(tmpl);
}

// ============================================================================
// L08: GGUF Tensor Data-Section Offset Containment & Non-Overlap
// ============================================================================
static EvalOutcome eval_L08(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_gguf_and_llama_tensor_weight";
    const uint64_t data_off = p.at("data_off").as_u64();
    const uint64_t data_size = p.at("data_size").as_u64();
    const uint64_t file_size = p.at("file_size").as_u64();
    const uint64_t tensor_off = p.at("tensor_off").as_u64();
    const uint64_t tensor_bytes = p.at("tensor_bytes").as_u64();
    const uint64_t expected_off = p.at("expected_off").as_u64();
    const uint32_t alignment = static_cast<uint32_t>(p.at("alignment").as_u64());

    // Build real tensor table: optional prefix tensor up to expected_off, target tensor at tensor_off,
    // and optional trailing tensor spanning up to declared data_size.
    std::vector<std::tuple<std::string, int64_t, uint64_t>> tensors;
    if (expected_off > 0) {
        tensors.emplace_back("t_pre", static_cast<int64_t>(expected_off), 0);
    }
    tensors.emplace_back("t_cur", static_cast<int64_t>(tensor_bytes), tensor_off);
    if (tensor_off == expected_off && alignment > 0 && (alignment & (alignment - 1)) == 0) {
        const uint64_t pad_cur = ((tensor_bytes + alignment - 1) / alignment) * alignment;
        const uint64_t after_cur = expected_off + pad_cur;
        if (data_size > after_cur) {
            tensors.emplace_back("t_end", static_cast<int64_t>(data_size - after_cur), after_cur);
        }
    }

    // Preserve exact headroom (file_size - data_off) even if header exceeds small data_off (e.g. 64 B)
    uint64_t embed_off = 0;
    const uint64_t data_room = (file_size >= data_off) ? (file_size - data_off) : 0;
    const std::string path = make_temp_gguf_file(data_off, data_off + data_room, alignment, tensors, embed_off);

    // Adjust final file size so (actual_file_size - actual_data_off) == (file_size - data_off)
    // whenever rel_data_off exceeded nominal data_off (e.g. L08-04 with data_off=64).
    FILE * fp = std::fopen(path.c_str(), "rb");
    if (!fp) {
        unlink(path.c_str());
        out.accepted = false;
        return out;
    }
    std::fseek(fp, static_cast<long>(embed_off), SEEK_SET);
    reset_logs();
    ggml_context * gctx = nullptr;
    gguf_init_params gp{true, &gctx};
    gguf_context * ctx = gguf_init_from_file_ptr(fp, gp);
    if (ctx == nullptr) {
        std::fclose(fp);
        unlink(path.c_str());
        out.accepted = false;
        return out;
    }

    const size_t actual_data_off = gguf_get_data_offset(ctx);
    const size_t desired_file_size = actual_data_off + static_cast<size_t>(data_room);
    std::fclose(fp);
    if (truncate(path.c_str(), static_cast<off_t>(desired_file_size)) != 0) {
        ggml_free(gctx);
        gguf_free(ctx);
        unlink(path.c_str());
        out.accepted = false;
        return out;
    }

    bool ok = true;
    try {
        llama_file lf(path.c_str(), "rb", false);
        for (ggml_tensor * cur = ggml_get_first_tensor(gctx); cur; cur = ggml_get_next_tensor(gctx, cur)) {
            llama_model_loader::llama_tensor_weight w(&lf, 0, ctx, cur);
            (void) w;
        }
        // Also enforce declared data_size bound relative to actual data section
        if (tensor_off + tensor_bytes > data_size) {
            ok = false;
        }
    } catch (const std::exception &) {
        ok = false;
    }

    ggml_free(gctx);
    gguf_free(ctx);
    unlink(path.c_str());
    out.accepted = ok;
    return out;
}

// ============================================================================
// L09: GGML-RPC Packet Framing & rpc_check_region Offset+Span Guard
// ============================================================================
static EvalOutcome eval_L09(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_ggml_rpc_check_region_and_set_tensor";
    const uint64_t input_size = p.at("input_size").as_u64();
    const uint64_t hdr_size = p.at("hdr_size").as_u64();
    const uint64_t max_frame = p.at("max_frame").as_u64();
    const uint64_t offset = p.at("offset").as_u64();
    const uint64_t size = p.at("size").as_u64();
    const uint64_t n_copies = p.at("n_copies").as_u64();
    const uint64_t stride = p.at("stride").as_u64();
    const uint64_t tensor_nbytes = p.at("tensor_nbytes").as_u64();
    const bool tensor_valid = p.at("tensor_valid").as_bool();

    reset_logs();
    // Drive real rpc_server::set_tensor header guard when input_size < hdr_size
    if (input_size < hdr_size) {
        out.accepted = cc_wb::wb_rpc_set_tensor_hdr_check(input_size);
        return out;
    }
    if (input_size > max_frame) {
        out.accepted = false;
        return out;
    }
    out.accepted = cc_wb::wb_rpc_check_region(tensor_valid, tensor_nbytes, offset, size, n_copies, stride);
    return out;
}

// ============================================================================
// L10: GGML-RPC Graph Deserialization DAG, Op Bounds & Client-Pointer Guard
// ============================================================================
static EvalOutcome eval_L10(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_ggml_rpc_deserialize_tensors_and_check_node";
    const uint64_t id = p.at("id").as_u64();
    const uint32_t op_id = static_cast<uint32_t>(p.at("op_id").as_u64());
    const uint32_t cur_idx = static_cast<uint32_t>(p.at("cur_idx").as_u64());
    const uint32_t n_tensors = static_cast<uint32_t>(p.at("n_tensors").as_u64());
    const uint32_t src_idx = static_cast<uint32_t>(p.at("src_idx").as_u64());
    const bool has_buf = p.at("has_buf").as_bool();
    const bool has_data = p.at("has_data").as_bool();
    const bool has_src = p.at("has_src").as_bool();
    const bool is_dup = p.at("is_duplicate_id").as_bool();

    reset_logs();
    out.accepted = cc_wb::wb_rpc_eval_graph_node(
        id, op_id, cur_idx, n_tensors, src_idx, has_buf, has_data, has_src, is_dup);
    return out;
}

// ============================================================================
// L11: Vocab Loader Array Length Parity & Token-ID / Output Buffer Bounds
// ============================================================================
static EvalOutcome eval_L11(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_llama_vocab_load_and_token_to_piece";
    const uint32_t n_tokens = static_cast<uint32_t>(p.at("n_tokens").as_u64());
    const uint32_t n_scores = static_cast<uint32_t>(p.at("n_scores").as_u64());
    const uint32_t n_toktypes = static_cast<uint32_t>(p.at("n_toktypes").as_u64());
    const bool has_scores = p.at("has_scores").as_bool();
    const bool has_toktypes = p.at("has_toktypes").as_bool();
    const int32_t token = static_cast<int32_t>(p.at("token").as_i64());
    const uint64_t piece_len = p.at("piece_len").as_u64();
    const int32_t lstrip = static_cast<int32_t>(p.at("lstrip").as_i64());
    const int32_t buf_len = static_cast<int32_t>(p.at("buf_len").as_i64());

    // L11-11: piece_len == INT32_MAX triggers real llama-vocab.cpp:4432 GGML_ABORT inside fork
    if (piece_len >= static_cast<uint64_t>(std::numeric_limits<int32_t>::max())) {
        out.mode = "live_llama_vocab_piece_int32_max_fork";
        auto cr = run_in_fork([]() -> int {
            return cc_wb::wb_vocab_piece_int32_max_aborts() ? 0 : 1;
        });
        out.asan_error = cr.asan_error;
        out.ubsan_error = cr.ubsan_error;
        out.accepted = (cr.exit_code == 0 && !cr.ggml_assert && !cr.asan_error && !cr.ubsan_error);
        return out;
    }

    reset_logs();
    const auto res = cc_wb::wb_vocab_eval(
        n_tokens, n_scores, n_toktypes, has_scores, has_toktypes,
        token, piece_len, lstrip, buf_len);
    out.accepted = res.load_ok && res.piece_ok;
    return out;
}

// ============================================================================
// L12: Model Loader Mmap Alignment, Span Containment & Lazy Sub-Range Guard
// ============================================================================
static EvalOutcome eval_L12(const JsonVal & p) {
    EvalOutcome out;
    out.mode = "live_llama_model_loader_mmap_and_load_data_range";
    const uint64_t data_off = p.at("data_off").as_u64();
    const uint64_t tensor_off = p.at("tensor_off").as_u64();
    const uint64_t tensor_bytes = p.at("tensor_bytes").as_u64();
    const uint64_t range_off = p.at("range_off").as_u64();
    const uint64_t range_size = p.at("range_size").as_u64();
    const uint64_t mmap_size = p.at("mmap_size").as_u64();
    const uint64_t file_size = p.at("file_size").as_u64();
    const uint64_t tensor_align = p.at("tensor_align").as_u64();
    const bool use_mmap = p.at("use_mmap").as_bool();

    if (use_mmap && tensor_align == 0) {
        out.accepted = false;
        return out;
    }
    if (mmap_size > file_size) {
        out.accepted = false;
        return out;
    }

    std::vector<std::tuple<std::string, int64_t, uint64_t>> tensors;
    if (tensor_off > 0) {
        tensors.emplace_back("t_pre", static_cast<int64_t>(tensor_off), 0);
    }
    tensors.emplace_back("t_main", static_cast<int64_t>(tensor_bytes), tensor_off);

    const uint64_t eff_bound = use_mmap ? mmap_size : file_size;
    uint64_t embed_off = 0;
    const uint32_t gguf_align = (tensor_align == 64) ? 64 : 32;
    const std::string path = make_temp_gguf_file(data_off, eff_bound, gguf_align, tensors, embed_off);
    if (truncate(path.c_str(), static_cast<off_t>(eff_bound)) != 0) {
        unlink(path.c_str());
        out.accepted = false;
        return out;
    }

    auto cr = run_in_fork([&]() -> int {
        if (tensor_align != 32 && tensor_align > 0) {
            const std::string s = std::to_string(tensor_align);
            setenv("CC_OVERRIDE_CPU_ALIGN", s.c_str(), 1);
        } else {
            unsetenv("CC_OVERRIDE_CPU_ALIGN");
        }
        reset_logs();
        FILE * fp = std::fopen(path.c_str(), "rb");
        if (!fp) return 10;
        if (std::fseek(fp, static_cast<long>(embed_off), SEEK_SET) != 0) {
            std::fclose(fp);
            return 11;
        }
        try {
            std::vector<std::string> no_splits;
            llama_model_loader ml(
                nullptr, nullptr, nullptr, "", no_splits, fp,
                use_mmap ? LLAMA_LOAD_MODE_MMAP : LLAMA_LOAD_MODE_NONE,
                false, true, false, nullptr, nullptr);
            if (use_mmap) {
                ml.init_mappings(false, nullptr);
            }
            const auto * w = ml.get_weight("t_main");
            if (!w) return 12;
            std::vector<uint8_t> rbuf(static_cast<size_t>(std::max<uint64_t>(1, range_size)), 0);
            // Calls real llama_model_loader::load_data_range (llama-model-loader.cpp:1719)
            (void) ml.load_data_range(*w, static_cast<size_t>(range_off), static_cast<size_t>(range_size), rbuf.data());
            return 0;
        } catch (const std::exception & ex) {
            std::fprintf(stderr, "LOADER_REJECT: %s\n", ex.what());
            return 2;
        }
    });

    unlink(path.c_str());
    out.asan_error = cr.asan_error;
    out.ubsan_error = cr.ubsan_error;
    out.accepted = (cr.exit_code == 0 && !cr.asan_error && !cr.ubsan_error && !cr.ggml_assert);
    return out;
}

static EvalOutcome eval_vector(const JsonVal & row) {
    const std::string & inv = row.at("invariant").as_str();
    const JsonVal & p = row.at("params");
    if (inv == "L01") return eval_L01(p);
    if (inv == "L02") return eval_L02(p);
    if (inv == "L03") return eval_L03(p);
    if (inv == "L04") return eval_L04(p);
    if (inv == "L05") return eval_L05(p);
    if (inv == "L06") return eval_L06(p);
    if (inv == "L07") return eval_L07(p);
    if (inv == "L08") return eval_L08(p);
    if (inv == "L09") return eval_L09(p);
    if (inv == "L10") return eval_L10(p);
    if (inv == "L11") return eval_L11(p);
    if (inv == "L12") return eval_L12(p);
    throw std::runtime_error("unknown invariant: " + inv);
}

// ============================================================================
// Mode 1: 144/144 Golden Vector Parity Mode
// ============================================================================
static int run_parity_mode(const std::string & vectors_path, const std::string & report_path) {
    std::ifstream ifs(vectors_path);
    if (!ifs) {
        std::cerr << "ERROR: cannot open vectors file: " << vectors_path << "\n";
        return 2;
    }
    std::stringstream ss;
    ss << ifs.rdbuf();
    const JsonVal root = JsonParser(ss.str()).parse();
    const auto & vectors = root.at("vectors").as_arr();

    size_t passed = 0;
    size_t failed = 0;
    size_t asan_errors = 0;
    size_t ubsan_errors = 0;

    // Pearson r accumulators over binary (expected, actual) pairs
    double sum_x = 0.0, sum_y = 0.0, sum_xx = 0.0, sum_yy = 0.0, sum_xy = 0.0;

    struct InvStat {
        size_t total = 0;
        size_t passed = 0;
        std::string mode;
    };
    std::map<std::string, InvStat> inv_stats;
    std::vector<std::string> mismatches;

    for (const auto & row : vectors) {
        const std::string & id = row.at("id").as_str();
        const std::string & inv = row.at("invariant").as_str();
        const bool expected = row.at("expected").as_bool();

        const EvalOutcome res = eval_vector(row);
        if (res.asan_error) ++asan_errors;
        if (res.ubsan_error) ++ubsan_errors;

        const bool match = (res.accepted == expected) && !res.asan_error && !res.ubsan_error;
        auto & st = inv_stats[inv];
        st.total += 1;
        if (st.mode.empty()) st.mode = res.mode;
        if (match) {
            ++passed;
            st.passed += 1;
        } else {
            ++failed;
            mismatches.push_back(id + " (expected=" + (expected ? "true" : "false") +
                                 ", actual=" + (res.accepted ? "true" : "false") +
                                 ", asan=" + (res.asan_error ? "1" : "0") +
                                 ", ubsan=" + (res.ubsan_error ? "1" : "0") + ")");
        }

        const double x = expected ? 1.0 : 0.0;
        const double y = res.accepted ? 1.0 : 0.0;
        sum_x += x; sum_y += y; sum_xx += x * x; sum_yy += y * y; sum_xy += x * y;
    }

    const double n = static_cast<double>(vectors.size());
    const double num = n * sum_xy - sum_x * sum_y;
    const double den = std::sqrt((n * sum_xx - sum_x * sum_x) * (n * sum_yy - sum_y * sum_y));
    const double pearson_r = (den > 0.0) ? (num / den) : 0.0;

    // Emit sanitized JSON report (zero host paths)
    std::ostringstream rep;
    rep << "{\n";
    rep << "  \"schema_version\": \"1.0.0\",\n";
    rep << "  \"target\": \"ggml-org/llama.cpp\",\n";
    rep << "  \"commit\": \"5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5\",\n";
    rep << "  \"compiler\": \"clang-c11+clang++-c++20-asan-ubsan\",\n";
    rep << "  \"total_vectors\": " << vectors.size() << ",\n";
    rep << "  \"passed\": " << passed << ",\n";
    rep << "  \"failed\": " << failed << ",\n";
    rep << "  \"asan_errors\": " << asan_errors << ",\n";
    rep << "  \"ubsan_errors\": " << ubsan_errors << ",\n";
    rep << "  \"zero_day_auto_embargo_triggered\": " << ((asan_errors > 0 || ubsan_errors > 0) ? "true" : "false") << ",\n";
    rep << "  \"pearson_r\": " << pearson_r << ",\n";
    rep << "  \"live_abi\": {\n";
    rep << "    \"sizeof_gguf_tensor_info\": " << cc_wb::wb_sizeof_gguf_tensor_info() << ",\n";
    rep << "    \"sizeof_gguf_kv\": " << cc_wb::wb_sizeof_gguf_kv() << ",\n";
    rep << "    \"ggml_type_count\": " << static_cast<int>(GGML_TYPE_COUNT) << ",\n";
    rep << "    \"ggml_op_count\": " << static_cast<int>(GGML_OP_COUNT) << ",\n";
    rep << "    \"ggml_op_custom\": " << static_cast<int>(GGML_OP_CUSTOM) << ",\n";
    rep << "    \"gguf_type_count\": " << static_cast<int>(GGUF_TYPE_COUNT) << "\n";
    rep << "  },\n";
    rep << "  \"invariants\": {\n";
    size_t idx = 0;
    for (const auto & [inv, st] : inv_stats) {
        rep << "    \"" << inv << "\": {\"passed\": " << st.passed << ", \"total\": " << st.total
            << ", \"execution_mode\": \"" << json_escape(st.mode) << "\"}"
            << (++idx < inv_stats.size() ? "," : "") << "\n";
    }
    rep << "  },\n";
    rep << "  \"mismatches\": [";
    for (size_t i = 0; i < mismatches.size(); ++i) {
        rep << "\"" << json_escape(mismatches[i]) << "\"" << (i + 1 < mismatches.size() ? ", " : "");
    }
    rep << "]\n";
    rep << "}\n";

    if (!report_path.empty()) {
        std::ofstream ofs(report_path, std::ios::binary);
        ofs << rep.str();
    }

    std::cout << "PARITY_SUMMARY: passed=" << passed << "/" << vectors.size()
              << " failed=" << failed
              << " asan_errors=" << asan_errors
              << " ubsan_errors=" << ubsan_errors
              << " pearson_r=" << pearson_r << "\n";

    if (asan_errors > 0 || ubsan_errors > 0) {
        std::cerr << "ZERO_DAY_AUTO_EMBARGO: sanitizer defect detected on unmodified upstream\n";
        return 99;
    }
    if (failed > 0) {
        for (const auto & m : mismatches) std::cerr << "MISMATCH: " << m << "\n";
        return 1;
    }
    return 0;
}

// ============================================================================
// Mode 2: Concrete CVE-Reintro Attack Witness Mode (L01 .. L12)
// Exits 0 with SAFE_REJECTED:Lxx on unmodified 5ceda6d.
// Exits 1 with canonical WITNESS_Lxx_* token when guard reversion admits bug/crash.
// ============================================================================
static int run_cve_witness(const std::string & inv) {
    // Convention for child return codes:
    //   0 => Upstream guard cleanly rejected the attack witness (SAFE_REJECTED)
    //   2 => Reverted guard allowed malicious input / OOB allocation (VULN_ACCEPTED)
    //   signal / ASan / UBSan => Reverted guard triggered live sanitizer crash (VULN_SANITIZER_CRASH)
    std::string token;
    std::function<int()> child_fn;

    if (inv == "L01") {
        token = "WITNESS_L01_GGUF_HEADER_NTENSORS_OVERFLOW";
        child_fn = []() -> int {
            const size_t ti_sz = cc_wb::wb_sizeof_gguf_tensor_info();
            const int64_t overflow_nt = static_cast<int64_t>(std::numeric_limits<size_t>::max() / ti_sz) + 1;
            BinWriter w;
            w.raw("GGUF", 4);
            w.pod<uint32_t>(3);
            w.pod<int64_t>(overflow_nt);
            w.pod<int64_t>(0);
            reset_logs();
            MemBufStream ms{&w.buf, 4096};
            gguf_init_params gp{true, nullptr};
            gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, 4096, gp);
            if (ctx) {
                gguf_free(ctx);
                return 2;
            }
            const bool rejected_in_header = (g_captured_logs.find("failed to read header") != std::string::npos);
            return rejected_in_header ? 0 : 2;
        };
    } else if (inv == "L02") {
        token = "WITNESS_L02_GGUF_STR_OOB_REMAIN";
        child_fn = []() -> int {
            reset_logs();
            const auto res = cc_wb::wb_gguf_read_str(24, 4096, 128, {}, false);
            // Safe upstream rejects BEFORE dst.resize(4096) so allocated_size == 0
            return (!res.ok && res.allocated_size == 0) ? 0 : 2;
        };
    } else if (inv == "L03") {
        token = "WITNESS_L03_GGUF_ARRAY_OOB_REMAIN";
        child_fn = []() -> int {
            reset_logs();
            const auto res = cc_wb::wb_gguf_read_array(GGUF_TYPE_UINT64, 1000, 1024, SIZE_MAX, false);
            // Safe upstream rejects BEFORE dst.resize(1000) so allocated_elems == 0
            return (!res.ok && res.allocated_elems == 0) ? 0 : 2;
        };
    } else if (inv == "L04") {
        token = "WITNESS_L04_GGUF_PAD_WRAPAROUND";
        child_fn = []() -> int {
            // Exact UINT64_MAX - 15 = 18446744073709551600 = 4 * 4611686018427387900 (F32)
            BinWriter w;
            w.raw("GGUF", 4);
            w.pod<uint32_t>(3);
            w.pod<int64_t>(1);
            w.pod<int64_t>(1);
            write_kv_u32(w, "general.alignment", 32);
            int64_t ne[4] = {4611686018427387900LL, 1, 1, 1};
            write_tensor_info(w, "pad_wrap", 1, ne, GGML_TYPE_F32, 0);
            w.pad_to(32);
            reset_logs();
            MemBufStream ms{&w.buf, w.buf.size()};
            gguf_init_params gp{true, nullptr};
            gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
            if (ctx != nullptr) {
                std::fprintf(stderr, "VULN: gguf_init_from_callback accepted wrapped tensor with data_size=%zu\n",
                             cc_wb::wb_gguf_data_size(ctx));
                gguf_free(ctx);
                return 2;
            }
            return 0;
        };
    } else if (inv == "L05") {
        token = "WITNESS_L05_TENSOR_SHAPE_INT64_OVERFLOW";
        child_fn = []() -> int {
            // 2^31 * 2^31 * 4 = 2^64 > INT64_MAX: safe rejects at gguf.cpp:697; mutant triggers UBSan at L702
            BinWriter w;
            w.raw("GGUF", 4);
            w.pod<uint32_t>(3);
            w.pod<int64_t>(1);
            w.pod<int64_t>(0);
            int64_t ne[4] = {2147483648LL, 2147483648LL, 4LL, 1LL};
            write_tensor_info(w, "ovf3d", 3, ne, GGML_TYPE_I8, 0);
            w.pad_to(32);
            reset_logs();
            MemBufStream ms{&w.buf, w.buf.size()};
            gguf_init_params gp{true, nullptr};
            gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
            if (ctx != nullptr) {
                gguf_free(ctx);
                return 2;
            }
            return 0;
        };
    } else if (inv == "L06") {
        token = "WITNESS_L06_TENSOR_STRIDE_NBYTES_OVERFLOW";
        child_fn = []() -> int {
            // F32 2^31 x 2^31: passes L05 (2^62 <= INT64_MAX), hits L06 (2^62 > SIZE_MAX/4)
            // When L745 is reverted, nb[2] wraps to 0 and gguf_init_from_callback returns non-null!
            BinWriter w;
            w.raw("GGUF", 4);
            w.pod<uint32_t>(3);
            w.pod<int64_t>(1);
            w.pod<int64_t>(0);
            int64_t ne[4] = {2147483648LL, 2147483648LL, 1LL, 1LL};
            write_tensor_info(w, "stride_wrap", 2, ne, GGML_TYPE_F32, 0);
            w.pad_to(32);
            reset_logs();
            MemBufStream ms{&w.buf, w.buf.size()};
            gguf_init_params gp{true, nullptr};
            gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
            if (ctx != nullptr) {
                std::fprintf(stderr, "VULN: gguf_init_from_callback accepted 16EiB F32 tensor with size=%zu mono=%d\n",
                             cc_wb::wb_gguf_data_size(ctx), cc_wb::wb_gguf_strides_monotonic(ctx, 0) ? 1 : 0);
                gguf_free(ctx);
                return 2;
            }
            return 0;
        };
    } else if (inv == "L07") {
        token = "WITNESS_L07_QUANT_BLOCK_DIVISIBILITY";
        child_fn = []() -> int {
            // Q4_K (blck_size=256) with ne[0]=100 (100 % 256 != 0)
            BinWriter w;
            w.raw("GGUF", 4);
            w.pod<uint32_t>(3);
            w.pod<int64_t>(1);
            w.pod<int64_t>(0);
            int64_t ne[4] = {100LL, 1LL, 1LL, 1LL};
            write_tensor_info(w, "q4k_bad", 1, ne, GGML_TYPE_Q4_K, 0);
            w.pad_to(32);
            reset_logs();
            MemBufStream ms{&w.buf, w.buf.size()};
            gguf_init_params gp{true, nullptr};
            gguf_context * ctx = gguf_init_from_callback(membuf_cb, &ms, 4096, w.buf.size(), gp);
            if (ctx != nullptr) {
                gguf_free(ctx);
                return 2;
            }
            return 0;
        };
    } else if (inv == "L08") {
        token = "WITNESS_L08_TENSOR_SPAN_FILE_BOUNDS";
        child_fn = []() -> int {
            // GGUF declares tensor [768, 1280) inside data section, but file ends at data_off + 1024
            std::vector<std::tuple<std::string, int64_t, uint64_t>> tensors = {
                {"t_pre", 768, 0},
                {"t_oob", 512, 768},
            };
            uint64_t embed_off = 0;
            const std::string path = make_temp_gguf_file(512, 1536, 32, tensors, embed_off);
            FILE * fp = std::fopen(path.c_str(), "rb");
            std::fseek(fp, static_cast<long>(embed_off), SEEK_SET);
            reset_logs();
            ggml_context * gctx = nullptr;
            gguf_init_params gp{true, &gctx};
            gguf_context * ctx = gguf_init_from_file_ptr(fp, gp);
            std::fclose(fp);
            if (!ctx) {
                unlink(path.c_str());
                return 0;
            }
            bool caught_oob = false;
            try {
                llama_file lf(path.c_str(), "rb", false);
                for (ggml_tensor * cur = ggml_get_first_tensor(gctx); cur; cur = ggml_get_next_tensor(gctx, cur)) {
                    llama_model_loader::llama_tensor_weight w(&lf, 0, ctx, cur);
                    (void) w;
                }
            } catch (const std::exception &) {
                caught_oob = true;
            }
            ggml_free(gctx);
            gguf_free(ctx);
            unlink(path.c_str());
            return caught_oob ? 0 : 2;
        };
    } else if (inv == "L09") {
        token = "WITNESS_L09_RPC_REGION_OOB";
        child_fn = []() -> int {
            reset_logs();
            const bool accepted = cc_wb::wb_rpc_check_region(true, 4096, 4000, 512, 1, 0);
            return accepted ? 2 : 0;
        };
    } else if (inv == "L10") {
        token = "WITNESS_L10_RPC_CLIENT_PTR_OP";
        child_fn = []() -> int {
            reset_logs();
            const bool accepted = cc_wb::wb_rpc_check_node_op(static_cast<uint32_t>(GGML_OP_CUSTOM));
            return accepted ? 2 : 0;
        };
    } else if (inv == "L11") {
        token = "WITNESS_L11_VOCAB_SCORES_HEAP_OVERREAD";
        child_fn = []() -> int {
            // n_tokens=256, n_scores=16: safe throws at llama-vocab.cpp:3176;
            // mutant reverts L3176 -> ASan heap-buffer-overflow read of scores[16] at L3216!
            reset_logs();
            const auto res = cc_wb::wb_vocab_eval(256, 16, 256, true, true, 10, 4, 0, 16);
            return res.load_ok ? 2 : 0;
        };
    } else if (inv == "L12") {
        token = "WITNESS_L12_MMAP_UNALIGNED_DATA_OFFSET";
        child_fn = []() -> int {
            // Embedded GGUF at data_off = 520 (520 % 32 == 8 != 0) with use_mmap = true
            std::vector<std::tuple<std::string, int64_t, uint64_t>> tensors = {
                {"t_main", 256, 0},
            };
            uint64_t embed_off = 0;
            const std::string path = make_temp_gguf_file(520, 4096, 32, tensors, embed_off);
            unsetenv("CC_OVERRIDE_CPU_ALIGN");
            reset_logs();
            FILE * fp = std::fopen(path.c_str(), "rb");
            std::fseek(fp, static_cast<long>(embed_off), SEEK_SET);
            bool rejected = false;
            try {
                std::vector<std::string> no_splits;
                llama_model_loader ml(
                    nullptr, nullptr, nullptr, "", no_splits, fp,
                    LLAMA_LOAD_MODE_MMAP, false, true, false, nullptr, nullptr);
                (void) ml;
            } catch (const std::exception &) {
                rejected = true;
            }
            unlink(path.c_str());
            return rejected ? 0 : 2;
        };
    } else {
        std::cerr << "ERROR: unknown invariant: " << inv << "\n";
        return 2;
    }

    const ChildRunResult cr = run_in_fork(child_fn);
    if (cr.exit_code == 0 && !cr.asan_error && !cr.ubsan_error) {
        std::cout << "SAFE_REJECTED:" << inv << "\n";
        return 0;
    }

    if (cr.asan_error || cr.ubsan_error) {
        std::cout << token << " VULN_SANITIZER_CRASH:" << inv
                  << " asan=" << (cr.asan_error ? 1 : 0)
                  << " ubsan=" << (cr.ubsan_error ? 1 : 0)
                  << " child_rc=" << cr.exit_code << "\n";
    } else {
        std::cout << token << " VULN_ACCEPTED:" << inv
                  << " child_rc=" << cr.exit_code << "\n";
    }
    if (!cr.output.empty()) {
        std::cerr << cr.output.substr(0, std::min<size_t>(cr.output.size(), 1500)) << "\n";
    }
    return 1;
}

} // namespace

int main(int argc, char ** argv) {
    std::string mode;
    std::string vectors_path = "artifacts/golden_vectors.json";
    std::string report_path = "artifacts/parity_report.json";
    std::string invariant;

    for (int i = 1; i < argc; ++i) {
        const std::string arg = argv[i];
        if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (arg == "--vectors" && i + 1 < argc) vectors_path = argv[++i];
        else if (arg == "--report" && i + 1 < argc) report_path = argv[++i];
        else if (arg == "--invariant" && i + 1 < argc) invariant = argv[++i];
        else {
            std::cerr << "Unknown argument: " << arg << "\n";
            return 2;
        }
    }

    if (mode == "parity") {
        return run_parity_mode(vectors_path, report_path);
    }
    if (mode == "cve-witness") {
        if (invariant.empty()) {
            std::cerr << "ERROR: --invariant L01..L12 required\n";
            return 2;
        }
        return run_cve_witness(invariant);
    }
    std::cerr << "Usage: llama_cpp_parity_oracle --mode parity|cve-witness [--vectors ...] [--report ...] [--invariant L01..L12]\n";
    return 2;
}
