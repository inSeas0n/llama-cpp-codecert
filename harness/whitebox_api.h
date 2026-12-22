#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

struct gguf_context;
struct ggml_tensor;

namespace cc_wb {

// --- GGUF White-Box (directly compiled from third_party/llama.cpp/ggml/src/gguf.cpp) ---
size_t wb_sizeof_gguf_tensor_info();
size_t wb_sizeof_gguf_kv();

struct GgufSizeMaxGuard {
    size_t prev;
    explicit GgufSizeMaxGuard(size_t val);
    ~GgufSizeMaxGuard();
};

struct StrReadOutcome {
    bool ok = false;
    size_t allocated_size = 0;
    std::string value;
};

StrReadOutcome wb_gguf_read_str(
    uint64_t cur_off,
    uint64_t str_len,
    uint64_t file_len,
    const std::vector<uint8_t> & payload_bytes,
    bool zero_fill_large);

struct ArrayReadOutcome {
    bool ok = false;
    size_t allocated_elems = 0;
    bool callback_invoked = false;
};

ArrayReadOutcome wb_gguf_read_array(
    uint32_t elem_type,
    uint64_t n,
    uint64_t nbytes_remain,
    size_t size_max,
    bool probe_large_guards_only);

bool wb_gguf_strides_monotonic(const gguf_context * ctx, size_t tensor_idx);
size_t wb_gguf_data_size(const gguf_context * ctx);

// --- RPC White-Box (directly compiled from third_party/llama.cpp/ggml/src/ggml-rpc/ggml-rpc.cpp) ---
bool wb_rpc_check_region(
    bool tensor_valid,
    uint64_t tensor_nbytes,
    uint64_t offset,
    uint64_t size,
    uint64_t n_copies,
    uint64_t stride);

bool wb_rpc_set_tensor_hdr_check(uint64_t input_size);

bool wb_rpc_tensor_nbytes_check(
    uint32_t type,
    const uint32_t ne[4],
    const uint32_t nb[4],
    uint64_t & out_nbytes);

bool wb_rpc_eval_graph_node(
    uint64_t id,
    uint32_t op_id,
    uint32_t cur_idx,
    uint32_t n_tensors,
    uint32_t src_idx,
    bool has_buf,
    bool has_data,
    bool has_src,
    bool is_duplicate_id);

bool wb_rpc_check_node_op(uint32_t op_id);

// --- Vocab White-Box (directly compiled from third_party/llama.cpp/src/llama-vocab.cpp) ---
struct VocabEvalOutcome {
    bool load_ok = false;
    bool piece_ok = false;
    int32_t piece_rc = 0;
    std::string error;
};

VocabEvalOutcome wb_vocab_eval(
    uint32_t n_tokens,
    uint32_t n_scores,
    uint32_t n_toktypes,
    bool has_scores,
    bool has_toktypes,
    int32_t token,
    uint64_t piece_len,
    int32_t lstrip,
    int32_t buf_len);

bool wb_vocab_piece_int32_max_aborts();

} // namespace cc_wb
