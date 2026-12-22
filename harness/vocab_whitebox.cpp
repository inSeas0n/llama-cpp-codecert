// Real-upstream white-box translation unit for src/llama-vocab.cpp (5ceda6d).
// Directly compiles unmodified third_party/llama.cpp/src/llama-vocab.cpp so any patch
// to src/llama-vocab.cpp immediately affects both parity and CVE-reintro witnesses.

#include "whitebox_api.h"

#include <algorithm>
#include <cassert>
#include <cctype>
#include <cfloat>
#include <cmath>
#include <cstdarg>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <forward_list>
#include <limits>
#include <map>
#include <memory>
#include <queue>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "ggml.h"
#include "gguf.h"
#include "llama-impl.h"
#include "llama-model-loader.h"
#include "unicode.h"

#define private public
#include "llama-vocab.h"
#undef private

#include "llama-vocab.cpp"

namespace cc_wb {

VocabEvalOutcome wb_vocab_eval(
    uint32_t n_tokens,
    uint32_t n_scores,
    uint32_t n_toktypes,
    bool has_scores,
    bool has_toktypes,
    int32_t token,
    uint64_t piece_len,
    int32_t lstrip,
    int32_t buf_len) {
    VocabEvalOutcome out;

    gguf_context * gctx = gguf_init_empty();
    if (!gctx) {
        out.error = "gguf_init_empty failed";
        return out;
    }

    gguf_set_val_str(gctx, "general.architecture", "llama");
    gguf_set_val_str(gctx, "tokenizer.ggml.model", "llama");

    std::vector<std::string> tok_storage;
    std::vector<const char *> tok_ptrs;
    tok_storage.reserve(n_tokens);
    tok_ptrs.reserve(n_tokens);

    // Prepare the target token's string with exact piece_len (capped for load if INT32_MAX)
    const size_t safe_piece_len = (piece_len >= static_cast<uint64_t>(std::numeric_limits<int32_t>::max()))
        ? 4u
        : static_cast<size_t>(piece_len);
    const size_t lead_spaces = (lstrip > 0) ? std::min<size_t>(static_cast<size_t>(lstrip), safe_piece_len) : 0u;
    std::string target_piece(lead_spaces, ' ');
    target_piece.append(safe_piece_len - lead_spaces, 'x');

    for (uint32_t i = 0; i < n_tokens; ++i) {
        if (token >= 0 && static_cast<uint32_t>(token) == i) {
            tok_storage.push_back(target_piece);
        } else {
            tok_storage.push_back("t" + std::to_string(i));
        }
        tok_ptrs.push_back(tok_storage.back().c_str());
    }
    gguf_set_arr_str(gctx, "tokenizer.ggml.tokens", tok_ptrs.data(), n_tokens);

    if (has_scores) {
        std::vector<float> scores(n_scores, 0.0f);
        gguf_set_arr_data(gctx, "tokenizer.ggml.scores", GGUF_TYPE_FLOAT32, scores.data(), n_scores);
    }
    if (has_toktypes) {
        // LLAMA_TOKEN_TYPE_USER_DEFINED (4) exercises raw _try_copy without SPM whitespace escaping
        std::vector<int32_t> ttypes(n_toktypes, 4);
        gguf_set_arr_data(gctx, "tokenizer.ggml.token_type", GGUF_TYPE_INT32, ttypes.data(), n_toktypes);
    }

    try {
        std::vector<std::string> no_splits;
        llama_model_loader ml(
            gctx,
            nullptr,
            nullptr,
            "",
            no_splits,
            nullptr,
            LLAMA_LOAD_MODE_NONE,
            false,
            true,
            false,
            nullptr,
            nullptr);
        llama_vocab vocab;
        vocab.load(ml, ml.llm_kv);
        out.load_ok = true;

        // Clear cache so token_to_piece runs the uncached direct path with token bounds + _try_copy
        vocab.pimpl->cache_token_to_piece.clear();

        if (piece_len >= static_cast<uint64_t>(std::numeric_limits<int32_t>::max())) {
            // Caller tests INT32_MAX abort in a forked child via wb_vocab_piece_int32_max_aborts().
            out.piece_ok = false;
            out.error = "piece_len >= INT32_MAX";
            gguf_free(gctx);
            return out;
        }

        const size_t alloc_len = buf_len > 0 ? static_cast<size_t>(buf_len) : 1u;
        std::vector<char> dst(alloc_len, 0);
        const int32_t rc = vocab.token_to_piece(token, dst.data(), buf_len, lstrip, true);
        out.piece_rc = rc;
        out.piece_ok = (buf_len >= 0 && rc >= 0);
    } catch (const std::exception & ex) {
        out.error = ex.what();
        out.piece_ok = false;
    }

    gguf_free(gctx);
    return out;
}

bool wb_vocab_piece_int32_max_aborts() {
    gguf_context * gctx = gguf_init_empty();
    gguf_set_val_str(gctx, "general.architecture", "llama");
    gguf_set_val_str(gctx, "tokenizer.ggml.model", "llama");
    const char * toks[2] = {"a", "b"};
    gguf_set_arr_str(gctx, "tokenizer.ggml.tokens", toks, 2);
    int32_t ttypes[2] = {4, 4};
    gguf_set_arr_data(gctx, "tokenizer.ggml.token_type", GGUF_TYPE_INT32, ttypes, 2);

    std::vector<std::string> no_splits;
    llama_model_loader ml(
        gctx, nullptr, nullptr, "", no_splits, nullptr,
        LLAMA_LOAD_MODE_NONE, false, true, false, nullptr, nullptr);
    llama_vocab vocab;
    vocab.load(ml, ml.llm_kv);
    vocab.pimpl->cache_token_to_piece.clear();
    // Set token 1's text to exact INT32_MAX length to trigger real llama-vocab.cpp:4432 GGML_ABORT
    vocab.pimpl->id_to_token[1].text.assign(static_cast<size_t>(std::numeric_limits<int32_t>::max()), 'a');
    char tiny[8] = {};
    // Expected to call GGML_ABORT inside llama-vocab.cpp:4433
    (void) vocab.token_to_piece(1, tiny, 8, 0, true);
    gguf_free(gctx);
    return false;
}

} // namespace cc_wb
