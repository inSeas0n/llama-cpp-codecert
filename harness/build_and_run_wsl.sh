#!/usr/bin/env bash
set -euo pipefail

# LlamaCppCodeCert — Standalone Direct Real-Upstream WSL2/Linux C11+C++20 ASan+UBSan Harness
# Zero CMake bloat; compiles real third_party/llama.cpp@5ceda6d translation units directly
# with content-addressed SHA-256 object caching (or full cold build with --no-cache).

UPSTREAM_DIR="third_party/llama.cpp"
BUILD_DIR="build/wsl"
CACHE_DIR="/tmp/llamacpp_codecert_objcache"
USE_CACHE=1
MODE="parity"
VECTORS="artifacts/golden_vectors.json"
REPORT="artifacts/parity_report.json"
INVARIANT=""
CLEANUP_CACHE=0
CLEAN_BUILD_DIR=0

while [[ $# -gt 0 ]]; do
    case "$1" in
        --upstream-dir) UPSTREAM_DIR="$2"; shift 2 ;;
        --build-dir)    BUILD_DIR="$2"; shift 2 ;;
        --cache-dir)    CACHE_DIR="$2"; shift 2 ;;
        --no-cache)     USE_CACHE=0; shift ;;
        --cleanup-cache) CLEANUP_CACHE=1; shift ;;
        --clean-build-dir) CLEAN_BUILD_DIR=1; shift ;;
        --mode)         MODE="$2"; shift 2 ;;
        --vectors)      VECTORS="$2"; shift 2 ;;
        --report)       REPORT="$2"; shift 2 ;;
        --invariant)    INVARIANT="$2"; shift 2 ;;
        *) echo "Unknown flag: $1" >&2; exit 2 ;;
    esac
done

if [[ "$CLEAN_BUILD_DIR" -eq 1 ]]; then
    trap 'rm -rf "$BUILD_DIR"' EXIT
fi

if [[ "$CLEANUP_CACHE" -eq 1 ]]; then
    rm -rf "$CACHE_DIR"
fi

if [[ ! -d "$UPSTREAM_DIR/ggml/src" || ! -d "$UPSTREAM_DIR/src" ]]; then
    echo "ERROR: upstream directory missing real llama.cpp sources: $UPSTREAM_DIR" >&2
    exit 2
fi

mkdir -p "$BUILD_DIR"
if [[ "$USE_CACHE" -eq 1 ]]; then
    mkdir -p "$CACHE_DIR"
fi

# Minimal 5-macro ggml-version.h and 2-macro llama-version.h inside build scratch dir
cat > "$BUILD_DIR/ggml-version.h" <<'EOF'
#pragma once
#define GGML_VERSION "1.0.0"
#define GGML_COMMIT "5ceda6d"
#define GGML_VERSION_MAJOR (1)
#define GGML_VERSION_MINOR (0)
#define GGML_VERSION_PATCH (0)
EOF

cat > "$BUILD_DIR/llama-version.h" <<'EOF'
#pragma once
#define LLAMA_VERSION "0.0.0"
#define LLAMA_COMMIT "5ceda6d"
EOF

C_FLAGS=(-std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -D_GNU_SOURCE -Werror=implicit-function-declaration)
CXX_FLAGS=(-std=c++20 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer)
INC_GGML=(-I"$BUILD_DIR" -I"$UPSTREAM_DIR/ggml/include" -I"$UPSTREAM_DIR/ggml/src")
INC_RPC=("${INC_GGML[@]}" -I"$UPSTREAM_DIR/ggml/src/ggml-rpc" -Iharness)
INC_LLAMA=("${INC_GGML[@]}" -I"$UPSTREAM_DIR/include" -I"$UPSTREAM_DIR/src" -Iharness)
INC_ALL=("${INC_LLAMA[@]}" -I"$UPSTREAM_DIR/ggml/src/ggml-rpc")

# Hash key headers so any header patch (e.g., L08 llama-model-loader.h) invalidates affected TUs
CORE_HDR_HASH=$(cat \
    "$BUILD_DIR/ggml-version.h" \
    "$BUILD_DIR/llama-version.h" \
    "$UPSTREAM_DIR/ggml/include/ggml.h" \
    "$UPSTREAM_DIR/ggml/include/gguf.h" \
    "$UPSTREAM_DIR/ggml/include/ggml-backend.h" \
    "$UPSTREAM_DIR/ggml/src/ggml-impl.h" \
    "$UPSTREAM_DIR/src/llama-model-loader.h" \
    "$UPSTREAM_DIR/src/llama-vocab.h" \
    "$UPSTREAM_DIR/src/llama-mmap.h" \
    harness/whitebox_api.h | sha256sum | awk '{print $1}')

compile_tu() {
    local name="$1"
    local compiler="$2"
    local src="$3"
    local extra_dep="$4"
    shift 4
    local obj="$BUILD_DIR/${name}.o"

    local tu_hash
    if [[ -n "$extra_dep" ]]; then
        tu_hash=$( (printf '%s\n%s\n' "$CORE_HDR_HASH" "$compiler"; cat "$src" "$extra_dep") | sha256sum | awk '{print $1}' )
    else
        tu_hash=$( (printf '%s\n%s\n' "$CORE_HDR_HASH" "$compiler"; cat "$src") | sha256sum | awk '{print $1}' )
    fi
    local cached="$CACHE_DIR/${name}_${tu_hash}.o"

    if [[ "$USE_CACHE" -eq 1 && -f "$cached" ]]; then
        cp "$cached" "$obj"
        return 0
    fi

    "$compiler" "$@" -c "$src" -o "$obj"

    if [[ "$USE_CACHE" -eq 1 ]]; then
        local tmp_c="$CACHE_DIR/.tmp_${name}_${tu_hash}_$$.o"
        cp "$obj" "$tmp_c" && mv -f "$tmp_c" "$cached"
    fi
}

T0_NS=$(date +%s%N)

# Parallel C11 + C++20 compilation of all real upstream translation units + white-box harnesses
compile_tu ggml              clang   "$UPSTREAM_DIR/ggml/src/ggml.c"             "" "${C_FLAGS[@]}" "${INC_GGML[@]}" &
compile_tu ggml_quants       clang   "$UPSTREAM_DIR/ggml/src/ggml-quants.c"      "" "${C_FLAGS[@]}" "${INC_GGML[@]}" &
compile_tu ggml_alloc        clang   "$UPSTREAM_DIR/ggml/src/ggml-alloc.c"       "" "${C_FLAGS[@]}" "${INC_GGML[@]}" &
compile_tu align_wrap        clang   harness/align_wrap.c                        "" "${C_FLAGS[@]}" "${INC_GGML[@]}" &
compile_tu ggml_threading    clang++ "$UPSTREAM_DIR/ggml/src/ggml-threading.cpp" "" "${CXX_FLAGS[@]}" "${INC_GGML[@]}" &
compile_tu ggml_backend      clang++ "$UPSTREAM_DIR/ggml/src/ggml-backend.cpp"   "" "${CXX_FLAGS[@]}" "${INC_GGML[@]}" &
compile_tu ggml_backend_meta clang++ "$UPSTREAM_DIR/ggml/src/ggml-backend-meta.cpp" "" "${CXX_FLAGS[@]}" "${INC_GGML[@]}" &
compile_tu rpc_log           clang++ "$UPSTREAM_DIR/ggml/src/ggml-rpc/log.cpp"   "" "${CXX_FLAGS[@]}" "${INC_RPC[@]}" &
compile_tu llama_impl        clang++ "$UPSTREAM_DIR/src/llama-impl.cpp"          "" "${CXX_FLAGS[@]}" "${INC_LLAMA[@]}" &
compile_tu llama_arch        clang++ "$UPSTREAM_DIR/src/llama-arch.cpp"          "" "${CXX_FLAGS[@]}" "${INC_LLAMA[@]}" &
compile_tu unicode           clang++ "$UPSTREAM_DIR/src/unicode.cpp"             "" "${CXX_FLAGS[@]}" "${INC_LLAMA[@]}" &
compile_tu unicode_data      clang++ "$UPSTREAM_DIR/src/unicode-data.cpp"        "" "${CXX_FLAGS[@]}" "${INC_LLAMA[@]}" &
compile_tu llama_vocab_regex clang++ "$UPSTREAM_DIR/src/llama-vocab-regex.cpp"   "" "${CXX_FLAGS[@]}" "${INC_LLAMA[@]}" &
compile_tu llama_mmap        clang++ "$UPSTREAM_DIR/src/llama-mmap.cpp"          "" "${CXX_FLAGS[@]}" "${INC_LLAMA[@]}" &
compile_tu llama_loader      clang++ "$UPSTREAM_DIR/src/llama-model-loader.cpp"  "" "${CXX_FLAGS[@]}" "${INC_LLAMA[@]}" &
compile_tu gguf_wb           clang++ harness/gguf_whitebox.cpp  "$UPSTREAM_DIR/ggml/src/gguf.cpp" "${CXX_FLAGS[@]}" "${INC_ALL[@]}" &
compile_tu rpc_wb            clang++ harness/rpc_whitebox.cpp   "$UPSTREAM_DIR/ggml/src/ggml-rpc/ggml-rpc.cpp" "${CXX_FLAGS[@]}" "${INC_ALL[@]}" &
compile_tu vocab_wb          clang++ harness/vocab_whitebox.cpp "$UPSTREAM_DIR/src/llama-vocab.cpp" "${CXX_FLAGS[@]}" "${INC_ALL[@]}" &
compile_tu stubs             clang++ harness/upstream_stubs.cpp                  "" "${CXX_FLAGS[@]}" "${INC_ALL[@]}" &
compile_tu oracle            clang++ harness/llama_cpp_parity_oracle.cpp         "" "${CXX_FLAGS[@]}" "${INC_ALL[@]}" &

FAIL=0
for job in $(jobs -p); do
    wait "$job" || FAIL=1
done
if [[ "$FAIL" -ne 0 ]]; then
    echo "ERROR: compilation failed" >&2
    exit 1
fi

BIN="$BUILD_DIR/llama_cpp_parity_oracle"
clang++ -fsanitize=address,undefined \
    "$BUILD_DIR/oracle.o" \
    "$BUILD_DIR/gguf_wb.o" \
    "$BUILD_DIR/rpc_wb.o" \
    "$BUILD_DIR/vocab_wb.o" \
    "$BUILD_DIR/stubs.o" \
    "$BUILD_DIR/align_wrap.o" \
    "$BUILD_DIR/ggml.o" \
    "$BUILD_DIR/ggml_quants.o" \
    "$BUILD_DIR/ggml_alloc.o" \
    "$BUILD_DIR/ggml_threading.o" \
    "$BUILD_DIR/ggml_backend.o" \
    "$BUILD_DIR/ggml_backend_meta.o" \
    "$BUILD_DIR/rpc_log.o" \
    "$BUILD_DIR/llama_impl.o" \
    "$BUILD_DIR/llama_arch.o" \
    "$BUILD_DIR/unicode.o" \
    "$BUILD_DIR/unicode_data.o" \
    "$BUILD_DIR/llama_vocab_regex.o" \
    "$BUILD_DIR/llama_mmap.o" \
    "$BUILD_DIR/llama_loader.o" \
    -Wl,--wrap=ggml_backend_buft_get_alignment \
    -lpthread -lm -o "$BIN"

T1_NS=$(date +%s%N)
BUILD_MS=$(( (T1_NS - T0_NS) / 1000000 ))
echo "BUILD_OK: wall_ms=${BUILD_MS} cache=${USE_CACHE}"

export ASAN_OPTIONS="detect_leaks=0:abort_on_error=1:halt_on_error=1"
export UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1"

if [[ "$MODE" == "parity" ]]; then
    "$BIN" --mode parity --vectors "$VECTORS" --report "$REPORT"
elif [[ "$MODE" == "cve-witness" ]]; then
    "$BIN" --mode cve-witness --invariant "$INVARIANT"
elif [[ "$MODE" == "both" ]]; then
    "$BIN" --mode parity --vectors "$VECTORS" --report "$REPORT"
    for inv in L01 L02 L03 L04 L05 L06 L07 L08 L09 L10 L11 L12; do
        "$BIN" --mode cve-witness --invariant "$inv"
    done
else
    echo "ERROR: unknown --mode $MODE" >&2
    exit 2
fi
