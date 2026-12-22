#include "ggml-backend.h"

#include <stddef.h>
#include <stdlib.h>

size_t __real_ggml_backend_buft_get_alignment(ggml_backend_buffer_type_t buft);

size_t __wrap_ggml_backend_buft_get_alignment(ggml_backend_buffer_type_t buft) {
    const char * ov = getenv("CC_OVERRIDE_CPU_ALIGN");
    if (ov != NULL && ov[0] != '\0') {
        unsigned long long v = strtoull(ov, NULL, 10);
        if (v > 0) {
            return (size_t) v;
        }
    }
    return __real_ggml_backend_buft_get_alignment(buft);
}
