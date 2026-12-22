#include "ggml-backend.h"
#include "llama-hparams.h"
#include "llama.h"
#include "transport.h"

#include <cstring>
#include <memory>
#include <vector>

// Minimal link shims strictly for non-tested subsystems (network sockets, split-file CLI,
// device registry lookup, and unused hparams accessors). Zero tested security guards live here.

struct socket_t::impl {
    std::vector<uint8_t> rx_buf;
    size_t rx_pos = 0;
};

socket_t::socket_t(std::unique_ptr<impl> p) : pimpl(std::move(p)) {}
socket_t::~socket_t() = default;

bool socket_t::send_data(const void * /*data*/, size_t /*size*/) { return true; }

bool socket_t::recv_data(void * data, size_t size) {
    if (!pimpl || pimpl->rx_pos + size > pimpl->rx_buf.size()) {
        return false;
    }
    if (size > 0) {
        std::memcpy(data, pimpl->rx_buf.data() + pimpl->rx_pos, size);
        pimpl->rx_pos += size;
    }
    return true;
}

bool socket_t::flush() { return true; }
socket_ptr socket_t::accept() { return nullptr; }
void socket_t::get_caps(uint8_t * local_caps) { std::memset(local_caps, 0, RPC_CONN_CAPS_SIZE); }
void socket_t::update_caps(const uint8_t * /*remote_caps*/) {}
const char * socket_t::transport_name() const { return "mem"; }
socket_ptr socket_t::create_server(const char * /*host*/, int /*port*/) { return nullptr; }
socket_ptr socket_t::connect(const char * /*host*/, int /*port*/) { return nullptr; }

bool rpc_transport_init() { return true; }
void rpc_transport_shutdown() {}

ggml_backend_dev_t ggml_backend_dev_by_type(enum ggml_backend_dev_type /*type*/) {
    return nullptr;
}

uint32_t llama_hparams::n_layer() const { return 1; }
uint32_t llama_hparams::n_head(uint32_t /*il*/) const { return 1; }
uint32_t llama_hparams::n_embd_head_v(uint32_t /*il*/) const { return 1; }
uint32_t llama_hparams::n_embd_inp() const { return 1; }
uint32_t llama_hparams::n_expert_used_max() const { return 0; }

int llama_split_path(char * /*split_path*/, size_t /*maxlen*/, const char * /*path_prefix*/, int /*split_no*/, int /*split_count*/) {
    return 0;
}

int llama_split_prefix(char * /*split_prefix*/, size_t /*maxlen*/, const char * /*split_path*/, int /*split_no*/, int /*split_count*/) {
    return 0;
}
