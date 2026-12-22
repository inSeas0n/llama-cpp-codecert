import LlamaCppCodeCert

/-
  EmitGoldenVectors.lean — Executable Lean 4.37.0 Golden Vector Emitter (144 Rows = 12/Invariant)
  Evaluates every Tier-2 executable model on 12 boundary accept/reject cases (6 accept + 6 reject,
  including exact boundary values and every BugInjection witness) per invariant L01..L12, writes
  deterministic LF JSON to `../artifacts/golden_vectors.json`, and writes bare-basename SHA-256
  sidecar `../artifacts/golden_vectors.json.sha256`.
-/

open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.Spec.Tensor
open LlamaCppCodeCert.Spec.RpcLoader

/-! ### Formatting Helpers -/

private def bstr (b : Bool) : String :=
  if b then "true" else "false"

private def qstr (s : String) : String :=
  "\"" ++ s ++ "\""

private def natListJson (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def mkRow (id inv pillar label : String) (expected : Bool) (paramsJson : String) : String :=
  "    {" ++
    "\"id\": " ++ qstr id ++ ", " ++
    "\"invariant\": " ++ qstr inv ++ ", " ++
    "\"pillar\": " ++ qstr pillar ++ ", " ++
    "\"label\": " ++ qstr label ++ ", " ++
    "\"expected\": " ++ bstr expected ++ ", " ++
    "\"params\": {" ++ paramsJson ++ "}" ++
  "}"

/-! ### Fast Pure-Init FIPS 180-4 SHA-256 over UTF-8 `ByteArray` for Sidecar Emission -/

private def sha256KArr : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexDigit (n : UInt32) : Char :=
  let v := (n &&& 0xf).toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def u32ToHex (x : UInt32) : String :=
  String.ofList [
    hexDigit (x >>> 28), hexDigit (x >>> 24), hexDigit (x >>> 20), hexDigit (x >>> 16),
    hexDigit (x >>> 12), hexDigit (x >>> 8),  hexDigit (x >>> 4),  hexDigit x
  ]

private def sha256HexBytes (data : ByteArray) : String := Id.run do
  let bitLen : UInt64 := data.size.toUInt64 * 8
  let mut buf := data.push 0x80
  while buf.size % 64 != 56 do
    buf := buf.push 0x00
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    buf := buf.push ((bitLen >>> shift.toUInt64) &&& 0xff).toUInt8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let nBlocks := buf.size / 64
  for bIdx in [:nBlocks] do
    let base := bIdx * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      let off := base + i * 4
      let b0 := (buf.get! off).toUInt32
      let b1 := (buf.get! (off + 1)).toUInt32
      let b2 := (buf.get! (off + 2)).toUInt32
      let b3 := (buf.get! (off + 3)).toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + s1 + ch + sha256KArr[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      h := g; g := f; f := e; e := d + t1
      d := c; c := b; b := a; a := t1 + t2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Golden Vector Rows (12 per Invariant × 12 Invariants = 144 Rows) -/

private def l01Rows : List String :=
  let cases : List (String × String × GgufHeaderInput) := [
    ("L01-01", "accept_v3_benign_witness", LlamaCppCodeCert.BugInjection.L01.benignWitness),
    ("L01-02", "accept_v2_minimal_24b", { magic := ggufMagicBytes, fileLen := 24, version := 2, nTensors := 0, nKv := 0, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-03", "accept_v3_single_tensor_kv", { magic := ggufMagicBytes, fileLen := 512, version := 3, nTensors := 1, nKv := 1, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-04", "accept_v3_large_model_1000t", { magic := ggufMagicBytes, fileLen := 1048576, version := 3, nTensors := 1000, nKv := 256, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-05", "accept_v3_exact_max_n_tensors", { magic := ggufMagicBytes, fileLen := 4096, version := 3, nTensors := 48038396025285290, nKv := 0, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-06", "accept_v2_exact_max_n_kv", { magic := ggufMagicBytes, fileLen := 4096, version := 2, nTensors := 0, nKv := 209622091746699450, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-07", "reject_attack_overflow_n_tensors", LlamaCppCodeCert.BugInjection.L01.attackWitness),
    ("L01-08", "reject_overflow_n_kv", { magic := ggufMagicBytes, fileLen := 4096, version := 3, nTensors := 1, nKv := 209622091746699451, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-09", "reject_negative_n_tensors", { magic := ggufMagicBytes, fileLen := 4096, version := 3, nTensors := -1, nKv := 4, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-10", "reject_legacy_gguf_v1", { magic := ggufMagicBytes, fileLen := 4096, version := 1, nTensors := 4, nKv := 4, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-11", "reject_endian_swapped_v3", { magic := ggufMagicBytes, fileLen := 4096, version := 50331648, nTensors := 4, nKv := 4, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax }),
    ("L01-12", "reject_truncated_23b_header", { magic := ggufMagicBytes, fileLen := 23, version := 3, nTensors := 0, nKv := 0, tensorInfoSize := 384, kvSize := 88, sizeMax := u64SizeMax })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := ggufHeaderAccept inp
    let params :=
      "\"magic\": " ++ natListJson inp.magic ++ ", " ++
      "\"file_len\": " ++ toString inp.fileLen ++ ", " ++
      "\"version\": " ++ toString inp.version ++ ", " ++
      "\"n_tensors\": " ++ toString inp.nTensors ++ ", " ++
      "\"n_kv\": " ++ toString inp.nKv ++ ", " ++
      "\"tensor_info_size\": " ++ toString inp.tensorInfoSize ++ ", " ++
      "\"kv_size\": " ++ toString inp.kvSize ++ ", " ++
      "\"size_max\": " ++ toString inp.sizeMax
    mkRow id "L01" "ByteSec" lbl exp params

private def l02Rows : List String :=
  let cases : List (String × String × GgufStrInput) := [
    ("L02-01", "accept_benign_key_llama", LlamaCppCodeCert.BugInjection.L02.benignWitness),
    ("L02-02", "accept_empty_value_str", { curOff := 24, strLen := 0, fileLen := 32, isKey := false, isTensorName := false, bytes := [] }),
    ("L02-03", "accept_exact_eof_str", { curOff := 24, strLen := 16, fileLen := 48, isKey := false, isTensorName := false, bytes := [] }),
    ("L02-04", "accept_tensor_name_63b", { curOff := 64, strLen := 3, fileLen := 128, isKey := false, isTensorName := true, bytes := [98, 108, 107] }),
    ("L02-05", "accept_max_1gib_value_str", { curOff := 0, strLen := ggufMaxStringLength, fileLen := ggufMaxStringLength + 8, isKey := false, isTensorName := false, bytes := [] }),
    ("L02-06", "accept_key_single_char", { curOff := 24, strLen := 1, fileLen := 33, isKey := true, isTensorName := false, bytes := [107] }),
    ("L02-07", "reject_attack_oob_4096_in_128", LlamaCppCodeCert.BugInjection.L02.attackWitness),
    ("L02-08", "reject_exceeds_1gib_ceiling", { curOff := 0, strLen := ggufMaxStringLength + 1, fileLen := ggufMaxStringLength + 64, isKey := false, isTensorName := false, bytes := [] }),
    ("L02-09", "reject_key_with_nul_byte", { curOff := 24, strLen := 4, fileLen := 128, isKey := true, isTensorName := false, bytes := [107, 101, 0, 121] }),
    ("L02-10", "reject_empty_key", { curOff := 24, strLen := 0, fileLen := 128, isKey := true, isTensorName := false, bytes := [] }),
    ("L02-11", "reject_tensor_name_ge_64", { curOff := 24, strLen := 64, fileLen := 256, isKey := false, isTensorName := true, bytes := List.replicate 64 97 }),
    ("L02-12", "reject_truncated_8b_len_prefix", { curOff := 124, strLen := 0, fileLen := 128, isKey := false, isTensorName := false, bytes := [] })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := ggufStrAccept inp
    let params :=
      "\"cur_off\": " ++ toString inp.curOff ++ ", " ++
      "\"str_len\": " ++ toString inp.strLen ++ ", " ++
      "\"file_len\": " ++ toString inp.fileLen ++ ", " ++
      "\"is_key\": " ++ bstr inp.isKey ++ ", " ++
      "\"is_tensor_name\": " ++ bstr inp.isTensorName ++ ", " ++
      "\"bytes\": " ++ natListJson inp.bytes
    mkRow id "L02" "ByteSec" lbl exp params

private def l03Rows : List String :=
  let cases : List (String × String × GgufArrayInput) := [
    ("L03-01", "accept_benign_u32_64", LlamaCppCodeCert.BugInjection.L03.benignWitness),
    ("L03-02", "accept_empty_f32_array", { elemType := 6, n := 0, nbytesRemain := 0, sizeMax := u64SizeMax }),
    ("L03-03", "accept_exact_fit_str_array", { elemType := 8, n := 32, nbytesRemain := 256, sizeMax := u64SizeMax }),
    ("L03-04", "accept_exact_fit_bool_array", { elemType := 7, n := 1024, nbytesRemain := 1024, sizeMax := u64SizeMax }),
    ("L03-05", "accept_max_1g_u8_array", { elemType := 0, n := ggufMaxArrayElements, nbytesRemain := ggufMaxArrayElements, sizeMax := u64SizeMax }),
    ("L03-06", "accept_f64_16_elems", { elemType := 12, n := 16, nbytesRemain := 128, sizeMax := u64SizeMax }),
    ("L03-07", "reject_attack_u64_oob_remain", LlamaCppCodeCert.BugInjection.L03.attackWitness),
    ("L03-08", "reject_nested_gguf_type_array", { elemType := 9, n := 4, nbytesRemain := 4096, sizeMax := u64SizeMax }),
    ("L03-09", "reject_invalid_elem_type_13", { elemType := 13, n := 4, nbytesRemain := 4096, sizeMax := u64SizeMax }),
    ("L03-10", "reject_exceeds_max_array_elements", { elemType := 0, n := ggufMaxArrayElements + 1, nbytesRemain := ggufMaxArrayElements + 1024, sizeMax := u64SizeMax }),
    ("L03-11", "reject_str_array_short_by_1b", { elemType := 8, n := 32, nbytesRemain := 255, sizeMax := u64SizeMax }),
    ("L03-12", "reject_mul_overflow_small_smax", { elemType := 10, n := 16, nbytesRemain := 1024, sizeMax := 64 })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := ggufArrayAccept inp
    let params :=
      "\"elem_type\": " ++ toString inp.elemType ++ ", " ++
      "\"n\": " ++ toString inp.n ++ ", " ++
      "\"nbytes_remain\": " ++ toString inp.nbytesRemain ++ ", " ++
      "\"size_max\": " ++ toString inp.sizeMax
    mkRow id "L03" "ByteSec" lbl exp params

private def l04Rows : List String :=
  let cases : List (String × String × GgufAlignPadInput) := [
    ("L04-01", "accept_benign_align32", LlamaCppCodeCert.BugInjection.L04.benignWitness),
    ("L04-02", "accept_align1_zero_bytes", { nbytes := 0, accSize := 0, alignment := 1, sizeMax := u64SizeMax }),
    ("L04-03", "accept_align64_unaligned_nbytes", { nbytes := 33, accSize := 64, alignment := 64, sizeMax := u64SizeMax }),
    ("L04-04", "accept_align4096_page", { nbytes := 4097, accSize := 8192, alignment := 4096, sizeMax := u64SizeMax }),
    ("L04-05", "accept_exact_pad_ceiling", { nbytes := u64SizeMax - 31, accSize := 0, alignment := 32, sizeMax := u64SizeMax }),
    ("L04-06", "accept_exact_acc_ceiling", { nbytes := 32, accSize := u64SizeMax - 32, alignment := 32, sizeMax := u64SizeMax }),
    ("L04-07", "reject_attack_pad_wraparound", LlamaCppCodeCert.BugInjection.L04.attackWitness),
    ("L04-08", "reject_zero_alignment", { nbytes := 64, accSize := 0, alignment := 0, sizeMax := u64SizeMax }),
    ("L04-09", "reject_non_pow2_align24", { nbytes := 64, accSize := 0, alignment := 24, sizeMax := u64SizeMax }),
    ("L04-10", "reject_non_pow2_align3", { nbytes := 64, accSize := 0, alignment := 3, sizeMax := u64SizeMax }),
    ("L04-11", "reject_acc_overflow_by_1", { nbytes := 32, accSize := u64SizeMax - 31, alignment := 32, sizeMax := u64SizeMax }),
    ("L04-12", "reject_pad_overflow_align64", { nbytes := u64SizeMax - 62, accSize := 0, alignment := 64, sizeMax := u64SizeMax })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := ggufAlignPadAccept inp
    let params :=
      "\"nbytes\": " ++ toString inp.nbytes ++ ", " ++
      "\"acc_size\": " ++ toString inp.accSize ++ ", " ++
      "\"alignment\": " ++ toString inp.alignment ++ ", " ++
      "\"size_max\": " ++ toString inp.sizeMax
    mkRow id "L04" "AbstractEqSat" lbl exp params

private def l05Rows : List String :=
  let cases : List (String × String × TensorShapeInput) := [
    ("L05-01", "accept_benign_4096x4096", LlamaCppCodeCert.BugInjection.L05.benignWitness),
    ("L05-02", "accept_1d_zero_tensor", { nDims := 1, ne0 := 0, ne1 := 1, ne2 := 1, ne3 := 1 }),
    ("L05-03", "accept_4d_kv_cache", { nDims := 4, ne0 := 128, ne1 := 32, ne2 := 8192, ne3 := 2 }),
    ("L05-04", "accept_zero_in_dim2_safe", { nDims := 3, ne0 := 4294967296, ne1 := 1, ne2 := 0, ne3 := 1 }),
    ("L05-05", "accept_exact_int64_max_1d", { nDims := 1, ne0 := int64Max, ne1 := 1, ne2 := 1, ne3 := 1 }),
    ("L05-06", "accept_2d_exact_fit_2p62", { nDims := 2, ne0 := 2147483648, ne1 := 2147483648, ne2 := 1, ne3 := 1 }),
    ("L05-07", "reject_attack_3d_int64_overflow", LlamaCppCodeCert.BugInjection.L05.attackWitness),
    ("L05-08", "reject_ndims_0", { nDims := 0, ne0 := 64, ne1 := 1, ne2 := 1, ne3 := 1 }),
    ("L05-09", "reject_ndims_5_exceeds_max", { nDims := 5, ne0 := 64, ne1 := 1, ne2 := 1, ne3 := 1 }),
    ("L05-10", "reject_negative_ne0", { nDims := 2, ne0 := -16, ne1 := 64, ne2 := 1, ne3 := 1 }),
    ("L05-11", "reject_negative_ne2", { nDims := 3, ne0 := 64, ne1 := 64, ne2 := -1, ne3 := 1 }),
    ("L05-12", "reject_2d_overflow_by_2", { nDims := 2, ne0 := 3037000500, ne1 := 3037000500, ne2 := 1, ne3 := 1 })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := tensorShapeAccept inp
    let params :=
      "\"n_dims\": " ++ toString inp.nDims ++ ", " ++
      "\"ne0\": " ++ toString inp.ne0 ++ ", " ++
      "\"ne1\": " ++ toString inp.ne1 ++ ", " ++
      "\"ne2\": " ++ toString inp.ne2 ++ ", " ++
      "\"ne3\": " ++ toString inp.ne3
    mkRow id "L05" "AbstractEqSat" lbl exp params

private def l06Rows : List String :=
  let cases : List (String × String × TensorStrideInput) := [
    ("L06-01", "accept_benign_q4k_4096x1024", LlamaCppCodeCert.BugInjection.L06.benignWitness),
    ("L06-02", "accept_f32_scalar_1x1x1x1", { ne0 := 1, ne1 := 1, ne2 := 1, ne3 := 1, blckSize := 1, typeSize := 4, sizeMax := u64Max }),
    ("L06-03", "accept_q4_0_single_block", { ne0 := 32, ne1 := 1, ne2 := 1, ne3 := 1, blckSize := 32, typeSize := 18, sizeMax := u64Max }),
    ("L06-04", "accept_f16_4d_attention", { ne0 := 128, ne1 := 64, ne2 := 32, ne3 := 4, blckSize := 1, typeSize := 2, sizeMax := u64Max }),
    ("L06-05", "accept_q8_0_large_mlp", { ne0 := 11008, ne1 := 4096, ne2 := 1, ne3 := 1, blckSize := 32, typeSize := 34, sizeMax := u64Max }),
    ("L06-06", "accept_exact_smax_bound", { ne0 := 16, ne1 := 4, ne2 := 2, ne3 := 2, blckSize := 1, typeSize := 4, sizeMax := 1024 }),
    ("L06-07", "reject_attack_nbytes_u64_overflow", LlamaCppCodeCert.BugInjection.L06.attackWitness),
    ("L06-08", "reject_zero_blck_size", { ne0 := 64, ne1 := 1, ne2 := 1, ne3 := 1, blckSize := 0, typeSize := 4, sizeMax := u64Max }),
    ("L06-09", "reject_zero_type_size", { ne0 := 64, ne1 := 1, ne2 := 1, ne3 := 1, blckSize := 1, typeSize := 0, sizeMax := u64Max }),
    ("L06-10", "reject_ne0_lt_blck_size", { ne0 := 16, ne1 := 1, ne2 := 1, ne3 := 1, blckSize := 32, typeSize := 18, sizeMax := u64Max }),
    ("L06-11", "reject_zero_ne1_non_mono", { ne0 := 32, ne1 := 0, ne2 := 1, ne3 := 1, blckSize := 32, typeSize := 18, sizeMax := u64Max }),
    ("L06-12", "reject_exceeds_smax_by_4b", { ne0 := 16, ne1 := 4, ne2 := 2, ne3 := 2, blckSize := 1, typeSize := 4, sizeMax := 1020 })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := tensorStrideBytesAccept inp
    let params :=
      "\"ne0\": " ++ toString inp.ne0 ++ ", " ++
      "\"ne1\": " ++ toString inp.ne1 ++ ", " ++
      "\"ne2\": " ++ toString inp.ne2 ++ ", " ++
      "\"ne3\": " ++ toString inp.ne3 ++ ", " ++
      "\"blck_size\": " ++ toString inp.blckSize ++ ", " ++
      "\"type_size\": " ++ toString inp.typeSize ++ ", " ++
      "\"size_max\": " ++ toString inp.sizeMax
    mkRow id "L06" "AbstractEqSat" lbl exp params

private def l07Rows : List String :=
  let cases : List (String × String × QuantBlockInput) := [
    ("L07-01", "accept_benign_q4k_4096", LlamaCppCodeCert.BugInjection.L07.benignWitness),
    ("L07-02", "accept_f32_any_ne0", { typeId := 0, ne0 := 137, blckSize := 1, typeSize := 4, maxRowBytes := 1048576 }),
    ("L07-03", "accept_q4_0_32", { typeId := 2, ne0 := 32, blckSize := 32, typeSize := 18, maxRowBytes := 1048576 }),
    ("L07-04", "accept_q8_0_4096", { typeId := 8, ne0 := 4096, blckSize := 32, typeSize := 34, maxRowBytes := 1048576 }),
    ("L07-05", "accept_q6_k_exact_row_cap", { typeId := 14, ne0 := 256, blckSize := 256, typeSize := 210, maxRowBytes := 210 }),
    ("L07-06", "accept_bf16_zero_row", { typeId := 30, ne0 := 0, blckSize := 1, typeSize := 2, maxRowBytes := 1024 }),
    ("L07-07", "reject_attack_q4k_unaligned_100", LlamaCppCodeCert.BugInjection.L07.attackWitness),
    ("L07-08", "reject_removed_q4_2_zero_qk", { typeId := 4, ne0 := 256, blckSize := 0, typeSize := 0, maxRowBytes := 1048576 }),
    ("L07-09", "reject_type_id_out_of_range_144", { typeId := 144, ne0 := 256, blckSize := 32, typeSize := 18, maxRowBytes := 1048576 }),
    ("L07-10", "reject_q4_0_unaligned_33", { typeId := 2, ne0 := 33, blckSize := 32, typeSize := 18, maxRowBytes := 1048576 }),
    ("L07-11", "reject_q6_k_row_bytes_overflow", { typeId := 14, ne0 := 512, blckSize := 256, typeSize := 210, maxRowBytes := 419 }),
    ("L07-12", "reject_zero_type_size", { typeId := 12, ne0 := 256, blckSize := 256, typeSize := 0, maxRowBytes := 1048576 })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := quantBlockAccept inp
    let params :=
      "\"type_id\": " ++ toString inp.typeId ++ ", " ++
      "\"ne0\": " ++ toString inp.ne0 ++ ", " ++
      "\"blck_size\": " ++ toString inp.blckSize ++ ", " ++
      "\"type_size\": " ++ toString inp.typeSize ++ ", " ++
      "\"max_row_bytes\": " ++ toString inp.maxRowBytes
    mkRow id "L07" "AbstractEqSat" lbl exp params

private def l08Rows : List String :=
  let cases : List (String × String × TensorSpanInput) := [
    ("L08-01", "accept_benign_tensor_span", LlamaCppCodeCert.BugInjection.L08.benignWitness),
    ("L08-02", "accept_first_tensor_off0", { dataOff := 128, dataSize := 2048, fileSize := 2176, tensorOff := 0, tensorBytes := 512, expectedOff := 0, alignment := 32 }),
    ("L08-03", "accept_exact_end_of_file", { dataOff := 512, dataSize := 1024, fileSize := 1536, tensorOff := 512, tensorBytes := 512, expectedOff := 512, alignment := 32 }),
    ("L08-04", "accept_zero_byte_tensor", { dataOff := 64, dataSize := 64, fileSize := 128, tensorOff := 64, tensorBytes := 0, expectedOff := 64, alignment := 64 }),
    ("L08-05", "accept_align4096_second_tensor", { dataOff := 4096, dataSize := 16384, fileSize := 20480, tensorOff := 4096, tensorBytes := 4096, expectedOff := 4096, alignment := 4096 }),
    ("L08-06", "accept_file_with_trailing_bytes", { dataOff := 256, dataSize := 1024, fileSize := 4096, tensorOff := 0, tensorBytes := 1024, expectedOff := 0, alignment := 32 }),
    ("L08-07", "reject_attack_tensor_oob_data", LlamaCppCodeCert.BugInjection.L08.attackWitness),
    ("L08-08", "reject_mismatched_expected_off", { dataOff := 512, dataSize := 1024, fileSize := 1536, tensorOff := 128, tensorBytes := 256, expectedOff := 256, alignment := 32 }),
    ("L08-09", "reject_overlapping_back_offset", { dataOff := 512, dataSize := 1024, fileSize := 1536, tensorOff := 0, tensorBytes := 256, expectedOff := 256, alignment := 32 }),
    ("L08-10", "reject_data_section_exceeds_file", { dataOff := 512, dataSize := 1025, fileSize := 1536, tensorOff := 0, tensorBytes := 256, expectedOff := 0, alignment := 32 }),
    ("L08-11", "reject_tensor_exceeds_by_1b", { dataOff := 512, dataSize := 1024, fileSize := 1536, tensorOff := 512, tensorBytes := 513, expectedOff := 512, alignment := 32 }),
    ("L08-12", "reject_non_pow2_alignment", { dataOff := 512, dataSize := 1024, fileSize := 1536, tensorOff := 0, tensorBytes := 256, expectedOff := 0, alignment := 48 })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := tensorSpanAccept inp
    let params :=
      "\"data_off\": " ++ toString inp.dataOff ++ ", " ++
      "\"data_size\": " ++ toString inp.dataSize ++ ", " ++
      "\"file_size\": " ++ toString inp.fileSize ++ ", " ++
      "\"tensor_off\": " ++ toString inp.tensorOff ++ ", " ++
      "\"tensor_bytes\": " ++ toString inp.tensorBytes ++ ", " ++
      "\"expected_off\": " ++ toString inp.expectedOff ++ ", " ++
      "\"alignment\": " ++ toString inp.alignment
    mkRow id "L08" "ByteSec" lbl exp params

private def l09Rows : List String :=
  let cases : List (String × String × RpcFrameRegionInput) := [
    ("L09-01", "accept_benign_set_tensor_1d", LlamaCppCodeCert.BugInjection.L09.benignWitness),
    ("L09-02", "accept_exact_end_1d", { inputSize := 4224, hdrSize := 128, maxFrame := 65536, offset := 0, size := 4096, nCopies := 1, stride := 0, tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-03", "accept_zero_len_hash_probe", { inputSize := 128, hdrSize := 128, maxFrame := 65536, offset := 4096, size := 0, nCopies := 1, stride := 0, tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-04", "accept_2d_disjoint_rows", { inputSize := 640, hdrSize := 128, maxFrame := 65536, offset := 0, size := 128, nCopies := 4, stride := 256, tensorNbytes := 1024, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-05", "accept_2d_packed_exact_fit", { inputSize := 640, hdrSize := 128, maxFrame := 65536, offset := 64, size := 128, nCopies := 4, stride := 128, tensorNbytes := 576, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-06", "accept_max_frame_boundary", { inputSize := 65536, hdrSize := 128, maxFrame := 65536, offset := 0, size := 1024, nCopies := 1, stride := 0, tensorNbytes := 1024, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-07", "reject_attack_oob_set_tensor", LlamaCppCodeCert.BugInjection.L09.attackWitness),
    ("L09-08", "reject_truncated_hdr_underflow", { inputSize := 64, hdrSize := 128, maxFrame := 65536, offset := 0, size := 64, nCopies := 1, stride := 0, tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-09", "reject_frame_exceeds_max", { inputSize := 65537, hdrSize := 128, maxFrame := 65536, offset := 0, size := 64, nCopies := 1, stride := 0, tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-10", "reject_null_unallocated_tensor", { inputSize := 512, hdrSize := 128, maxFrame := 65536, offset := 0, size := 64, nCopies := 1, stride := 0, tensorNbytes := 4096, tensorValid := false, sizeMax := rpcSizeMax }),
    ("L09-11", "reject_2d_overlapping_stride_lt_size", { inputSize := 640, hdrSize := 128, maxFrame := 65536, offset := 0, size := 256, nCopies := 4, stride := 128, tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax }),
    ("L09-12", "reject_zero_n_copies", { inputSize := 512, hdrSize := 128, maxFrame := 65536, offset := 0, size := 64, nCopies := 0, stride := 64, tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := rpcFrameRegionAccept inp
    let params :=
      "\"input_size\": " ++ toString inp.inputSize ++ ", " ++
      "\"hdr_size\": " ++ toString inp.hdrSize ++ ", " ++
      "\"max_frame\": " ++ toString inp.maxFrame ++ ", " ++
      "\"offset\": " ++ toString inp.offset ++ ", " ++
      "\"size\": " ++ toString inp.size ++ ", " ++
      "\"n_copies\": " ++ toString inp.nCopies ++ ", " ++
      "\"stride\": " ++ toString inp.stride ++ ", " ++
      "\"tensor_nbytes\": " ++ toString inp.tensorNbytes ++ ", " ++
      "\"tensor_valid\": " ++ bstr inp.tensorValid ++ ", " ++
      "\"size_max\": " ++ toString inp.sizeMax
    mkRow id "L09" "ByteSec" lbl exp params

private def l10Rows : List String :=
  let cases : List (String × String × RpcGraphNodeInput) := [
    ("L10-01", "accept_benign_dag_op", LlamaCppCodeCert.BugInjection.L10.benignWitness),
    ("L10-02", "accept_leaf_tensor_idx0", { id := 1, opId := 0, curIdx := 0, nTensors := 4, srcIdx := 0, hasBuf := true, hasData := true, hasSrc := false, isDuplicateId := false }),
    ("L10-03", "accept_unallocated_placeholder", { id := 7, opId := 0, curIdx := 1, nTensors := 4, srcIdx := 0, hasBuf := false, hasData := false, hasSrc := false, isDuplicateId := false }),
    ("L10-04", "accept_last_op_sigmoid_back_100", { id := 99, opId := 100, curIdx := 7, nTensors := 8, srcIdx := 6, hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := false }),
    ("L10-05", "accept_has_buf_null_data", { id := 12, opId := 10, curIdx := 2, nTensors := 5, srcIdx := 0, hasBuf := true, hasData := false, hasSrc := true, isDuplicateId := false }),
    ("L10-06", "accept_op89_before_custom_band", { id := 89, opId := 89, curIdx := 4, nTensors := 10, srcIdx := 3, hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := false }),
    ("L10-07", "reject_attack_ggml_op_custom_93", LlamaCppCodeCert.BugInjection.L10.attackWitness),
    ("L10-08", "reject_ggml_op_map_custom1_90", { id := 43, opId := ggmlOpMapCustom1, curIdx := 3, nTensors := 8, srcIdx := 1, hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := false }),
    ("L10-09", "reject_zero_tensor_id", { id := 0, opId := 2, curIdx := 1, nTensors := 4, srcIdx := 0, hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := false }),
    ("L10-10", "reject_duplicate_tensor_id", { id := 42, opId := 2, curIdx := 2, nTensors := 4, srcIdx := 1, hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := true }),
    ("L10-11", "reject_data_ptr_without_buffer", { id := 44, opId := 2, curIdx := 2, nTensors := 4, srcIdx := 1, hasBuf := false, hasData := true, hasSrc := true, isDuplicateId := false }),
    ("L10-12", "reject_forward_src_ref_cycle", { id := 45, opId := 2, curIdx := 2, nTensors := 4, srcIdx := 2, hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := false })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := rpcGraphDagAccept inp
    let params :=
      "\"id\": " ++ toString inp.id ++ ", " ++
      "\"op_id\": " ++ toString inp.opId ++ ", " ++
      "\"cur_idx\": " ++ toString inp.curIdx ++ ", " ++
      "\"n_tensors\": " ++ toString inp.nTensors ++ ", " ++
      "\"src_idx\": " ++ toString inp.srcIdx ++ ", " ++
      "\"has_buf\": " ++ bstr inp.hasBuf ++ ", " ++
      "\"has_data\": " ++ bstr inp.hasData ++ ", " ++
      "\"has_src\": " ++ bstr inp.hasSrc ++ ", " ++
      "\"is_duplicate_id\": " ++ bstr inp.isDuplicateId
    mkRow id "L10" "AbstractEqSat" lbl exp params

private def l11Rows : List String :=
  let cases : List (String × String × VocabBoundsInput) := [
    ("L11-01", "accept_benign_llama_32k_vocab", LlamaCppCodeCert.BugInjection.L11.benignWitness),
    ("L11-02", "accept_first_token_0_exact_buf", { nTokens := 128000, nScores := 128000, nToktypes := 128000, hasScores := true, hasToktypes := true, token := 0, pieceLen := 4, lstrip := 0, bufLen := 4 }),
    ("L11-03", "accept_last_token_with_lstrip", { nTokens := 32000, nScores := 32000, nToktypes := 32000, hasScores := true, hasToktypes := true, token := 31999, pieceLen := 10, lstrip := 4, bufLen := 6 }),
    ("L11-04", "accept_no_optional_scores_or_types", { nTokens := 1024, nScores := 0, nToktypes := 0, hasScores := false, hasToktypes := false, token := 512, pieceLen := 12, lstrip := 0, bufLen := 32 }),
    ("L11-05", "accept_lstrip_exceeds_piece_zero_buf", { nTokens := 1024, nScores := 1024, nToktypes := 1024, hasScores := true, hasToktypes := true, token := 1, pieceLen := 3, lstrip := 10, bufLen := 0 }),
    ("L11-06", "accept_oversized_scores_ok", { nTokens := 32000, nScores := 32768, nToktypes := 32768, hasScores := true, hasToktypes := true, token := 42, pieceLen := 16, lstrip := 2, bufLen := 14 }),
    ("L11-07", "reject_attack_truncated_scores", LlamaCppCodeCert.BugInjection.L11.attackWitness),
    ("L11-08", "reject_truncated_toktypes", { nTokens := 32000, nScores := 32000, nToktypes := 31999, hasScores := true, hasToktypes := true, token := 10, pieceLen := 8, lstrip := 0, bufLen := 64 }),
    ("L11-09", "reject_negative_token_id", { nTokens := 32000, nScores := 32000, nToktypes := 32000, hasScores := true, hasToktypes := true, token := -1, pieceLen := 8, lstrip := 0, bufLen := 64 }),
    ("L11-10", "reject_token_id_eq_n_tokens", { nTokens := 32000, nScores := 32000, nToktypes := 32000, hasScores := true, hasToktypes := true, token := 32000, pieceLen := 8, lstrip := 0, bufLen := 64 }),
    ("L11-11", "reject_piece_ge_int32_max", { nTokens := 32000, nScores := 32000, nToktypes := 32000, hasScores := true, hasToktypes := true, token := 1, pieceLen := int32MaxNat, lstrip := 0, bufLen := 2147483647 }),
    ("L11-12", "reject_output_buf_too_small", { nTokens := 32000, nScores := 32000, nToktypes := 32000, hasScores := true, hasToktypes := true, token := 1, pieceLen := 16, lstrip := 2, bufLen := 13 })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := vocabBoundsAccept inp
    let params :=
      "\"n_tokens\": " ++ toString inp.nTokens ++ ", " ++
      "\"n_scores\": " ++ toString inp.nScores ++ ", " ++
      "\"n_toktypes\": " ++ toString inp.nToktypes ++ ", " ++
      "\"has_scores\": " ++ bstr inp.hasScores ++ ", " ++
      "\"has_toktypes\": " ++ bstr inp.hasToktypes ++ ", " ++
      "\"token\": " ++ toString inp.token ++ ", " ++
      "\"piece_len\": " ++ toString inp.pieceLen ++ ", " ++
      "\"lstrip\": " ++ toString inp.lstrip ++ ", " ++
      "\"buf_len\": " ++ toString inp.bufLen
    mkRow id "L11" "ByteSec" lbl exp params

private def l12Rows : List String :=
  let cases : List (String × String × MmapSpanAlignInput) := [
    ("L12-01", "accept_benign_mmap_aligned32", LlamaCppCodeCert.BugInjection.L12.benignWitness),
    ("L12-02", "accept_mmap_exact_end_subrange", { dataOff := 4096, tensorOff := 1024, tensorBytes := 512, rangeOff := 256, rangeSize := 256, mmapSize := 5632, fileSize := 5632, tensorAlign := 64, useMmap := true }),
    ("L12-03", "accept_no_mmap_unaligned_data_ok", { dataOff := 520, tensorOff := 0, tensorBytes := 256, rangeOff := 0, rangeSize := 256, mmapSize := 4096, fileSize := 4096, tensorAlign := 32, useMmap := false }),
    ("L12-04", "accept_mmap_zero_range_probe", { dataOff := 128, tensorOff := 64, tensorBytes := 128, rangeOff := 128, rangeSize := 0, mmapSize := 320, fileSize := 1024, tensorAlign := 32, useMmap := true }),
    ("L12-05", "accept_mmap_align1_any_offset", { dataOff := 77, tensorOff := 0, tensorBytes := 100, rangeOff := 50, rangeSize := 50, mmapSize := 177, fileSize := 177, tensorAlign := 1, useMmap := true }),
    ("L12-06", "accept_mmap_smaller_than_file", { dataOff := 256, tensorOff := 512, tensorBytes := 256, rangeOff := 0, rangeSize := 64, mmapSize := 1024, fileSize := 8192, tensorAlign := 32, useMmap := true }),
    ("L12-07", "reject_attack_unaligned_mmap_520", LlamaCppCodeCert.BugInjection.L12.attackWitness),
    ("L12-08", "reject_mmap_zero_alignment", { dataOff := 512, tensorOff := 0, tensorBytes := 256, rangeOff := 0, rangeSize := 128, mmapSize := 4096, fileSize := 4096, tensorAlign := 0, useMmap := true }),
    ("L12-09", "reject_tensor_exceeds_mmap", { dataOff := 512, tensorOff := 3584, tensorBytes := 256, rangeOff := 0, rangeSize := 128, mmapSize := 4096, fileSize := 8192, tensorAlign := 32, useMmap := true }),
    ("L12-10", "reject_mmap_exceeds_file", { dataOff := 512, tensorOff := 0, tensorBytes := 256, rangeOff := 0, rangeSize := 128, mmapSize := 4097, fileSize := 4096, tensorAlign := 32, useMmap := true }),
    ("L12-11", "reject_lazy_subrange_oob_tensor", { dataOff := 512, tensorOff := 0, tensorBytes := 256, rangeOff := 200, rangeSize := 57, mmapSize := 4096, fileSize := 4096, tensorAlign := 32, useMmap := true }),
    ("L12-12", "reject_tensor_exceeds_file_no_mmap", { dataOff := 512, tensorOff := 3584, tensorBytes := 1, rangeOff := 0, rangeSize := 0, mmapSize := 4096, fileSize := 4096, tensorAlign := 32, useMmap := false })
  ]
  cases.map fun (id, lbl, inp) =>
    let exp := mmapSpanAlignAccept inp
    let params :=
      "\"data_off\": " ++ toString inp.dataOff ++ ", " ++
      "\"tensor_off\": " ++ toString inp.tensorOff ++ ", " ++
      "\"tensor_bytes\": " ++ toString inp.tensorBytes ++ ", " ++
      "\"range_off\": " ++ toString inp.rangeOff ++ ", " ++
      "\"range_size\": " ++ toString inp.rangeSize ++ ", " ++
      "\"mmap_size\": " ++ toString inp.mmapSize ++ ", " ++
      "\"file_size\": " ++ toString inp.fileSize ++ ", " ++
      "\"tensor_align\": " ++ toString inp.tensorAlign ++ ", " ++
      "\"use_mmap\": " ++ bstr inp.useMmap
    mkRow id "L12" "AbstractEqSat+ByteSec" lbl exp params

private def allRows : List String :=
  l01Rows ++ l02Rows ++ l03Rows ++ l04Rows ++ l05Rows ++ l06Rows ++
  l07Rows ++ l08Rows ++ l09Rows ++ l10Rows ++ l11Rows ++ l12Rows

def main : IO Unit := do
  let rows := allRows
  let total := rows.length
  let body :=
    "{\n" ++
    "  \"schema_version\": \"1.0.0\",\n" ++
    "  \"target\": \"ggml-org/llama.cpp\",\n" ++
    "  \"commit\": \"5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5\",\n" ++
    "  \"generator\": \"lean/EmitGoldenVectors.lean\",\n" ++
    "  \"total_vectors\": " ++ toString total ++ ",\n" ++
    "  \"vectors_per_invariant\": 12,\n" ++
    "  \"invariant_count\": 12,\n" ++
    "  \"vectors\": [\n" ++
    String.intercalate ",\n" rows ++ "\n" ++
    "  ]\n" ++
    "}\n"
  let jsonBytes := body.toUTF8
  let digest := sha256HexBytes jsonBytes
  IO.FS.writeBinFile "../artifacts/golden_vectors.json" jsonBytes
  IO.FS.writeBinFile "../artifacts/golden_vectors.json.sha256"
    (digest ++ "  golden_vectors.json\n").toUTF8
  IO.println s!"EMITTED_GOLDEN_VECTORS={total} SHA256={digest}"
