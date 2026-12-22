/- LlamaCppCodeCert.Spec.SecuritySpec — Tier-1 Human-Audited Security Spec (ggml-org/llama.cpp 5ceda6d) -/
namespace LlamaCppCodeCert.Spec
def ggufHeaderSafe (fileLen ver : Nat) (nTen nKv : Int) (tSz kvSz sMax : Nat) (ok : Bool) : Prop :=
  ok = true → 24 ≤ fileLen ∧ (ver = 2 ∨ ver = 3) ∧ 0 ≤ nTen ∧ nTen.toNat * tSz ≤ sMax ∧ 0 ≤ nKv ∧ nKv.toNat * kvSz ≤ sMax
def ggufStrSafe (off sLen fileLen : Nat) (isKey : Bool) (bs : List Nat) (ok : Bool) : Prop :=
  ok = true → off + 8 + sLen ≤ fileLen ∧ sLen ≤ 1073741824 ∧ (isKey = true → 0 < sLen ∧ ∀ b, b ∈ bs → b ≠ 0)
def ggufArraySafe (eType n eSz rem sMax : Nat) (ok : Bool) : Prop :=
  ok = true → eType < 13 ∧ eType ≠ 9 ∧ 0 < eSz ∧ n ≤ 1073741824 ∧ n * eSz ≤ sMax ∧ n * eSz ≤ rem
def ggufAlignPadSafe (nBytes acc align sMax : Nat) (ok : Bool) : Prop :=
  ok = true → 0 < align ∧ (∃ k, align = 2 ^ k) ∧ nBytes + (align - 1) ≤ sMax ∧ acc + ((nBytes + align - 1) / align) * align ≤ sMax
def tensorShapeSafe (nDims : Nat) (ne0 ne1 ne2 ne3 : Int) (ok : Bool) : Prop :=
  ok = true → 1 ≤ nDims ∧ nDims ≤ 4 ∧ 0 ≤ ne0 ∧ 0 ≤ ne1 ∧ 0 ≤ ne2 ∧ 0 ≤ ne3 ∧ ne0 * ne1 * ne2 * ne3 ≤ 9223372036854775807
def tensorStrideBytesSafe (ne0 ne1 ne2 ne3 qk tSz sMax : Nat) (ok : Bool) : Prop :=
  let nb1 := tSz * (ne0 / qk); let nb2 := nb1 * ne1; let nb3 := nb2 * ne2
  ok = true → 0 < qk ∧ 0 < tSz ∧ tSz ≤ nb1 ∧ nb1 ≤ nb2 ∧ nb2 ≤ nb3 ∧ nb3 * ne3 ≤ sMax
def quantBlockSafe (tId ne0 qk tSz maxRow : Nat) (ok : Bool) : Prop :=
  ok = true → tId < 144 ∧ 0 < qk ∧ 0 < tSz ∧ ne0 % qk = 0 ∧ (ne0 / qk) * tSz ≤ maxRow
def tensorSpanSafe (dOff dSz fSz tOff tBytes expOff : Nat) (ok : Bool) : Prop :=
  ok = true → tOff = expOff ∧ dOff + tOff + tBytes ≤ fSz ∧ tOff + tBytes ≤ dSz
def rpcFrameRegionSafe (inSz hSz maxF off sz nCop str tBytes : Nat) (tVal ok : Bool) : Prop :=
  ok = true → tVal = true ∧ hSz ≤ inSz ∧ inSz ≤ maxF ∧ 0 < nCop ∧ (1 < nCop → sz ≤ str) ∧ off + ((nCop - 1) * str + sz) ≤ tBytes
def rpcGraphDagSafe (id opId curIdx nTen srcIdx : Nat) (cliPtr hasBuf hasData hasSrc ok : Bool) : Prop :=
  ok = true → 0 < id ∧ opId < 101 ∧ cliPtr = false ∧ (hasData = true → hasBuf = true) ∧ curIdx < nTen ∧ (hasSrc = true → srcIdx < curIdx)
def vocabBoundsSafe (nTok nScr nTyp pLen lstrip : Nat) (tok bufLen : Int) (hasScr hasTyp ok : Bool) : Prop :=
  ok = true → (hasScr = true → nTok ≤ nScr) ∧ (hasTyp = true → nTok ≤ nTyp) ∧ 0 ≤ tok ∧ tok.toNat < nTok ∧ pLen < 2147483647 ∧ 0 ≤ bufLen ∧ pLen - Nat.min lstrip pLen ≤ bufLen.toNat
def mmapSpanAlignSafe (dOff tOff tBytes rOff rSz mSz fSz align : Nat) (useMmap ok : Bool) : Prop :=
  ok = true → (useMmap = true → 0 < align ∧ dOff % align = 0) ∧ dOff + tOff + tBytes ≤ mSz ∧ mSz ≤ fSz ∧ rOff + rSz ≤ tBytes
end LlamaCppCodeCert.Spec
