# Human-Audit Dual-TCB Review Packet (`llama-cpp-codecert`)

- **Verdict:** `PASS_TRUST_BOUNDARY`
- **Anti-Goodhart Enforcement:** `anti_goodhart_vendor_excluded = true` (vendored canon excluded from Tier-1 denominator)
- **Tier-1 Project-Owned Fraction (`beta_audit`):** `0.4343%` (`27` / `6217` LOC; threshold `<= 2.00%`)
- **Tier-2 Executable Models:** `357` LOC (Combined Tier-1+Tier-2: `384` / `6217` = `6.18%`)
- **Stratum 3 Disjoint Lean Proofs:** `2340` LOC (`0 sorry`, `0 axiom`, `0 native_decide`)
- **Stratum 4 Safe Host Surface:** `3493` LOC (C/C++ `1916` + Python `1577`)
- **4-Strata Project-Owned Sum:** `27 + 357 + 2340 + 3493 = 6217` (`100.00%`)
- **5-Strata Full-Repo Sum (+ Stratum 5 Vendored Canon `2625` LOC):** `8842` LOC (full-repo ratio `0.3054%`)

## Prioritized Human Review Checklist

| Priority | Location | Category | Declaration / Code |
|---|---|---|---|
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:3` | `tier1_security_spec` | `def ggufHeaderSafe (fileLen ver : Nat) (nTen nKv : Int) (tSz kvSz sMax : Nat) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:5` | `tier1_security_spec` | `def ggufStrSafe (off sLen fileLen : Nat) (isKey : Bool) (bs : List Nat) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:7` | `tier1_security_spec` | `def ggufArraySafe (eType n eSz rem sMax : Nat) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:9` | `tier1_security_spec` | `def ggufAlignPadSafe (nBytes acc align sMax : Nat) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:11` | `tier1_security_spec` | `def tensorShapeSafe (nDims : Nat) (ne0 ne1 ne2 ne3 : Int) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:13` | `tier1_security_spec` | `def tensorStrideBytesSafe (ne0 ne1 ne2 ne3 qk tSz sMax : Nat) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:16` | `tier1_security_spec` | `def quantBlockSafe (tId ne0 qk tSz maxRow : Nat) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:18` | `tier1_security_spec` | `def tensorSpanSafe (dOff dSz fSz tOff tBytes expOff : Nat) (ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:20` | `tier1_security_spec` | `def rpcFrameRegionSafe (inSz hSz maxF off sz nCop str tBytes : Nat) (tVal ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:22` | `tier1_security_spec` | `def rpcGraphDagSafe (id opId curIdx nTen srcIdx : Nat) (cliPtr hasBuf hasData hasSrc ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:24` | `tier1_security_spec` | `def vocabBoundsSafe (nTok nScr nTyp pLen lstrip : Nat) (tok bufLen : Int) (hasScr hasTyp ok : Bool) : Prop :=` |
| `AUDIT_TIER1` | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean:26` | `tier1_security_spec` | `def mmapSpanAlignSafe (dOff tOff tBytes rOff rSz mSz fSz align : Nat) (useMmap ok : Bool) : Prop :=` |
