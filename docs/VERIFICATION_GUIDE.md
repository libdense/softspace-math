# independent verification guide

Every mathematical claim in `softspace-math` is designed to be verified without trusting the search engines that discovered it.

## 1. prerequisites

- **python 3.10+** (standard library only; zero external dependencies).
- **lean `4.37.1`** (`elan` toolchain; zero `mathlib` dependency).

## 2. one-command clean-room verification

Run all gates (public hygiene, independent witness replay with adversarial negative controls, all `47` `lean 4.37.1` proof modules in 6-way parallel, and monograph pdf / metadata integrity):

```bash
python3 -B -O scripts/verify_all.py
```

To run only the fast witness replay, hygiene, and metadata gates (~2 seconds):

```bash
python3 -B -O scripts/verify_all.py --skip-lean
```

To compile a single `lean 4.37.1` module directly:

```bash
lean -DwarningAsError=true lean/andrews_curtis/D4_Trivialization.lean
lean -DwarningAsError=true lean/ramsey/KanamoriMcAloonG45.lean
lean -DwarningAsError=true lean/fmm/FmmZLiftProofs.lean
lean -DwarningAsError=true lean/conway99/Conway99Order2.lean
```

## 3. what `scripts/verify_all.py` checks independently

1. **gate 01 (public hygiene):** scans all source, documentation, lean, and json files for hardcoded paths, internal hostnames, em-dashes, and unresolved placeholder markers.
2. **gate 02 (ramsey `g(4, 5) >= 179` witness replay):** parses `witnesses/ramsey/km_g45_N178_witness.txt`, verifies regressive bounds `f(i, j) < i` on all `15,051` pairs on `[5, 178]`, verifies `0` min-homogeneous 4-tuples, and verifies an adversarial 1-entry corruption triggers immediate rejection.
3. **gate 03 (exact `Z` & `F_2` fast matrix multiplication replay):** independently contracts `U, V, W` factor tensors in `witnesses/fmm/` (`<3,4,5>_Z = 48`, `<4,4,4>_Z = 49`, `<4,4,5>_F2 = 63`, and all `5` exact `Z` ternary lifts) against the exact matrix-multiplication tensor with `0` residual, checks `{-1, 0, +1}` integrality, and confirms a 1-entry flip is rejected.
4. **gate 04 (quantum error correction & local code replay):** verifies `H_X H_Z^T = 0 (mod 2)` orthogonality across `bb_qldpc_r7_sm86.json` (`[[144, 12, <=12]]`, `[[108, 8, <=10]]`, `[[90, 8, <=8]]`, `[[72, 8, <=6]]`), all `11` codes in `discovered_qldpc_codes.json`, and all `19` local layout JSON candidates in `witnesses/qec/inv019_local_codes/`.
5. **gate 05 (boolean bent-8, s-boxes & 5-bit circuits):** independently computes `FWHT_256` (`|W_f(a)| == 16`, `NL = 120`) on all `34` `EA`-inequivalent bent-8 truth tables in `discovered_bent8_non_mm.json` (`31` `non-M#`, `9` self-dual), checks `4/4` cryptographic s-boxes, and verifies `Keccak_chi5` `TC = 7` on all `32` 5-bit inputs.
6. **gate 06 (all `47` pure-kernel `lean 4.37.1` proof modules):** strips comments to verify zero `sorry`, zero `axiom`, and zero `native_decide`, compiles the chained `SoftQEC` package plus all `39` standalone modules under `lean -DwarningAsError=true`, and logs exact theorem/lemma declaration counts (`1,548` total).
7. **gate 07 (monograph pdf, zenodo & citation metadata):** validates `.zenodo.json`, `CITATION.cff`, and `paper/softspace_math_preprint_v1.0.0.pdf`.
