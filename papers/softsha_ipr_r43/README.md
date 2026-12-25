# SoftSHA-IPR (R = 43): Coupled Zero-Word Deletion

**Author:** Merlin Numa (Aquarius Lab) · **Version:** `1.0.0` · **License:** `Apache-2.0` · **Date:** December 2026

## Contents

- [softsha_ipr_r43_coupled_zero_word_deletion_v1.0.0.pdf](softsha_ipr_r43_coupled_zero_word_deletion_v1.0.0.pdf) - Exact 2-page Zenodo technical note (Page 1: Aquarius Lab Dense-Plates front cover with original SHA-256 coupled tap-arch engraving; Page 2: minimal two-line algebraic proof, pure-kernel Lean 4.37.1 theorems, closed `glean 0.8.1` world, and concise HyperFactored-IPR Hybrid SwarmChamber provenance).
- [softsha_ipr_r43_coupled_zero_word_deletion_v1.0.0.html](softsha_ipr_r43_coupled_zero_word_deletion_v1.0.0.html) - Archival HTML source for deterministic Chromium PDF rendering.
- [plates/cover_centerpiece.svg](plates/cover_centerpiece.svg) - Original SHA-256 coupled tap-arch engraving (`W[10]..W[27]` and 32-bit GF(2) hull contraction bar).
- [plates/softsha_r43_proof_dense_plate.svg](plates/softsha_r43_proof_dense_plate.svg) and [plates/softsha_r43_proof_dense_plate.png](plates/softsha_r43_proof_dense_plate.png) - Companion 16:9 Dense-Plates summary graphic.
- [../../lean/cryptanalysis/SoftShaIprProofs.lean](../../lean/cryptanalysis/SoftShaIprProofs.lean) - Pure-kernel Lean 4.37.1 proof spine (`52/52` theorems passing under `lean -DwarningAsError=true`, `0 sorry`, `0` custom axioms, `0 Mathlib`, including Theorems 47-49).
- [glean/r43_deletion.lean](glean/r43_deletion.lean), [glean/r43_deletion.inc](glean/r43_deletion.inc), [glean/r43_deletion.seal.json](glean/r43_deletion.seal.json), [glean/r43_deletion_verify.c](glean/r43_deletion_verify.c) - Live-verified closed `glean 0.8.1` reversible world (`closed: true`, `foreign: []`, `68 B`, `1/1` `strung_nothing` Theorem R4, `0` wrong under `-DGLEAN_TRUE`, `4,096/4,096` exact auto-derived `r43_coupled_delete_back` rewinds with `memcmp == 0`, 4-way C11/ASan digest `698350edbb9ca638`, SoftspaceOracle v6 `10000 bp`).
- [track1_gpu_sfs256_receipt.json](track1_gpu_sfs256_receipt.json) - Bare-silicon RTX 3070 `sm_86` HyperFactored-IPR Hybrid SwarmChamber sweep receipt (`381.2M` raw candidates/s, `131,072x` lossless GF(2) hull pruning, `0 B` GPU stack/spills, `0` FMA, `0 B` hot disk).
- [zenodo.json](zenodo.json), [CITATION.cff](CITATION.cff), [CITATION.bib](CITATION.bib), [SHA256SUMS.txt](SHA256SUMS.txt) - Zenodo deposit metadata and SHA-256 integrity manifest.

## Discovery & Scope

Discovered, algebraically pruned, and certified inside the Aquarius Lab **HyperFactored-IPR Hybrid SwarmChamber** (v3.2 / Phase V, RTX 3070 `sm_86`). Offline FIPS-180-4 test vectors only. Full 64-round SHA-256 remains honestly unbroken (Obstruction Theorem 1: `eff_gain_bits = 0`).

## Reproducing the Closed `glean 0.8.1` World

```bash
glean --seal glean/r43_deletion.lean > glean/r43_deletion.seal.json
glean --law  glean/r43_deletion.lean > glean/r43_deletion.inc
gcc -O3 -std=c11 -Iglean glean/r43_deletion_verify.c -o /tmp/r43_verify && /tmp/r43_verify
gcc -O3 -std=c11 -DGLEAN_TRUE -Iglean glean/r43_deletion_verify.c -o /tmp/r43_verify_true && /tmp/r43_verify_true
```
