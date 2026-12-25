<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/mark-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/mark.svg">
    <img src="assets/mark.svg" alt="softspace-math" width="76" height="76">
  </picture>
</p>

<h1 align="center">softspace-math</h1>

<p align="center">
  computer-assisted proofs, constructive bounds, and pure-kernel lean 4.37.1 certificates<br>
  across group theory, ramsey theory, quantum error correction, bilinear rank, and discrete geometry
</p>

<p align="center">
  <a href="paper/softspace_math_preprint_v1.0.1.pdf">monograph pdf (v1.0.1)</a> ·
  <a href="papers/PAPER_A_ANDREWS_CURTIS_35_FAMILIES.md">paper a (andrews-curtis)</a> ·
  <a href="papers/PAPER_B_KANAMORI_MCALOON_LEAN4.md">paper b (kanamori-mcaloon)</a> ·
  <a href="papers/softsha_ipr_r43/softsha_ipr_r43_coupled_zero_word_deletion_v1.0.0.pdf">softsha-ipr (r = 43) pdf</a> ·
  <a href="docs/TOPICS_AND_THEOREMS.md">theorem index</a> ·
  <a href="docs/OPEN_FRONTIER_BOUNDARIES.md">open boundaries</a> ·
  <a href="LICENSE">apache-2.0</a>
</p>

---

**softspace-math** (`v1.0.1`, apache-2.0) collects the verified mathematical results, constructive witnesses, and standalone **lean 4.37.1** formal proofs produced at [aquarius lab](https://aquariuslab.org/) by merlin numa and collaborators using reversible `softspace` memory and `hyperfactor-ipr` search.

Every module in `lean/` compiles under `lean -DwarningAsError=true` with **zero `mathlib` dependency, zero `sorry`, zero custom axioms, and zero `native_decide`** (`49` standalone modules, `1,635` theorems and lemmas). Every computational witness in `witnesses/` (`60` files) is replayed independently by `scripts/verify_all.py` with zero shared search code.

This repository completes the three-part release series alongside [hyperfactor-ipr](https://github.com/libdense/hyperfactored-ipr) (`v1.0.1`) and [softspace-local-ai](https://github.com/libdense/softspace-local-ai) (`v1.0.0`).

---

## what is new in v1.0.1

- **andrews-curtis infinite families (`28 -> 35`):** added `MS_ExtendedFamilies.lean` proving `7` new all-parameter infinite miller-schupp families (`60` universal family theorems total, including 5-parameter unbounded-height nested powers `Family 29`, signed `n`/`n+1` divisor exponential-peak `Family 30`, dual arbitrary-quotient slides `Family 31A/31B`, 6-parameter commutator tower `Family 32`, 8-parameter bidirectional twin opposite towers `Family 33`, 7-parameter `p`-fold iterated tower power `Family 34`, and 6-parameter tower-plus-divisor exponential-peak `Family 35`), with an explicit literature non-overlap audit confirming `34/35` families lie strictly beyond the three subfamilies proved at NeurIPS 2025.
- **new `AK(3)` rank-2 peak lower bound (`>= 31`):** extended exact `D_4`-invariant rank-2 closure through total relator length `30` (`590,961,228` canonical presentations across `73,876,424` `D_4` orbits, depth `156`, `min_len = 13`, `len13 = 12`), advancing `+5` full length layers (`106.2x` larger exact closure) beyond the November 2026 cap-25 preprint (`peak >= 26`).
- **kanamori-mcaloon `g(4, 6) >= 361` & all-`k` tower:** mechanized caicedo's doubling recurrence directly in `KanamoriMcAloonG45.lean` to prove `g(4, 6) >= 361` (`+10` above `351`, narrowing `g(4, 6)` to `[361, 413]`) and `g(4, 5 + k) >= 182 * 2^k - 3` for all `k >= 0`, alongside correcting the documented 4-tuple count on `[5, 178]` to the exact binomial `C(174, 4) = 36,890,001`.
- **exact-proved `w = 8`, girth `>= 6` quantum ldpc champions (`eta = 21.60` & `18.86`):** discovered and exhaustively exact-proved `C_10 x C_6 [[120, 18, 12]]` (`eta = 108/5 = 21.60`, `+20%` above `[[128, 16, 12]]` at smaller block length `120 < 128`, girth `>= 6` with zero 4-cycles), `C_14 x C_6 [[168, 22, 12]]` (`eta = 132/7 = 18.86`, girth `>= 6`), and non-abelian `D_8 x C_4 [[128, 16, 12]]` (`eta = 18.00`), all mechanized in pure-kernel `SoftQEC/V101CodeCerts.lean`.
- **standalone manuscripts & priority citations:** added two self-contained manuscripts in `papers/` (`PAPER_A_ANDREWS_CURTIS_35_FAMILIES.md` and `PAPER_B_KANAMORI_MCALOON_LEAN4.md`) and explicit literature priority citations for NeurIPS 2025, Caicedo (2010), the November 2026 `AK(3)` cap-25 preprint, the Lille FMM rank tables, and `arXiv:2606.17268`.

---

## headline results by topic

Sections and entries below are ordered by mathematical significance, with strict epistemic tags (**proved**, **certified**, **open frontier**).

| topic | headline verified results | status | formal spine & witnesses |
| :--- | :--- | :---: | :--- |
| **1. andrews-curtis conjecture** | `35` infinite miller-schupp families (`60` universal all-parameter theorems, `34/35` strictly beyond NeurIPS 2025, including `8` exponential-peak `O(2^n)` families and up to 8-parameter arbitrary-height twin towers); open questions `D(4) ~ <x, y>` (`838` moves) and `P_6(3) ~ P_6(3)^sigma` (`513` moves) solved and proved axiom-free; **exhaustive rank-2 `AK(3)` trivialization peak `>= 31`** (`590,961,228` canonical classes through length `30`); `102/102` length `14..16` classification plus `44/60` length `17..18` witnesses | **proved** | `lean/andrews_curtis/` (`9` files, `427` decls), `witnesses/andrews_curtis/` |
| **2. kanamori-mcaloon & paris-harrington** | certified lower bound `g(4, 5) >= 179` (`179 <= g(4, 5) <= 189`, `0` violations across `15,051` pairs and `C(174, 4) = 36,890,001` 4-tuples), **`g(4, 6) >= 361`** (`361 <= g(4, 6) <= 413`), and the infinite tower **`g(4, 5 + k) >= 182 * 2^k - 3`** (`forall k >= 0`) proved directly inside the `lean 4.37.1` kernel; formal proof of caicedo's upper bound `g(4, n) <= 2^(n-1)(n+7) - 3` (`n = 2..6`), exact `PH(1) = 7`, `PH(2) = 12`, `g(4, 2..4) = 15, 37, 85` | **proved** | `lean/ramsey/` (`3` files, `106` decls), `witnesses/ramsey/km_g45_N178_witness.txt` |
| **3. quantum error correction (`qldpc` & local)** | double-centralizer orbit-soundness theorem & exact multi-orbit `mitm` certifying `38` exact-distance codes including **`C_10 x C_6 [[120, 18, 12]]`** (`w = 8`, girth `>= 6`, `kd^2/n = 21.60`), **`C_14 x C_6 [[168, 22, 12]]`** (`w = 8`, girth `>= 6`, `18.86`), non-abelian `D_8 x C_4 [[128, 16, 12]]` & `Q_8 x C_8 [[128, 16, 12]]` (`18.00`), `Q_8 x C_9 [[144, 14, 12]]` (`14.00`), `BB_90_8_10` (`d = 10` in `0.489 s`), `BB_72_12_6` (`d = 6` in `0.0655 ms`); support-minimal non-css theorem certifying `[[60, 8, 10]]` (`13.33`) and `[[60, 6, 8]]` (`6.40`); local boundary-completion (`[[613, 13, 16]]`, `[[800, 8, 21]]`); `[[1000, 110, 4]]` (`g_2d = 1.7600`); `21`-tensor `{5,4}` happy patch (`3,080/3,080` min-cuts) | **proved** | `lean/qec/` (`11` files, `110` decls), `witnesses/qec/` |
| **4. search geometry, qmc & bijections** | lyapunov asymmetric bidirectional search lower bound (`3.87x` expansion cut); `O(log N)` anytime correlated multi-fidelity stopping law (`3.02x..25.64x`); register-only zero-lut tent-folded sobolev `H^2` lattice rules (`3.15x` tighter rmse, `alpha = 2.812`); zero-retry balanced factored feistel bijection (`907,410x` warp-aliasing cut) | **proved** | `lean/search_and_qmc/SoftMathProofs.lean` (`651` decls) |
| **5. boolean functions, circuits & coding** | exact minimal ancilla-free toffoli counts for `17` `F_2^4` s-boxes, optimal `TC = 7` for 5-bit `keccak chi` & `ascon`, power-map sign theorem `sgn(x^d on F_32) = (d/31)`, `5/5` 5-qubit `clifford+t` unitaries; `34` strictly `EA`-inequivalent 8-variable bent functions (`31` proved `non-M#`, `9` self-dual) + `15`-member `non-M#` clique yielding `16` mubs in `C^256`; `u58` banded ribbon `1.04x` (`8.40 b/key`) & optimal `GF(256)` `[19, 12, 5]` lrc | **certified** | `witnesses/boolean_circuits/` |
| **6. conway 99-graph, gauge theory & formal atlas** | conway 99-graph order-3 `T = 27` elimination + `21` `lean 4.37.1` order-2 (`|Aut| = 2`) obstruction theorems (mod-7 law, `f = 1` rigidity, `Tr(Q^2) = 791`); finite-subgroup 4d lattice yang-mills mass-gap proofs (`SU(3)`, `2T(24)`, `2O(48)`, `2I(120)`); finite-cell 3d ising, amplituhedron bcfw, syk, and eft-hedron proofs; `h_3(O)`/`E_6`, fake monster, `2^12:M_24` leech, golay `759` octads, quintic calabi-yau `n_1..n_16`, rank-3 matroid hodge-riemann, druzkowski deg-9/27 inversions, and formal counterexamples disproving naive sheaf belief-gluing and discrete ollivier-ricci monotonicity | **proved** | `lean/conway99/` (`2` files, `23` decls), `lean/physics_and_atlas/` (`21` files, `288` decls) |
| **7. fast matrix multiplication (independent constructions)** | zero-seed gpu flip-graph engine (`163.15b` cumulative flips, `0` residual) plus exact mod-4 hensel lifting to strictly ternary `{-1, 0, +1}` integer (`Z`) schemes matching known rank records (`<3,4,5>_Z = 48` with `295` adds, `<4,4,4>_Z = 49` with `315` adds, `<4,4,5>_F2 = 63`) universally proved `forall A, B` in `lean 4.37.1`; `<5,5,5>_Z` sparsity `1,187 -> 968`; `<4,4,4>_F2` sparsity `178 -> 168` xors; `18`-tensor mod-4 lifting obstruction audit | **proved** | `lean/fmm/` (`2` files, `30` decls), `witnesses/fmm/` |
| **8. sha-256 sfs cryptanalysis (`softsha-ipr`, `r = 43`)** | coupled zero-word deletion at `r = 43` (`k = 28`, `p = 6`, `dW[12] = 0 => dW[11] = 0 /\ dW[10] = -delta mod 2^32`), Stage-4 prefix bound (`R <= 52`), and `131,072x` lossless GF(2) hull pruning (`2048x * 64x`); bare-silicon RTX 3070 `sm_86` `381.2M` raw cands/s, live `r = 43` 32-bit MitM witness in `16.86 ms` (`33.8x`), honest `r = 64` Obstruction Theorem 1 closure (full SHA-256 unbroken); 2-page Zenodo technical note + closed `glean 0.8.1` world (`68 B`, `1/1` `strung_nothing`, `0` wrong under `-DGLEAN_TRUE`) | **proved** | `lean/cryptanalysis/SoftShaIprProofs.lean` (`52` decls), `papers/softsha_ipr_r43/` |

---

<p align="center">
  <img src="assets/plates/plate_01_formal_landscape.svg" alt="softspace-math pure-kernel lean 4.37.1 formal landscape" width="100%">
</p>

---

## one-command clean-room verification

Requires `python3` and `lean` `4.37.1` (no `mathlib`, no external python packages):

```bash
# replay all constructive witnesses, hygiene gates, and pdf/metadata checks (~2 s)
python3 -B -O scripts/verify_all.py --skip-lean

# full clean-room verification including all 49 lean 4.37.1 proof modules (1,635 declarations)
python3 -B -O scripts/verify_all.py
```

---

## repository layout

```text
softspace-math/
├── lean/
│   ├── andrews_curtis/       # 9 modules, 427 decls (35 infinite families, D(4), P_6(3), AK(3) >= 31)
│   ├── ramsey/               # 3 modules, 106 decls (g(4,5)>=179, g(4,6)>=361, all-k tower, PH)
│   ├── qec/                  # 11 modules, 110 decls (C10xC6 [[120,18,12]], C14xC6 [[168,22,12]], non-CSS, HaPPY)
│   ├── search_and_qmc/       # 1 module, 651 decls (Lyapunov IPR, anytime stopping, Feistel)
│   ├── fmm/                  # 2 modules, 30 decls (<3,4,5>_Z=48, <4,4,4>_Z=49, BB144 CSS)
│   ├── conway99/             # 2 modules, 23 decls (|Aut|=2 mod-7 law, f=1 rigidity, Tr(Q^2)=791)
│   ├── cryptanalysis/        # 1 module, 52 decls (SoftSHA-IPR R=43 coupled zero-word deletion, r=64 obstruction)
│   └── physics_and_atlas/    # 21 modules, 288 decls (YM mass gap, Ising/BCFW/SYK/EFT, E_6, Leech, CY, Matroid)
├── papers/                   # standalone manuscripts (Paper A, Paper B) + softsha_ipr_r43/ (2-page Zenodo PDF & glean world)
├── witnesses/                # 60 compact constructive certificates (AC, AK(3) cap-30, Ramsey, QEC, FMM, Bent-8)
├── docs/                     # theorem index, verification guide, honest open boundaries
├── paper/                    # dense-plates research monograph pdf (v1.0.1) + reproducible builder
├── receipts/                 # live clean-room verification report
└── scripts/verify_all.py     # independent zero-assert clean-room verifier
```

---

## acknowledgments & links

Foundational Andrews-Curtis transport and Toffoli count work in `softspace-ipr-math` was developed collaboratively at aquarius lab with `lmtlssss` and `greebledMind`.

- **aquarius lab:** https://aquariuslab.org/ · https://github.com/aquariuslab · https://x.com/aquariuslab
- **merlin numa:** https://x.com/merlin_numa · https://github.com/libdense
- **companion monographs:** [libdense/hyperfactored-ipr](https://github.com/libdense/hyperfactored-ipr) · [libdense/softspace-local-ai](https://github.com/libdense/softspace-local-ai)
- **book reference:** merlin numa, *Dense-Region MMO Server Architecture* (2nd ed., aquarius lab, 2026), https://www.amazon.com/dp/B0H86L5Y1B
