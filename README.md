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
  across group theory, ramsey theory, bilinear rank, quantum error correction, and discrete geometry
</p>

<p align="center">
  <a href="paper/softspace_math_preprint_v1.0.0.pdf">monograph pdf</a> ·
  <a href="docs/TOPICS_AND_THEOREMS.md">theorem index</a> ·
  <a href="docs/VERIFICATION_GUIDE.md">verification</a> ·
  <a href="docs/OPEN_FRONTIER_BOUNDARIES.md">open boundaries</a> ·
  <a href="LICENSE">apache-2.0</a>
</p>

---

**softspace-math** collects the verified mathematical results, constructive witnesses, and standalone **lean 4.37.1** formal proofs produced at [aquarius lab](https://aquariuslab.org/) by merlin numa and collaborators using reversible `softspace` memory and `hyperfactor-ipr` search.

Every module in `lean/` compiles under `lean -DwarningAsError=true` with **zero `mathlib` dependency, zero `sorry`, zero custom axioms, and zero `native_decide`** (`47` standalone modules, `1,548` theorems and lemmas). Every computational witness in `witnesses/` is replayed independently by `scripts/verify_all.py` with zero shared search code.

This repository completes the three-part release series alongside [hyperfactor-ipr](https://github.com/libdense/hyperfactored-ipr) (`v1.0.1`) and [softspace-local-ai](https://github.com/libdense/softspace-local-ai) (`v1.0.0`).

---

## headline results by topic

Sections and entries below are ordered from highest mathematical significance downward, with strict epistemic tags (**proved**, **certified**, **open frontier**).

| topic | headline verified results | status | formal spine & witnesses |
| :--- | :--- | :---: | :--- |
| **1. andrews-curtis conjecture** | all `28/28` infinite miller-schupp families (`52` universal all-parameter theorems, including `6` exponential-peak `O(2^n)` families); open questions `D(4) ~ <x, y>` (`838` moves) and `P_6(3) ~ P_6(3)^sigma` (`513` moves) solved and proved axiom-free; exhaustive rank-2 `AK(3)` trivialization peak `>= 25` (`1,596,072` classes through length `24`); `102/102` length `14..16` classification plus `44/60` length `17..18` witnesses | **proved** | `lean/andrews_curtis/` (`8` files, `349` decls), `witnesses/andrews_curtis/` |
| **2. kanamori-mcaloon & paris-harrington** | new certified lower bound `g(4, 5) >= 179` (`179 <= g(4, 5) <= 189`, `0` violations across `15,051` pairs and `37,518,451` 4-tuples) formally proved inside the `lean 4.37.1` kernel; formal proof of caicedo's upper bound `g(4, n) <= 2^(n-1)(n+7) - 3` (`n = 2..6`), exact `PH(1) = 7`, `PH(2) = 12`, `g(4, 2..4) = 15, 37, 85` | **proved** | `lean/ramsey/` (`3` files, `103` decls), `witnesses/ramsey/km_g45_N178_witness.txt` |
| **3. fast matrix multiplication** | zero-seed gpu flip-graph engine (`123.80b` flips, `0` residual) plus exact mod-4 hensel lifting to strictly ternary `{-1, 0, +1}` integer (`Z`) algorithms: `<3,4,5>_Z = 48` (`295` adds, `-20.0%` muls) and `<4,4,4>_Z = 49` (`315` adds, `-23.4%` muls) universally proved `forall A, B`; zero-seed `<4,4,5>_F2 = 63`; `<5,5,5>_Z` sparsity `1,187 -> 968`; `18`-tensor mod-4 lifting obstruction audit | **proved** | `lean/fmm/` (`2` files, `30` decls), `witnesses/fmm/` |
| **4. quantum error correction (`qldpc` & local)** | double-centralizer orbit-soundness theorem & exact multi-orbit `mitm` certifying `35` exact-distance codes including `Q_8 x C_8 [[128, 16, 12]]` (`kd^2/n = 18.00`), `Q_8 x C_9 [[144, 14, 12]]` (`14.00`), `BB_90_8_10` (`d = 10` in `0.489 s`), `BB_72_12_6` (`d = 6` in `0.0655 ms`); support-minimal non-css theorem certifying `[[60, 8, 10]]` (`13.33`) and `[[60, 6, 8]]` (`6.40`); local boundary-completion theorem (`[[613, 13, 16]]`, `[[800, 8, 21]]`); `[[1000, 110, 4]]` (`g_2d = 1.7600`); `21`-tensor `{5,4}` happy patch (`3,080/3,080` min-cuts) | **proved** | `lean/qec/` (`10` files, `104` decls), `witnesses/qec/` |
| **5. boolean functions, circuits & coding** | exact minimal ancilla-free toffoli counts for `17` `F_2^4` s-boxes, optimal `TC = 7` for 5-bit `keccak chi` & `ascon`, power-map sign theorem `sgn(x^d on F_32) = (d/31)`, `5/5` 5-qubit `clifford+t` unitaries; `34` strictly `EA`-inequivalent 8-variable bent functions (`31` proved `non-M#`, `9` self-dual) + `15`-member `non-M#` clique yielding `16` mubs in `C^256`; `u58` banded ribbon `1.04x` (`8.40 b/key`) & optimal `GF(256)` `[19, 12, 5]` lrc | **certified** | `witnesses/boolean_circuits/` |
| **6. conway 99-graph, gauge theory & formal atlas** | conway 99-graph order-3 `T = 27` elimination + `21` `lean 4.37.1` order-2 (`|Aut| = 2`) obstruction theorems (mod-7 law, `f = 1` rigidity, `Tr(Q^2) = 791`); finite-subgroup 4d lattice yang-mills mass-gap proofs (`SU(3)`, `2T(24)`, `2O(48)`, `2I(120)`); finite-cell 3d ising, amplituhedron bcfw, syk, and eft-hedron proofs; `h_3(O)`/`E_6`, fake monster, `2^12:M_24` leech, golay `759` octads, quintic calabi-yau `n_1..n_16`, rank-3 matroid hodge-riemann, druzkowski deg-9/27 inversions, and two formal counterexamples disproving naive sheaf belief-gluing and discrete ollivier-ricci monotonicity | **proved** | `lean/conway99/` (`2` files, `23` decls), `lean/physics_and_atlas/` (`21` files, `288` decls) |
| **7. search geometry, qmc & bijections** | lyapunov asymmetric bidirectional search lower bound (`3.87x` expansion cut); `O(log N)` anytime correlated multi-fidelity stopping law (`3.02x..25.64x`); register-only zero-lut tent-folded sobolev `H^2` lattice rules (`3.15x` tighter rmse, `alpha = 2.812`); zero-retry balanced factored feistel bijection (`907,410x` warp-aliasing cut) | **proved** | `lean/search_and_qmc/SoftMathProofs.lean` (`651` decls) |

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

# full clean-room verification including all 47 lean 4.37.1 proof modules (1,548 declarations)
python3 -B -O scripts/verify_all.py
```

---

## repository layout

```text
softspace-math/
├── lean/
│   ├── andrews_curtis/       # 8 modules, 349 decls (28/28 Table 1, D(4), P_6(3), AK(3))
│   ├── ramsey/               # 3 modules, 103 decls (g(4,5) >= 179, Caicedo bound, PH)
│   ├── fmm/                  # 2 modules, 30 decls (<3,4,5>_Z=48, <4,4,4>_Z=49, BB144 CSS)
│   ├── qec/                  # 10 modules, 104 decls (SoftQEC double-centralizer, non-CSS, HaPPY, QMesh)
│   ├── conway99/             # 2 modules, 23 decls (|Aut|=2 mod-7 law, f=1 rigidity, Tr(Q^2)=791)
│   ├── search_and_qmc/       # 1 module, 651 decls (Lyapunov IPR, anytime stopping, Feistel)
│   └── physics_and_atlas/    # 21 modules, 288 decls (YM mass gap, Ising/BCFW/SYK/EFT, E_6, Leech, CY, Matroid)
├── witnesses/                # 58 compact constructive certificates (AC, Ramsey, FMM, QEC, Bent-8, Clifford+T)
├── docs/                     # theorem index, verification guide, honest open boundaries
├── paper/                    # dense-plates research monograph pdf + reproducible builder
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
