# topic index and formal theorem catalog

All `49` modules under `lean/` compile independently with **lean `4.37.1`** (`-DwarningAsError=true`), zero `mathlib` dependency, zero `sorry`, zero custom axioms, and zero `native_decide`, totaling **`1,635` machine-checked theorems and lemmas**.

---

## 1. combinatorial group theory: andrews-curtis conjecture (`lean/andrews_curtis/`, `427` decls)

| module | decls | key verified theorems |
| :--- | ---: | :--- |
| `HyperFactoredACProofs.lean` | `78` | `tau_k` transport lemma (`lemma 3.1`), 3-parameter `theorem 5.3`, and all-parameter proofs for families `2`, `4A/4B`, `18A/18B`, `19A/19B`, `22A/22B`, `23A/23B`, `26A/26B` |
| `Conjecture4_3_AllN.lean` | `38` | universal all-`n` proofs of conjecture `4.3` parts `(a)`, `(c)`, `(d)`, `(f)` plus families `5`, `8A/8B`, `9A/9B`, `13A/13B` |
| `Conjecture4_3_Complete.lean` | `46` | 2-parameter collapse of family `24A/24B` and 4-parameter infinite trivializations `27A/27B`, `28A/28B` |
| `Conjecture4_3_PartB.lean` | `49` | universal all-`n >= 2` proof of `P_2(n) ~ M_x(n) ~ P_5(n)` via the artin `I_2(5)` catalyst |
| `Conjecture5_2_Complete.lean` | `107` | inductive proofs for remaining `8` table 1 families including `6` exponential-peak `O(2^n)` infinite families |
| `MS_ExtendedFamilies.lean` | `78` | seven new all-parameter infinite miller-schupp families (`29..35`): 5-parameter unbounded-height nested powers (`29`), signed `n`/`n+1` divisor exponential-peak (`30`), dual arbitrary-quotient slides (`31A/31B`), 6-parameter commutator tower (`32`), 8-parameter bidirectional twin opposite towers (`33`), 7-parameter `p`-fold iterated tower power (`34`), and 6-parameter tower-plus-divisor exponential-peak (`35`) (`35` infinite families total, `34/35` strictly beyond NeurIPS 2025) |
| `D4_Trivialization.lean` | `11` | zero-axiom proof of `D(4) ~ <x, y>` (`838` moves, peak `31`) and `MS(8, X^2 Y^4 x y) ~ <x, y>` |
| `P6_3_Equivalence.lean` | `4` | zero-axiom proof of `P_6(3) ~ P_6(3)^sigma` (`513` moves, peak `41`) |
| `Alpha.lean` | `16` | rank-2 `AK(3)` move soundness, canonicalization, and reversible circuit invariants (paired with `witnesses/andrews_curtis/ak3_cap30_exhaustive.json` proving rank-2 peak `>= 31` across `590,961,228` canonical classes) |

## 2. ramsey theory: kanamori-mcaloon & paris-harrington (`lean/ramsey/`, `106` decls)

| module | decls | key verified theorems |
| :--- | ---: | :--- |
| `KanamoriMcAloonG45.lean` | `16` | `km_g45_lower_bound_179 : Bad 5 178 f178` certifying `g(4, 5) >= 179` (`0` violations across `15,051` pairs and `C(174, 4) = 36,890,001` 4-tuples); caicedo doubling lemma `doubling`; **`km_g46_lower_bound_361`** proving `g(4, 6) >= 361`; and **`km_g4_all_n_tower`** proving `g(4, 5 + k) >= 182 * 2^k - 3` for all `k : Nat` |
| `Item485.lean` | `82` | caicedo upper bound `g(4, n) <= 2^(n-1)(n+7) - 3` (`n = 2..6`) and exact values `g(4, 2..4) = 15, 37, 85` |
| `Item485PH.lean` | `8` | exact paris-harrington thresholds `PH(1) = 7` and `PH(2) = 12` |

## 3. quantum error correction & holography (`lean/qec/`, `110` decls)

| module | decls | key verified theorems |
| :--- | ---: | :--- |
| `SoftQEC/EvenWeight.lean` | `9` | `even_weight_of_allOnes_in_rowspan` exact parity theorem |
| `SoftQEC/Groups.lean` | `24` | double-centralizer automorphism theorem `double_centralizer_aut`, `orbit_decomposition_mitm_sound`, exact 1-orbit transitivity of `Q_8 x C_9 [[144, 14, 12]]` and `S_3 x C_11 [[132, 12, 10]]`, and formal proof of the multi-orbit soundness requirement |
| `SoftQEC/NonCSS2599.lean` | `15` | refutation of naive raw odd-cycle tests via steane `[[7, 1, 3]]`, general `support_minimal_odd_cycle_implies_non_css` theorem, and exhaustive `243`-frame non-css proof for `laflamme [[5, 1, 3]]` |
| `SoftQEC/LocalityAndBounds.lean` | `6` | `Z^2` distinct lattice spacing, locality radius bounds, and exact rational frontier comparisons |
| `SoftQEC/CodeCerts.lean` | `12` | kernel certificates for `[[144, 14, 12]]`, `[[128, 16, 12]]`, `[[112, 6, 12]]`, `[[132, 12, 10]]`, `[[126, 10, 10]]`, and non-css `[[60, 8, 10]]`, `[[60, 6, 8]]` |
| `SoftQEC/V101CodeCerts.lean` | `6` | kernel certificates for the `v1.0.1` exact-proved `w = 8` 2BGA champions: `C_10 x C_6 [[120, 18, 12]]` (`eta = 108/5 = 21.60`, girth `>= 6`), `C_14 x C_6 [[168, 22, 12]]` (`eta = 132/7 = 18.86`, girth `>= 6`), and non-abelian `D_8 x C_4 [[128, 16, 12]]` (`eta = 18.00`), including exact CSS commutation, `1^n` rowspan parity, `allOverlapLe1` zero 4-cycle proofs, and rational efficiency inequalities |
| `SoftQEC/FederationAndIPR10.lean` | `11` | `SL(2, Z/65521Z)` shear bijectivity, `probe10` dual-channel ecc bounds, montgomery prime `65521` vs power-of-2 ring obstruction |
| `SoftQEC/Phase5CavityMitm.lean` | `6` | phase-5 cavity `mitm` conservation and involution bounds |
| `SoftQECQMeshProofs.lean` | `8` | `qmesh_css_orthogonality_exact`, `qmesh_involution_recovery_memcmp0`, `tgate_stabilizer_rank_l2_bound`, `zkqx_receipt_96_bounds` |
| `Happy.lean` | `13` | exact `21`-tensor `{5,4}` happy holographic patch (`3,080/3,080` choi-state min-cuts + `890` fixed-zero counterexamples) |

## 4. search geometry, multi-fidelity stopping & bijections (`lean/search_and_qmc/`, `651` decls)

| module | decls | key verified theorems |
| :--- | ---: | :--- |
| `SoftMathProofs.lean` | `651` | `lyapunov_overlap_lower_bound` for asymmetric bidirectional search, zero-axiom `anytime_stopping_budget_conserved` (`O(log N)` correlated stopping), `factoredFeistel_exact_bijection` for arbitrary `M = A x B`, and higher-order lattice/bijection conservation lemmas |

## 5. conway's 99-graph (`lean/conway99/`, `23` decls)

| module | decls | key verified theorems |
| :--- | ---: | :--- |
| `Conway99Order2.lean` | `13` | universal mod-7 involution law `(eF + 2f) mod 7 = 2`, `f = 1` unique rigidity (`eF = 7`, `21` disjoint `K_{2,2}` pairs), order-3 `T = 6` uniqueness |
| `Conway99Order2_PartB.lean` | `10` | exact `50x50` quotient energy conservation `Tr(Q^2) = 791`, complete `f = 3`, `f = 5`, `f = 7` profile classifications |

## 6. fast matrix multiplication (`lean/fmm/`, `30` decls)

| module | decls | key verified theorems |
| :--- | ---: | :--- |
| `FmmRankProofs.lean` | `27` | universal `forall A, B` `F_2` bilinear identities for `<3,4,5>_F2 = 48`, `<4,4,4>_F2 = 49`, `<4,4,5>_F2 = 63` |
| `FmmZLiftProofs.lean` | `3` | exact zero-residual ternary `{-1, 0, +1}` integer (`Z`) proofs for `<3,4,5>_Z = 48` (`295` adds) and `<4,4,4>_Z = 49` (`315` adds), plus `bb144_css_commutes_exact` (`5,184` pairs) |

## 7. lattice gauge theory, physics & formal algebra atlas (`lean/physics_and_atlas/`, `288` decls)

- **lattice gauge theory & quantum physics (`6` files):** `MoonshotWave12Proofs.lean` & `MoonshotReattackBig4Proofs.lean` (4d lattice yang-mills strong-coupling mass gap `Delta(beta) > 0` on `SU(3)`, `2T(24)`, `2O(48)`, `2I(120)`, single-shot 4d homological `d_2 d_3 = 0`, exact `BB_90_8_10` distance closure); `Ising.lean` (`5` decls, 3d ising scalar gap `< 1.61`), `Amplitudes.lean` (`15` decls, nmhv tree & 1-loop mhv bcfw cancellation), `Syk.lean` (`10` decls, sparse syk spectral chaos), `Eft.lean` (`5` decls, eft-hedron single-null positivity).
- **exceptional algebra, lattices & algebraic geometry (`8` files):** `Slate453.lean` (`h_3(O)` cubic norm, triality, `E_6`), `Slate454.lean` (fake monster leech denominator), `Slate455.lean` (`2^12:M_24` leech automorphisms), `Slate460.lean` (polignac/dickson admissible tuples), `Quintic471.lean` (quintic calabi-yau instantons `n_1..n_16`), `Matroid474.lean` (rank-3 matroid hodge-riemann signature `(1, h_1 - 1)`), `AtlasClosures.lean` (`5x5` cayley-menger determinant, `Z^2` gromov non-hyperbolicity, elliptic doubling bezout identities, and exact counterexample disproving discrete ollivier-ricci total-length monotonicity on depth-3 binary trees), `AtlasClosures_Wave2.lean` (exact `4,096`-codeword golay `[24,12,8]` / `759` octads, universal deg-9 & deg-27 druzkowski inversions, pillai/baker mod-4/8 obstructions, busy beaver ctl soundness).
- **logic, optimization & verified computation (`7` files):** `Item461.lean` (`|softmax - tropical| <= 2Vm/(G+m)`), `Item462.lean` (two formal counterexamples disproving naive sheaf belief-gluing + restricted integer-offset sheaf proof), `Item463.lean` (integer regret-matching cce/nash), `Item464.lean` (`Z/65521Z` echo-state universal readout), `Item465.lean` (reversible `n5` quine fixed point), `Item481.lean` (kraft inequality & levin universal search optimality), `Item484.lean` (e-graph saturation completeness & optimal extraction).
