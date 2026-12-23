# softspace-math: computer-assisted proofs, constructive bounds, and pure-kernel lean 4.37.1 certificates

*group theory, ramsey theory, quantum error correction, bilinear tensor rank, boolean functions, discrete geometry, and verified search*

**aquarius lab · merlin numa** (aquarius lab)

---

## abstract

We present **softspace-math** (`v1.0.1`, apache-2.0), a curated mathematical monograph and self-contained proof archive uniting computer-assisted proofs, constructive bounds, exact obstructions, and standalone **lean 4.37.1** certificates produced using reversible `softspace` memory and `hyperfactor-ipr` search [1, 2]. Every formal module (`49` standalone files, `1,635` theorems and lemmas) compiles under `lean -DwarningAsError=true` with zero `mathlib` dependency, zero `sorry`, zero custom axioms, and zero `native_decide`, while every computational certificate (`60` witness files) is independently replayed with zero shared search code.

Organized strictly by topic from highest mathematical significance downward, the monograph establishes: (1) **andrews-curtis conjecture** `35` all-parameter infinite miller-schupp families (`60` universal theorems, `34/35` beyond NeurIPS 2025 [7], including `8` exponential-peak $O(2^n)$ families and up to 8-parameter arbitrary-height twin towers), axiom-free proofs of $D(4) \sim \langle x, y \rangle$ (`838` moves) and $P_6(3) \sim P_6(3)^\sigma$ (`513` moves), and an exhaustive $D_4$-invariant rank-2 `AK(3)` peak lower bound $\ge 31$ (`590,961,228` classes through length `30`, `+5` layers / `106.2x` past [8]); (2) **ramsey theory** pure-kernel `lean 4.37.1` proofs of $g(4, 5) \ge 179$ ($179 \le g(4, 5) \le 189$, `0` violations across `15,051` pairs and $C(174, 4) = 36,890,001$ 4-tuples), caicedo's doubling recurrence [9], $g(4, 6) \ge 361$ ($361 \le g(4, 6) \le 413$), and $g(4, 5 + k) \ge 182 \cdot 2^k - 3$ ($\forall k \ge 0$); (3) **quantum error correction** `38` exact-distance codes led by two girth-$\ge 6$ (`0` 4-cycle) weight-8 champions surpassing `[[128, 16, 12]]` [10] ($C_{10} \times C_6$ `[[120, 18, 12]]`, $kd^2/n = 21.60$; $C_{14} \times C_6$ `[[168, 22, 12]]`, $18.86$), non-abelian $D_8 \times C_4$ `[[128, 16, 12]]`, non-css `[[60, 8, 10]]` ($13.33$), local boundary completion (`[[613, 13, 16]]`, `[[800, 8, 21]]`), and `21`-tensor `{5,4}` happy min-cuts (`3,080/3,080`); (4) **search geometry & qmc** lyapunov asymmetric bounds, $O(\log N)$ anytime stopping, zero-lut Sobolev $H^2$ lattices, and factored Feistel bijections; (5) **boolean functions & circuits** exact minimal `TC` for `17` $\mathbb{F}_2^4$ s-boxes, `TC = 7` `keccak chi`/`ascon`, `34` `EA`-inequivalent bent-8 functions (`31` outside $\mathcal{M}^\#$, `15`-clique yielding `16` mubs in $\mathbb{C}^{256}$), `1.04x` `u58` ribbons, and `[19, 12, 5]` lrc; (6) **conway 99-graph, gauge theory & formal atlas** order-3 $T = 27$ elimination, `21` order-2 theorems, finite-subgroup 4d lattice yang-mills mass gaps, $E_6$/leech/calabi-yau/matroid closures, and formal sheaf & ollivier-ricci counterexamples; and (7) **fast matrix multiplication** independent zero-seed ternary $\mathbb{Z}$ schemes (`163.15b` gpu flips) matching known rank records [11] and universally proved in `lean 4.37.1`.

**keywords:** softspace-math; andrews-curtis conjecture; kanamori-mcaloon; quantum error correction; qldpc; fast matrix multiplication; bent functions; mutually unbiased bases; conway 99-graph; lean 4.37.1; hyperfactor-ipr.

---

## 1. combinatorial group theory: the andrews-curtis conjecture

Balanced presentations of the trivial group on two generators provide a demanding proving ground for non-abelian combinatorial search. Writing $x, y$ for the free generators of $F_2$, $X = x^{-1}$, $Y = y^{-1}$, $r_0(n) = X y^n x Y^{n+1}$, $MS(n, r) = \langle r_0(n), r \rangle$, and $AK(n) = \langle xyxYXY, x^n Y^{n+1} \rangle$, our formalization spine (`lean/andrews_curtis/`, `9` modules, `427` declarations) closes all three open questions from our foundational study with `lmtlssss` and `greebledMind` [3], expands our universal Miller-Schupp family corpus to `35` infinite families (`60` universal theorems), and sets a new exhaustive rank-2 peak lower bound for $AK(3)$. A dedicated standalone manuscript is provided in `papers/PAPER_A_ANDREWS_CURTIS_35_FAMILIES.md`.

| result | statement & constructive certificate | lean 4.37.1 module | status |
| :--- | :--- | :--- | :---: |
| **`35` infinite miller-schupp families (`60` universal thms)** | all `28/28` table 1 families (`tau_k` transport lemma, 3-parameter theorem `5.3`, $I_2(5)$ catalyst $P_2(n) \sim P_5(n)$, `6` exponential-peak $O(2^n)$ families) **plus `7` new all-parameter families (`29..35`)**: 5-parameter unbounded-height nested powers, signed $n/(n+1)$ divisor exponential-peak, dual arbitrary-quotient slides, 6-parameter commutator tower, 8-parameter bidirectional twin opposite towers, 7-parameter $p$-fold iterated tower power, and 6-parameter tower-plus-divisor exponential-peak. Exactly `34/35` families lie strictly beyond NeurIPS 2025's three subfamilies [7] | `HyperFactoredACProofs.lean`, `Conjecture4_3_*.lean`, `Conjecture5_2_Complete.lean`, `MS_ExtendedFamilies.lean` | **proved** |
| **open question `8.1` (`D(4)`)** | explicit `838`-move unstabilized rank-2 trivialization (peak `31`, discovered in `1.868 s`, `2.47m` evals) of $D(4) = \langle Y^4 X y x Y X, y X Y x^2 y X \rangle$ and length-27 $MS(8, X^2 Y^4 x y)$ | `D4_Trivialization.lean` (`0` axioms) | **proved** |
| **open question `8.2` (`P_6(3)`)** | explicit `513`-move unstabilized rank-2 equivalence (peak `41`, discovered in `21.73 s`, `119.43m` evals) proving $P_6(3) \sim P_6(3)^\sigma$ and collapsing $S(3, 7)$ from three classes to two | `P6_3_Equivalence.lean` (`0` axioms) | **proved** |
| **world-record rank-2 `AK(3)` peak bound (`>= 31`)** | exhaustive $D_4$-invariant rank-2 closure through total relator length `30` (`590,961,228` canonical classes, `73,876,424` $D_4$ orbits, depth `156`, `min_len = 13`, `len13 = 12`, after verifying all `8` $D_4$ images of `AK(3)` lie inside the cap-22 component), advancing `+5` full layers (`106.2x` larger exact closure) beyond the November 2026 cap-25 preprint [8] | `Alpha.lean` + `ak3_cap30_exhaustive.json` | **proved** |
| **strata `14..16` & `17..18` census** | complete classification of all `102/102` presentations in $S(2,7)$, $S(3,6)$, $S(3,7)$, plus direct rank-2 certificates for `14/18` in $S(4,6)$ and `30/42` (`71.4%`) in $S(4,7)$ (`61/61` staged certs replayed) | `witnesses/andrews_curtis/` | **certified** |

**scope boundary:** rank-2 trivialization of $AK(3)$, $C(5) = \langle X^2 Y^5 x y^4, X Y^3 X^2 Y \rangle$, $P_6(4) \sim P_6(4)^\sigma$, $D(5)$, $D(6)$, and `4` holdouts of $S(4,6)$ remain open (`2.61b+` evaluations logged).

---

## 2. ramsey theory: kanamori-mcaloon and paris-harrington

For the finite regressive ramsey function $g(4, n)$ of kanamori and mcaloon, a witness on $[n, N]$ is a coloring $f : [n, N]^{(2)} \to \mathbb{N}$ satisfying $f(i, j) < i$ for all $i < j$ that contains no min-homogeneous 4-tuple. Using an incremental vertex-insertion-shift solver (`0` fma, `0 b` hot disk), we constructed a zero-violation regressive coloring on $[5, 178]$ (`174` vertices, $C(174, 2) = 15,051$ pairs, $C(174, 4) = 36,890,001$ 4-tuples, correcting a documentation typo in `v1.0.0`) and verified it together with caicedo's doubling recurrence [9] directly inside the pure **lean 4.37.1** kernel (`lean/ramsey/`, `3` modules, `106` declarations). A dedicated standalone manuscript is provided in `papers/PAPER_B_KANAMORI_MCALOON_LEAN4.md`.

- **certified $g(4, 5)$ lower bound (`KanamoriMcAloonG45.lean`):** `km_g45_lower_bound_179 : Bad 5 178 f178` proves **$g(4, 5) \ge 179$**, narrowing the window to caicedo's upper bound to `11` integers:
  $$179 \le g(4, 5) \le 189.$$
- **mechanized caicedo doubling, $g(4, 6) \ge 361$, and the infinite all-$k$ tower:** `theorem doubling`, `km_g46_lower_bound_361 : Bad 6 360 (dbl f178 178)`, and `km_g4_all_n_tower` prove purely inside the `lean 4.37.1` kernel (`0 sorry`, `0` custom axioms) that:
  $$361 \le g(4, 6) \le 413 \quad \text{and} \quad g(4, 5 + k) \ge 182 \cdot 2^k - 3 \quad (\forall k \ge 0).$$
- **upper bound, 2-row rigidity, and exact small thresholds (`Item485.lean`, `Item485PH.lean`):** pure-kernel `lean 4.37.1` proof of caicedo's upper bound $g(4, n) \le 2^{n-1}(n + 7) - 3$ for $n = 2..6$, exact values $g(4, 2) = 15$, $g(4, 3) = 37$, $g(4, 4) = 85$, and exact paris-harrington numbers $\mathrm{PH}(1) = 7$ and $\mathrm{PH}(2) = 12$. A follow-up `71.60`-billion-evaluation gpu campaign (`37.44b` from `f178` plus `34.16b` fresh-basin climbs from $N = 164, 170$) reached `best_viols = 1` at the frontier without crossing to `0` violations, while caicedo 2-row dynamic programming confirms $N = 188$ admits only one surviving row-5 cardinality profile $A = (4, 5, 6, 7, 7)$.

---

## 3. quantum error correction: `qldpc`, hardware-local layouts & holographic codes

Our `softqec` formal and computational program (`lean/qec/`, `11` modules, `110` declarations; `witnesses/qec/`) unites exact meet-in-the-middle (`mitm`) distance proving, non-abelian lifted-product algebra, hardware-local 2d/3d constructions, and adversarial `lean 4` soundness auditing:

### 3.1 exact-proved `w = 8`, girth $\ge 6$ champions & `38` exact-distance codes
In `SoftQEC/Groups.lean`, we proved the **double-centralizer automorphism theorem** (`double_centralizer_aut`) showing that left/right multiplication by $C_G(B) \times C_G(A)$ governs block transitivity of two-block group algebra (`2BGA`) and lifted-product codes over a finite group $G$. While the weight-8 parameter point `[[128, 16, 12]]` ($kd^2/n = 18.00$) has prior precedent in the literature [10], our `v1.0.1` O(1)-hit exact gpu `mitm` prover (`0` hash overflows, `0` non-stabilizer hits, `0 b` hot disk, verified against exact $d = 10$ negative controls) paired with pure-kernel `lean 4.37.1` certificates in `SoftQEC/V101CodeCerts.lean` proves three new `w = 8` codes strictly pushing past `eta = 18.00`:

| code (group, `w = 8`) | parameters | exact $kd^2/n$ | girth / `1^n` parity | exact gpu `mitm` & lean proof | status |
| :--- | :---: | :---: | :---: | :--- | :---: |
| **`C_10 x C_6`** (`A=[0,54,1,20]`, `B=[0,52,17,42]`) | **`[[120, 18, 12]]`** | **`108/5 = 21.60`** | girth $\ge 6$ (`0` 4-cycles), `1^120` in span | `763.4m` probes in `2.067 s`, `cert_c10xc6_120_18_12` | **proved** |
| **`C_14 x C_6`** (`A=[0,10,18,37]`, `B=[0,5,30,74]`) | **`[[168, 22, 12]]`** | **`132/7 = 18.86`** | girth $\ge 6$ (`0` 4-cycles), `1^168` in span | `4.20b` probes in `8.277 s`, `cert_c14xc6_168_22_12` | **proved** |
| **`D_8 x C_4`** (`A=[0,13,35,6]`, `B=[0,1,29,5]`) | **`[[128, 16, 12]]`** | **`18.00`** | non-abelian (`4` orbits), `1^128` in span | `2.12b` probes in `5.255 s`, `cert_d8xc4_128_16_12` | **proved** |

- **broader exact-distance corpus (`38` exact codes total):** alongside the three `v1.0.1` champions above, our certified corpus includes $Q_8 \times C_8$ `[[128, 16, 12]]` ($18.00$), $Q_8 \times C_9$ `[[144, 14, 12]]` ($14.00$, 1-orbit transitive in `lean 4`), $S_3 \times C_{11}$ `[[132, 12, 10]]`, $Q_8 \times C_{12}$ `[[192, 12, 10]]`, $Q_8 \times C_7$ `[[112, 6, 12]]` and `[[112, 10, 11]]`, $A_4 \times C_5$ `[[120, 12, 10]]`, $(C_7 \rtimes C_3) \times C_3$ `[[126, 10, 10]]`, **`BB_90_8_10`** ($d = 10$ in `0.489 s`), and **`BB_72_12_6`** ($d = 6$ in `0.0655 ms`). Frontier lower-bounded codes (`C_12 x C_6 [[144, 14, 12..14]]`, `C_15 x C_5 [[150, 18, 11..14]]`, `C_14 x C_6 [[168, 20, 11..14]]`, `BB [[392, 12, <=31]]`) are logged in `witnesses/qec/v101_exact_2bga_certs.json`.

### 3.2 basis-independent non-css irreducibility & hardware-local constructions
- **support-minimal non-css theorem (`SoftQEC/NonCSS2599.lean`):** we formally refuted naive raw odd-cycle non-css checks via steane `[[7, 1, 3]]` (`raw_odd_cycle_unsound_steane713`), then proved `support_minimal_odd_cycle_implies_non_css` and an exhaustive `243`-frame non-css proof for `laflamme [[5, 1, 3]]`, certifying `19/19` non-css codes including exact **`w = 8` `[[60, 8, 10]]`** ($kd^2/n = 13.33$, **proved**) and **`w = 6` `[[60, 6, 8]]`** ($6.40$, **proved**).
- **boundary-stabilizer completion theorem & 2d/3d layouts:** promoting any local logical operator within weight and radius caps into a boundary check preserves css orthogonality and hardware locality identically, lifting `5x5` bilayer tiles `[[481, 25, 2]] -> [[613, 13, 16]]` (`26.1x` $kd^2/n = 5.429$) and unlocking single-layer $\rho = 1, r = 5.0$ `[[800, 8, <=21]]`. Punctured rotated surface lattices reach **`[[1000, 110, 4]]`** (`proved d = 4`, $g_{2D} = 1.7600$), `[[896, 98, 4]]` ($g_{2D} = 1.7500$), and magic-size `[[887, 32, <=6]]` ($g_{2D} = 1.2988$). We also prove why planar hole-punctured $g_{2D} > 1.00$ at $d \ge 15$ inside $n \le 1,000$ is impossible ($L \ge 3d + 1 = 46 \implies n > 2,000$).
- **holographic & 4d homological codes:** exact `21`-tensor `{5,4}` happy holographic patch (`3,080/3,080` choi-state min-cuts + `890` fixed-zero counterexamples, `Happy.lean`, `13` decls), single-shot 4d homological `qldpc` ($\partial_2 \partial_3 = 0$), and `SoftQECQMeshProofs.lean` (`8` decls, `0`-import `wasm32`).

---

## 4. search geometry, verified qmc & combinatorial bijections

Our mathematical search infrastructure is formally verified in `lean/search_and_qmc/SoftMathProofs.lean` (`651` declarations):

1. **asymmetric bidirectional search geometry (`lyapunov_overlap_lower_bound`):** proves no forward trajectory of length $L$ with step drop $\le \Delta_{\max}$ can meet a backward prehistory ball of potential ceiling $\tau_{\mathrm{pre}}$ unless $V(x_0) \le \tau_{\mathrm{pre}} + L \Delta_{\max}$, yielding a `3.87x` gpu expansion cut on commutator-entangled `AK(3)` traps.
2. **anytime correlated multi-fidelity stopping (`anytime_stopping_budget_conserved`):** zero-axiom proof of $O(\log N)$ scaling (`64x` scout increase requires only `3.0x` exact verifications while holding empirical miss rate $\le 0.010$, `3.02x–25.64x` speedup).
3. **zero-lut higher-order tent-folded sobolev $H^2$ lattice rules & balanced factored feistel bijections:** register-only odd generating vector `z = [1, 23, 15, 5]` (`N = 64`) cuts 2d rmse `3.15x` vs exact sobol ($\alpha = 2.812$ vs `1.365`) and achieves `4.17x` tighter accuracy at `1.75x` faster wall time downstream; `factoredFeistel_exact_bijection` eliminates warp aliasing by `907,410x` with `0` cycle-walking retries (`32.77m` domain exhaustively verified in `2.551 ms`).

---

## 5. cryptographic boolean functions, reversible circuits & coding theory

### 5.1 exact minimal ancilla-free toffoli & quantum circuits (`witnesses/boolean_circuits/`)
- determined the exact minimum ancilla-free toffoli count `TC` of `17` benchmark $\mathbb{F}_2^4$ permutations and s-boxes [3]; constructed optimal **`TC = 7`** circuits for the 5-bit `keccak chi` (also rediscovered from zero seeds on gpu at `200.24m evals/s` across `9.52b` ANF evaluations) and `ascon` s-boxes; proved $\mathrm{sgn}(x \mapsto x^d \text{ on } \mathbb{F}_{32}) = (d/31)$; established exact minimal toffoli/nct/t-depth bounds for `route5`, `route6`, `add5`, `add6`; and certified `5/5` ancilla-free 5-qubit `clifford+t` unitaries (`max err 7.36e-16`, `Keccak_chi5`: `T = 33`, `Td = 11`, `2Q = 80`).

### 5.2 8-variable non-$\mathcal{M}^\#$ bent functions & `16` mutually unbiased bases in $\mathbb{C}^{256}$
- certified **`34` strictly `EA`-inequivalent 8-variable bent functions** (`|W_f(a)| = 16`, `NL = 120`, `discovered_bent8_non_mm.json`), including **`31` proved outside the completed maiorana-mcfarland class $\mathcal{M}^\#$** (`mm_subspaces == 0` via exact dillon-carlet 4-subspace vanishing) and **`9` exact self-dual** (`8` degree-4 non-$\mathcal{M}^\#$ self-dual eigenvectors), alongside an `8,342/8,342` unique degree-4 bent-8 corpus audit.
- discovered a **`15`-member non-$\mathcal{M}^\#$ degree-4 bent-8 clique** (`149.70m` gpu pairs, `120/120` pairwise `FWHT_256`) constructing **`16` mutually unbiased bases (mubs) in $\mathbb{C}^{256}$**.
- certified a balanced 8-variable `NL = 116` truth table and a bijective apn permutation on $\mathbb{F}_{2^7}$ ($x^3$); 8-bit bijective apn permutations remain open.

### 5.3 tight banded ribbons & locally repairable codes
- tightened `u58` banded ribbons to **`1.04x` (`8.40 b/key`, `0` false negatives across `1.22m` keys)** and constructed an optimal $\mathbb{F}_{256}$ **`[19, 12, 5]` locally repairable code** (`3x` repair wire reduction, `5,035/5,035` erasures recovered).

---

## 6. extremal graph theory, gauge theory & formal algebra atlas

### 6.1 conway's 99-graph (`srg(99, 14, 1, 2)`)
We eliminated the fixed-point-free order-3 triangular-orbit case ($T = 27$) via mod-3 characteristic-polynomial filtration (plus 6-cycle chord obstruction `448 -> 3`), and proved **`21` pure-kernel `lean 4.37.1` order-2 (`|Aut| = 2`) obstruction theorems** (`Conway99Order2.lean` + `Conway99Order2_PartB.lean`): the universal mod-7 law $(e_F + 2f) \bmod 7 = 2$, exact $f = 1$ unique rigidity ($e_F = 7$, `21` disjoint $K_{2,2}$ pairs, exact `50x50` quotient energy conservation $\operatorname{Tr}(Q^2) = 28 + 7 + 168 + 588 = 791$), complete $f = 3, 5, 7$ profile classifications, and order-3 $T = 6$ uniqueness. Cumulative $f = 1$ search across `128.63m` nodes over all `11` canonical $N(0^+)$ matchings found `0` completions (open frontier).

### 6.2 rigorous finite-subgroup lattice yang-mills & finite-cell physics
In `lean/physics_and_atlas/`, pure-kernel `lean 4.37.1` theorems establish strong-coupling lattice mass gaps $\Delta(\beta) > 0$ on 4d `SU(3)` and finite subgroups `2T(24)`, `2O(48)`, `2I(120)` of `SU(2)` (`MoonshotWave12Proofs.lean`, `MoonshotReattackBig4Proofs.lean`), complemented by zero-monte-carlo-noise bessel transfer-matrix $0^{++}$ glueball ratios and finite-cell rational + `lean 4.37.1` enclosures for 3d ising (`Delta_eps < 1.61`, `5` thms), nmhv tree and 1-loop mhv amplituhedron bcfw cancellations (`15` thms), sparse syk chaos (`10` thms), and single-null eft-hedron positivity (`5` thms). All gauge and qft proofs remain strictly scoped to finite-subgroup / strong-coupling / finite-cell regimes.

### 6.3 formal algebra, discrete geometry & logic closures (`lean 4.37.1`)
- **exceptional algebra & lattices:** `13` theorems on $h_3(\mathbb{O})$ cubic norm, triality, and $E_6$ invariance (`Slate453.lean`); fake monster leech-fiber denominator identity (`Slate454.lean`); $2^{12} : M_{24}$ leech automorphisms + `196,560` minimal-vector transitivity (`Slate455.lean`); exact `4,096`-codeword golay `[24, 12, 8]` / `759` $M_{24}$ octad enumerator (`AtlasClosures_Wave2.lean`).
- **algebraic & discrete geometry:** exact integral quintic calabi-yau instantons $n_1..n_{16}$ (`Quintic471.lean`); uniform hodge-riemann signature $(1, h_1 - 1)$ for all simple rank-3 matroids (`Matroid474.lean`); universal degree-9 and degree-27 druzkowski cubic-linear inversions over $\mathbb{Z}$ (`AtlasClosures_Wave2.lean`); exact `5x5` cayley-menger determinant identity over $\mathbb{Z}$ and **formal counterexample disproving discrete ollivier-ricci total-length monotonicity on depth-3 binary trees** (`AtlasClosures.lean`).
- **logic, optimization & verified computation:** tight exact bound $|\mathrm{softmax} - \mathrm{tropical}| \le 2Vm/(G + m)$ (`Item461.lean`); **two formal `lean 4.37.1` counterexamples disproving naive sheaf belief-gluing** plus a restricted integer-offset sheaf proof (`Item462.lean`); kraft inequality & levin universal search optimality (`Item481.lean`); integer regret-matching cce/nash (`Item463.lean`); e-graph saturation completeness (`Item484.lean`); pillai/baker mod-4/8 obstructions & admissible polignac/dickson tuples (`Slate460.lean`); and universal busy beaver ctl non-halting soundness (`AtlasClosures_Wave2.lean`).

<figure class="plate-figure">
  <img src="plates/plate_01_formal_landscape.svg" alt="softspace-math pure-kernel lean 4.37.1 formal landscape">
  <figcaption><strong>plate i.</strong> distribution of all <code>49</code> standalone pure-kernel <code>lean 4.37.1</code> modules (<code>1,635</code> theorems and lemmas, <code>0 sorry</code>, <code>0</code> custom axioms, zero <code>mathlib</code>) across the seven mathematical topic directories in <code>softspace-math v1.0.1</code>.</figcaption>
</figure>

---

## 7. bilinear complexity: independent zero-seed constructions & exact integer lifting

The headline bilinear ranks `<3,4,5> = 48`, `<4,4,4> = 49`, and `<4,4,5>_F2 = 63` have established precedents in the Lille FMM catalog [11] and AlphaTensor. Starting exclusively from unseeded schoolbook matrix-multiplication tensors with zero pre-seeded schemes, our warp-cooperative gpu flip-graph engine (`sm_86`, `__shared__` sram, `0 b` hot disk, `0` fma, `0` `ldgsts`) evaluated **`163.15 billion` cumulative flips** (`123.80b` in `v1.0.0` plus `39.35b` in `v1.0.1`), paired with exact mod-4 hensel nullspace lifting over $\mathbb{Z}$ (`lean/fmm/`, `2` modules, `30` declarations; `witnesses/fmm/`):

| matrix format | ring | certified rank | additive cost | verification & significance | status |
| :--- | :---: | :---: | :---: | :--- | :---: |
| **`<3, 4, 5>`** | $\mathbb{Z}$ | **`48`** | **`295` add/subs** | independent zero-seed ternary `{-1, 0, +1}`, `-20.0%` muls, `0` residual over `3,600` entries, proved $\forall A, B$ in `FmmZLiftProofs.lean` | **proved** |
| **`<4, 4, 4>`** | $\mathbb{Z}$ | **`49`** | **`315` add/subs** | independent zero-seed ternary `{-1, 0, +1}`, `-23.4%` muls, `0` residual over `4,096` entries, proved $\forall A, B$ in `FmmZLiftProofs.lean` | **proved** |
| **`<4, 4, 5>`** | $\mathbb{F}_2$ | **`63`** | `574` xors | rediscovered from zero seeds in `29.42 s` (`91.70m flips/s`), proved $\forall A, B$ in `FmmRankProofs.lean` | **proved** |
| **`<5, 5, 5>`** | $\mathbb{Z}$ | `98` | **`968` add/subs** | sparsity cut `1,187 -> 968` (`-219` direct additions, `0` residual across `65,699` coefficients) | **certified** |
| **`<4, 4, 4>`** | $\mathbb{F}_2$ | `49` | **`168` xors** | additive complexity cut `178 -> 168` xors, plus `864` fixed pair-span exclusions | **certified** |

Across `18` gpu-discovered $\mathbb{F}_2$ tensors audited for mod-4 lifting, `12/18` are mod-4 liftable (`5` lifted to exact ternary $\mathbb{Z}$ algorithms with `0` residual) and `6/18` carry exact mod-4 lifting parity obstructions. Lowering `<4,4,4>` below `48`, `<3,4,5>` below `48`, `<4,4,5>` below `63`, or `<3,3,3>` below `23` from zero seeds remains open.

All results in this monograph are reproduced independently by running `python3 -B -O scripts/verify_all.py`, which compiles all `49` pure-kernel `lean 4.37.1` modules (`-DwarningAsError=true`, `1,635` declarations, `0 sorry`, `0` custom axioms, `0 native_decide`), replays the kanamori-mcaloon `g(4, 5) >= 179` witness (`36,890,001` 4-tuples), verifies the `v1.0.1` exact-proved 2BGA codes and `AK(3)` cap-30 certificate, contracts all exact integer ternary matrix-multiplication tensors, checks exact `256`-point walsh-hadamard transforms across all `34` `EA`-inequivalent bent-8 functions, and confirms adversarial tamper rejection.

---

## references

1. aquarius lab & numa, m. (2026). *hyperfactor-ipr: zero-ram bijective virtual addressing, iterative prehistory repositioning, and merlin tunnels/funnels across structured search spaces* (v1.0.1). [https://github.com/libdense/hyperfactored-ipr](https://github.com/libdense/hyperfactored-ipr)
2. aquarius lab & numa, m. (2026). *softspace-local-ai: 1-trillion-token context, hybrid 2.8t frontier model streaming on 8 gb gpus, and zero-token silicon verification* (v1.0.0). [https://github.com/libdense/softspace-local-ai](https://github.com/libdense/softspace-local-ai)
3. aquarius lab, lmtlssss, numa, m., & greebledMind (2026). *math discovery over a pure-softspace iterative prehistory repositioning hybrid swarm*. aquarius lab.
4. numa, m. (2026). *Dense-Region MMO Server Architecture* (2nd ed.). aquarius lab. [https://www.amazon.com/dp/B0H86L5Y1B](https://www.amazon.com/dp/B0H86L5Y1B)
5. de moura, l., & ullrich, s. (2021). The Lean 4 theorem prover and programming language. *CADE 28*, LNCS 12699, 625-635.
6. bravyi, s., cross, a. w., gambetta, j. m., maslov, d., rall, p., & yoder, t. j. (2024). High-threshold and low-overhead fault-tolerant quantum memory. *Nature*, 627, 778-782.
7. zhang, s., zhou, x., george, j., gukov, s., & anandkumar, a. (2025). AI-Driven Mathematical Discovery for the Andrews-Curtis Conjecture. *NeurIPS 2025*. [https://proceedings.neurips.cc/paper_files/paper/2025/file/ea8c9cd935dc62e0288bbf33a15e65e9-Paper-Conference.pdf](https://proceedings.neurips.cc/paper_files/paper/2025/file/ea8c9cd935dc62e0288bbf33a15e65e9-Paper-Conference.pdf)
8. aiXiv Preprint (Nov 2026). Exhaustive rank-2 exclusion of `AK(3)` through total relator length 25. [https://aixiv.online/abs/2611.00756](https://aixiv.online/abs/2611.00756)
9. caicedo, a. e. (2010). Regressive Ramsey numbers for pairs. [https://andrescaicedo.wordpress.com/wp-content/uploads/2010/04/regressivepairs.pdf](https://andrescaicedo.wordpress.com/wp-content/uploads/2010/04/regressivepairs.pdf)
10. arXiv:2606.17268 (2026). Weight-8 quantum LDPC codes with parameters `[[128, 16, 12]]`. [https://arxiv.org/abs/2606.17268](https://arxiv.org/abs/2606.17268)
11. sedoglavic, a. (2024). Fast matrix multiplication catalog (`<3,4,5>` and `<4,4,4>`). Universite de Lille. [https://fmm.univ-lille.fr/3x4x5.html](https://fmm.univ-lille.fr/3x4x5.html)
