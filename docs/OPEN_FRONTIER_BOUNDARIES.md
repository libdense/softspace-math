# open frontier boundaries and epistemic scope

Every mathematical result in `softspace-math` separates **proved** statements from **certified finite witnesses** and **open frontiers**. The items below remain open and are documented explicitly to prevent overclaiming:

1. **andrews-curtis conjecture:**
   - rank-2 trivialization of `AK(3)` remains open (our exhaustive census proves strict rank-2 peak `>= 25` through total length `24`).
   - `C(5) = <X^2 Y^5 x y^4, X Y^3 X^2 Y>`, `P_6(4) ~ P_6(4)^sigma`, `P_6(5) ~ P_6(5)^sigma`, `D(5)`, `D(6)`, `P_2(3) ~ P_6(3)`, and `4` holdouts of `S(4, 6)` remain open (`2.61b+` combined search evaluations logged).
2. **kanamori-mcaloon `g(4, 5)`:**
   - the exact value of `g(4, 5)` remains narrowed to the 11-integer interval `179 <= g(4, 5) <= 189`.
3. **fast matrix multiplication:**
   - beating `<4,4,4> <= 47`, `<3,4,5> <= 47`, `<4,4,5> <= 62`, or `<3,3,3> <= 22` from zero seeds remains open.
4. **quantum error correction:**
   - exact distances are proved via multi-orbit `mitm` for `35` codes (`n <= 192` CSS and `n <= 64` non-CSS) plus `BB_90_8_10` and `BB_72_12_6`. Larger local codes (`A1 [[489, 8, <=20]]`, `A2 [[648, 18, <=22]]`, `A2 [[800, 8, <=21]]`, `BB [[392, 12, <=31]]`) carry upper-bound distances (`d <= d_ub`) paired with proven lower brackets (`d_lb`); exact distance closure at those block lengths requires external exact integer linear programming.
   - planar hole-punctured rotated surface lattices with `g_2d > 1.00` at `d >= 15` inside `n <= 1,000` are proved impossible (`L >= 3d + 1 = 46 => n > 2,000`), leaving non-planar or twisted-boundary constructions as the open route.
5. **boolean functions & s-boxes:**
   - finding a new `8`-bit bijective apn permutation (`delta_F = 2`, `n = 8`) remains open; we certify `delta = 2` non-bijective apn on `n = 8`, `delta = 2` bijective apn on `n = 7`, and `delta = 4, NL = 112` bijections on `n = 8`.
   - `GF32_x7` (`TC = 10`) and `hwb5` (`TC = 8`) reached nonlinear residual `3` and `2` on our 5-bit gpu synthesizer and remain open for direct zero-seed synthesis.
6. **conway's 99-graph & mathematical physics:**
   - existence or non-existence of `srg(99, 14, 1, 2)` remains open (our `f = 1` order-2 search covered `106.64m` nodes across all `11` canonical `N(0+)` matchings with `0` completions, and order-3 `T = 27` is eliminated).
   - all 4d lattice yang-mills mass-gap proofs apply strictly to strong-coupling finite subgroups (`2T(24)`, `2O(48)`, `2I(120)`) and strong-coupling lattice `SU(3)`, **not** the continuum clay millennium problem.
   - 3d ising, amplituhedron, sparse syk, and eft-hedron certificates apply strictly to their stated finite-cell / finite-`N` / single-null regimes.
   - druzkowski cubic-linear inversions, pillai/baker modular obstructions, and busy beaver ctl deciders do not resolve the global jacobian conjecture or `BB(6)`.
