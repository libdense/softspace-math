# zenodo archival submission guide (`softspace-math` v1.0.1)

## files to upload

1. `softspace_math_preprint_v1.0.1.pdf` (dense-plates research monograph)
2. `softspace-math-v1.0.1-source.zip` (clean `git archive` containing all `49` pure-kernel `lean 4.37.1` modules, `60` constructive witnesses, standalone `papers/`, docs, and `scripts/verify_all.py`)
3. `SHA256SUMS.txt`

## metadata fields

- **resource type:** `Publication / Preprint`
- **title:** `softspace-math: computer-assisted proofs, constructive bounds, and pure-kernel lean 4.37.1 certificates across group theory, ramsey theory, quantum error correction, bilinear rank, and discrete geometry`
- **version:** `1.0.1`
- **license:** `Apache-2.0`
- **creators:** `aquarius lab` (aquarius lab); `numa, merlin` (aquarius lab)
- **related works:**
  - `IsSupplementTo`: `https://github.com/libdense/softspace-math`
  - `References`: `https://github.com/libdense/hyperfactored-ipr`
  - `References`: `https://github.com/libdense/softspace-local-ai`
  - `Cites`: `https://www.amazon.com/dp/B0H86L5Y1B`

## description (html for zenodo `<>` source-code button)

```html
<p><strong>softspace-math</strong> (v1.0.1, Apache-2.0) is a curated mathematical monograph and self-contained proof archive from <a href="https://aquariuslab.org/">aquarius lab</a> and merlin numa, pairing with <a href="https://github.com/libdense/hyperfactored-ipr">hyperfactor-ipr</a> (v1.0.1) and <a href="https://github.com/libdense/softspace-local-ai">softspace-local-ai</a> (v1.0.0).</p>

<p>All <strong>49 standalone pure-kernel Lean 4.37.1 proof modules</strong> (1,635 theorems and lemmas) compile under <code>lean -DwarningAsError=true</code> with zero Mathlib dependency, zero <code>sorry</code>, zero custom axioms, and zero <code>native_decide</code>. All 60 constructive witness files are replayed independently via <code>scripts/verify_all.py</code> with zero shared search code.</p>

<h3>New in v1.0.1</h3>
<ul>
  <li><strong>35 Infinite Miller-Schupp Families (Lean 4.37.1):</strong> Expanded from 28 to 35 all-parameter infinite families (60 universal theorems, 34/35 strictly beyond NeurIPS 2025), adding 5-parameter unbounded-height nested powers, signed n/(n+1) divisor exponential-peak families, dual arbitrary-quotient slides, 6-parameter commutator towers, 8-parameter bidirectional twin opposite towers, 7-parameter p-fold iterated tower powers, and 6-parameter tower-plus-divisor exponential-peak families.</li>
  <li><strong>World-Record AK(3) Rank-2 Peak Lower Bound (&ge; 31):</strong> Exhaustive D<sub>4</sub>-invariant closure through total relator length 30 (590,961,228 canonical presentations across 73,876,424 D<sub>4</sub> orbits, depth 156), advancing +5 full length layers (106.2&times; larger exact closure) beyond the November 2026 cap-25 preprint.</li>
  <li><strong>Kanamori-McAloon g(4, 6) &ge; 361 &amp; All-k Tower (Lean 4.37.1):</strong> Mechanized Caicedo's doubling recurrence directly in <code>KanamoriMcAloonG45.lean</code> to prove g(4, 6) &ge; 361 (361 &le; g(4, 6) &le; 413) and g(4, 5 + k) &ge; 182 &middot; 2<sup>k</sup> &minus; 3 for all k &ge; 0, while correcting the documented 4-tuple count on [5, 178] to the exact binomial C(174, 4) = 36,890,001.</li>
  <li><strong>Exact-Proved Weight-8, Girth &ge; 6 qLDPC Codes (&eta; = 21.60 &amp; 18.86):</strong> Discovered and exhaustively exact-proved C<sub>10</sub> &times; C<sub>6</sub> [[120, 18, 12]] (kd<sup>2</sup>/n = 108/5 = 21.60, girth &ge; 6, 0 four-cycles), C<sub>14</sub> &times; C<sub>6</sub> [[168, 22, 12]] (132/7 = 18.86, girth &ge; 6), and non-abelian D<sub>8</sub> &times; C<sub>4</sub> [[128, 16, 12]] (18.00), mechanized in <code>SoftQEC/V101CodeCerts.lean</code>.</li>
  <li><strong>Standalone arXiv-Ready Manuscripts &amp; Literature Priority Audit:</strong> Includes two dedicated manuscripts in <code>papers/</code> covering Andrews-Curtis infinite families/AK(3) and Kanamori-McAloon bounds, plus explicit priority citations for NeurIPS 2025, Caicedo (2010), aiXiv:2611.00756, Lille FMM tables, and arXiv:2606.17268.</li>
</ul>

<h3>Complete Results by Topic</h3>
<ul>
  <li><strong>Andrews-Curtis Conjecture:</strong> 35 infinite Miller-Schupp families (60 universal Lean 4.37.1 theorems); axiom-free proofs of D(4) &sim; &lt;x, y&gt; (838 moves) and P<sub>6</sub>(3) &sim; P<sub>6</sub>(3)<sup>&sigma;</sup> (513 moves); exhaustive rank-2 AK(3) peak &ge; 31 (590,961,228 classes through length 30); 102/102 length 14&ndash;16 classification plus length 17&ndash;18 witnesses.</li>
  <li><strong>Ramsey Theory (Kanamori-McAloon &amp; Paris-Harrington):</strong> Pure-kernel Lean 4.37.1 proofs of g(4, 5) &ge; 179 (C(174, 4) = 36,890,001 4-tuples), g(4, 6) &ge; 361, g(4, 5 + k) &ge; 182 &middot; 2<sup>k</sup> &minus; 3 (&forall; k &ge; 0), Caicedo's upper bound, and exact small thresholds.</li>
  <li><strong>Quantum Error Correction (qLDPC &amp; Local Layouts):</strong> Double-centralizer orbit-soundness theorem and exact multi-orbit MITM certifying 38 exact-distance codes led by C<sub>10</sub> &times; C<sub>6</sub> [[120, 18, 12]] (&eta; = 21.60), C<sub>14</sub> &times; C<sub>6</sub> [[168, 22, 12]] (&eta; = 18.86), D<sub>8</sub> &times; C<sub>4</sub> &amp; Q<sub>8</sub> &times; C<sub>8</sub> [[128, 16, 12]] (18.00), Q<sub>8</sub> &times; C<sub>9</sub> [[144, 14, 12]] (14.00), BB_90_8_10, BB_72_12_6, support-minimal non-CSS [[60, 8, 10]] (13.33), local boundary-completion ([[613, 13, 16]], [[800, 8, 21]]), [[1000, 110, 4]] (g<sub>2D</sub> = 1.7600), and 21-tensor {5,4} HaPPY holographic min-cuts (3,080/3,080).</li>
  <li><strong>Search Geometry &amp; Verified QMC:</strong> Lean 4.37.1 proofs of Lyapunov asymmetric bidirectional bounds, O(log N) anytime correlated stopping, zero-LUT tent-folded Sobolev H<sup>2</sup> lattice rules, and balanced factored Feistel bijections.</li>
  <li><strong>Boolean Functions, Circuits &amp; Coding Theory:</strong> Exact minimal ancilla-free Toffoli counts for 17 F<sub>2</sub><sup>4</sup> S-boxes, optimal TC = 7 for Keccak-&chi; and Ascon, power-map sign theorem on F<sub>32</sub>, 5/5 5-qubit Clifford+T unitaries, 34 strictly EA-inequivalent 8-variable bent functions (31 proved outside M#, 9 self-dual) including a 15-member clique constructing 16 MUBs in C<sup>256</sup>, 1.04&times; U58 banded ribbons, and optimal GF(256) [19, 12, 5] LRC.</li>
  <li><strong>Conway 99-Graph, Lattice Gauge Theory &amp; Formal Atlas:</strong> Order-3 T = 27 elimination and 21 order-2 obstruction theorems on Conway's 99-graph; strong-coupling 4D lattice Yang-Mills mass-gap proofs on SU(3) and finite subgroups 2T(24), 2O(48), 2I(120); finite-cell 3D Ising, Amplituhedron BCFW, SYK, and EFT-hedron proofs; formal closures across h<sub>3</sub>(O)/E<sub>6</sub>, Leech lattice, Golay 759 octads, quintic Calabi-Yau instantons, rank-3 matroid Hodge-Riemann signatures, Druzkowski deg-9/27 inversions, and formal counterexamples disproving naive sheaf belief-gluing and discrete Ollivier-Ricci monotonicity.</li>
  <li><strong>Fast Matrix Multiplication (Independent Constructions):</strong> 163.15 billion zero-seed GPU flips plus exact mod-4 Hensel lifting to strictly ternary {-1, 0, +1} integer schemes matching known rank records (&lt;3,4,5&gt; = 48, &lt;4,4,4&gt; = 49, &lt;4,4,5&gt;<sub>F2</sub> = 63) universally proved in Lean 4.37.1, plus &lt;5,5,5&gt; sparsity 1,187 &rarr; 968.</li>
</ul>
```
