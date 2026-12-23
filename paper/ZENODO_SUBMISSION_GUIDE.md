# zenodo archival submission guide (`softspace-math` v1.0.0)

## files to upload

1. `softspace_math_preprint_v1.0.0.pdf` (dense-plates research monograph)
2. `softspace-math-v1.0.0-source.zip` (clean `git archive` containing all `47` pure-kernel `lean 4.37.1` modules, `58` constructive witnesses, docs, and `scripts/verify_all.py`)
3. `SHA256SUMS.txt`

## metadata fields

- **resource type:** `Publication / Preprint`
- **title:** `softspace-math: computer-assisted proofs, constructive bounds, and pure-kernel lean 4.37.1 certificates across group theory, ramsey theory, bilinear rank, quantum error correction, and discrete geometry`
- **version:** `1.0.0`
- **license:** `Apache-2.0`
- **creators:** `aquarius lab` (aquarius lab); `numa, merlin` (aquarius lab)
- **related works:**
  - `IsSupplementTo`: `https://github.com/libdense/softspace-math`
  - `References`: `https://github.com/libdense/hyperfactored-ipr`
  - `References`: `https://github.com/libdense/softspace-local-ai`
  - `Cites`: `https://www.amazon.com/dp/B0H86L5Y1B`

## description (html for zenodo `<>` source-code button)

```html
<p><strong>softspace-math</strong> (v1.0.0, Apache-2.0) is a curated mathematical monograph and self-contained proof archive from <a href="https://aquariuslab.org/">aquarius lab</a> and merlin numa, pairing with <a href="https://github.com/libdense/hyperfactored-ipr">hyperfactor-ipr</a> (v1.0.1) and <a href="https://github.com/libdense/softspace-local-ai">softspace-local-ai</a> (v1.0.0).</p>

<p>All <strong>47 standalone pure-kernel Lean 4.37.1 proof modules</strong> (1,548 theorems and lemmas) compile under <code>lean -DwarningAsError=true</code> with zero Mathlib dependency, zero <code>sorry</code>, zero custom axioms, and zero <code>native_decide</code>. All 58 constructive witness files are replayed independently via <code>scripts/verify_all.py</code> with zero shared search code.</p>

<h3>Results by Topic (Ordered by Mathematical Significance)</h3>
<ul>
  <li><strong>Andrews-Curtis Conjecture:</strong> All 28/28 infinite Miller-Schupp families mechanized for all parameters (52 universal Lean 4.37.1 theorems, including all 6 exponential-peak O(2<sup>n</sup>) families); axiom-free proofs of D(4) &sim; &lt;x, y&gt; (838 moves) and P<sub>6</sub>(3) &sim; P<sub>6</sub>(3)<sup>&sigma;</sup> (513 moves); exhaustive rank-2 AK(3) peak &ge; 25 (1,596,072 classes through length 24); 102/102 length 14&ndash;16 classification plus length 17&ndash;18 witnesses.</li>
  <li><strong>Ramsey Theory (Kanamori-McAloon &amp; Paris-Harrington):</strong> New certified lower bound g(4, 5) &ge; 179 (179 &le; g(4, 5) &le; 189, 0 violations across 37,518,451 4-tuples) formally proved inside the Lean 4.37.1 kernel alongside Caicedo's upper bound and exact small thresholds.</li>
  <li><strong>Fast Matrix Multiplication:</strong> 123.80 billion zero-seed GPU flips plus exact mod-4 Hensel lifting to strictly ternary {-1, 0, +1} integer (&Zopf;) algorithms &lt;3,4,5&gt;<sub>&Zopf;</sub> = 48 (295 adds) and &lt;4,4,4&gt;<sub>&Zopf;</sub> = 49 (315 adds) universally proved in Lean 4.37.1, zero-seed &lt;4,4,5&gt;<sub>F2</sub> = 63, and &lt;5,5,5&gt;<sub>&Zopf;</sub> sparsity 1,187 &rarr; 968.</li>
  <li><strong>Quantum Error Correction (qLDPC &amp; Local Layouts):</strong> Double-centralizer orbit-soundness theorem and exact multi-orbit MITM certifying 35 exact-distance codes including Q<sub>8</sub> &times; C<sub>8</sub> [[128, 16, 12]] (kd<sup>2</sup>/n = 18.00), Q<sub>8</sub> &times; C<sub>9</sub> [[144, 14, 12]] (14.00), BB_90_8_10 (d = 10 in 0.489 s), and BB_72_12_6 (d = 6 in 0.0655 ms); support-minimal non-CSS theorem certifying [[60, 8, 10]] (13.33) and [[60, 6, 8]] (6.40); local boundary-completion theorem ([[613, 13, 16]], [[800, 8, 21]]); [[1000, 110, 4]] (g<sub>2D</sub> = 1.7600); and 21-tensor {5,4} HaPPY holographic min-cuts (3,080/3,080).</li>
  <li><strong>Boolean Functions, Circuits &amp; Coding Theory:</strong> Exact minimal ancilla-free Toffoli counts for 17 F<sub>2</sub><sup>4</sup> S-boxes, optimal TC = 7 for Keccak-&chi; and Ascon, power-map sign theorem on F<sub>32</sub>, 5/5 5-qubit Clifford+T unitaries, 34 strictly EA-inequivalent 8-variable bent functions (31 proved outside M#, 9 self-dual) including a 15-member clique constructing 16 MUBs in C<sup>256</sup>, 1.04&times; U58 banded ribbons, and optimal GF(256) [19, 12, 5] LRC.</li>
  <li><strong>Conway 99-Graph, Lattice Gauge Theory &amp; Formal Atlas:</strong> Order-3 T = 27 elimination and 21 order-2 obstruction theorems on Conway's 99-graph (mod-7 law, f = 1 rigidity, Tr(Q<sup>2</sup>) = 791); strong-coupling 4D lattice Yang-Mills mass-gap proofs on SU(3) and finite subgroups 2T(24), 2O(48), 2I(120); finite-cell 3D Ising, Amplituhedron BCFW, SYK, and EFT-hedron proofs; formal closures across h<sub>3</sub>(O)/E<sub>6</sub>, Leech lattice, Golay 759 octads, quintic Calabi-Yau instantons, rank-3 matroid Hodge-Riemann signatures, Druzkowski deg-9/27 inversions, and formal counterexamples disproving naive sheaf belief-gluing and discrete Ollivier-Ricci monotonicity.</li>
  <li><strong>Search Geometry &amp; Verified QMC:</strong> Lean 4.37.1 proofs of Lyapunov asymmetric bidirectional bounds, O(log N) anytime correlated stopping, zero-LUT tent-folded Sobolev H<sup>2</sup> lattice rules, and balanced factored Feistel bijections.</li>
</ul>
```
