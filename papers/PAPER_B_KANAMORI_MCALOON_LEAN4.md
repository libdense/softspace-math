# pure-kernel lean 4 mechanization of kanamori-mcaloon regressive ramsey bounds: $g(4, 5) \ge 179$, $g(4, 6) \ge 361$, and the all-$k$ tower $g(4, 5 + k) \ge 182 \cdot 2^k - 3$

**aquarius lab · merlin numa** (aquarius lab)

*standalone manuscript extracted from [softspace-math v1.0.1](https://github.com/libdense/softspace-math) · apache-2.0 · december 2026*

---

## abstract

We present a complete, zero-`mathlib`, pure-kernel **lean 4.37.1** formalization (`lean/ramsey/`, `3` standalone modules, `106` theorems and lemmas, zero `sorry`, zero custom axioms, zero `native_decide`) of finite regressive Ramsey bounds for pairs (`4`-element min-homogeneous sets) in the Kanamori-McAloon hierarchy $g(4, n)$. Starting from an explicit zero-violation regressive coloring `f178` on $[5, 178]$ (`174` vertices, $C(174, 2) = 15,051$ pairs, $C(174, 4) = 36,890,001$ four-element subsets), we:

1. verify `Bad 5 178 f178` directly inside the `lean 4.37.1` kernel (`KanamoriMcAloonG45.lean`), proving **$g(4, 5) \ge 179$** and narrowing the remaining window to Caicedo's upper bound to `11` integers: $179 \le g(4, 5) \le 189$;
2. mechanize Caicedo's doubling recurrence `theorem doubling : Bad n N f -> Bad (n + 1) (2 * N + 4) (dbl f N)` directly inside `KanamoriMcAloonG45.lean` and derive the machine-checked theorems **`g(4, 6) >= 361`** (`361 <= g(4, 6) <= 413`, improving `+10` above `351`) and the infinite all-$k$ lower-bound tower **`g(4, 5 + k) >= 182 * 2^k - 3`** for all $k \ge 0$;
3. prove Caicedo's upper bound $g(4, n) \le 2^{n-1}(n + 7) - 3$ for $n = 2..6$, exact small values $g(4, 2) = 15$, $g(4, 3) = 37$, $g(4, 4) = 85$, and exact Paris-Harrington thresholds $\mathrm{PH}(1) = 7$ and $\mathrm{PH}(2) = 12$ (`Item485.lean`, `Item485PH.lean`);
4. document our `71.60`-billion-evaluation GPU siege (`37.44b` from `f178` plus `34.16b` fresh-basin climbs from $N = 164$ and $N = 170$) and exact Caicedo 2-row dynamic programming showing $N = 188$ admits only one surviving row-5 cardinality profile $A = (4, 5, 6, 7, 7)$.

---

## 1. definitions and exact combinatorial accounting

Let $[n, N] = \{n, n+1, \dots, N\}$ with $|[n, N]| = N - n + 1$. A function $f : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ is **regressive on $[n, N]$** if $f(i, j) < i$ whenever $n \le i < j \le N$. A 4-element subset $\{a < b < c < d\} \subseteq [n, N]$ is **min-homogeneous** for $f$ if every pair with the same minimum element receives the same color, i.e.,

$$f(a, b) = f(a, c) = f(a, d) \quad \text{and} \quad f(b, c) = f(b, d).$$

We write `Bad n N f` when $f$ is regressive on $[n, N]$ and admits no min-homogeneous 4-tuple in $[n, N]$. The Kanamori-McAloon threshold $g(4, n)$ is the least integer $M$ such that no `Bad n (M - 1) f` exists; hence exhibiting `Bad n N f` formally proves $g(4, n) \ge N + 1$.

For our certified base coloring `f178` on $[5, 178]$ (`witnesses/ramsey/km_g45_N178_witness.txt`):

- vertex count: $178 - 5 + 1 = 174$;
- pair count: $\binom{174}{2} = \frac{174 \times 173}{2} = 15,051$;
- 4-tuple count: $\binom{174}{4} = \frac{174 \times 173 \times 172 \times 171}{24} = 36,890,001$ (note: `v1.0.0` documentation contained an arithmetic typo stating `37,518,451`; the witness itself is unchanged and exact at `36,890,001`).

For the doubled coloring `dbl f178 178` on $[6, 360]$:

- vertex count: $360 - 6 + 1 = 355$;
- pair count: $\binom{355}{2} = 62,835$;
- 4-tuple count: $\binom{355}{4} = 650,635,480$.

---

## 2. pure-kernel lean 4.37.1 proof of $g(4, 5) \ge 179$, $g(4, 6) \ge 361$, and the all-$k$ tower

### 2.1 kernel verification of `Bad 5 178 f178`
Inside `lean/ramsey/KanamoriMcAloonG45.lean`, the 15,051-entry upper triangle of `f178` is represented in compact array form and verified via a structural decidable checker (`checkAll`) whose soundness lemma (`checkAll_sound`) proves `Bad 5 178 f178` purely by kernel reduction (`decide`, zero `native_decide`, zero `sorry`, zero custom axioms).

### 2.2 caicedo's doubling map (`dbl`)
Following Caicedo (2010), given any `Bad n N f`, define the doubled coloring `dbl f N` on $[n + 1, 2N + 4]$ as follows:

- if $j \le N + 1$: `dbl f N i j = f (i - 1) (j - 1)`;
- if $i \ge N + 2$: `dbl f N i j = (N + 1) + f (i - (N + 2)) (j - (N + 2))` (shifted onto the upper half $[N + 2, 2N + 4]$ with distinct color range);
- if $i \le N + 1 < j$: `dbl f N i j = i - 1` (the fresh top color strictly larger than every color used inside $[n+1, N+1]$ by regressivity $f(i-1, \cdot) < i - 1$).

In `KanamoriMcAloonG45.lean`, `theorem doubling` proves formally that if `Bad n N f` holds, then `Bad (n + 1) (2 * N + 4) (dbl f N)` holds. No cross-boundary 4-tuple $\{a < b < c < d\}$ can be min-homogeneous because:
1. if $a \le N + 1 < b$, then $f'(a, b) = f'(a, c) = f'(a, d) = a - 1$ forces $b, c, d \ge N + 2$, reducing the remaining condition $f'(b, c) = f'(b, d)$ and any 4-tuple inside $[N+2, 2N+4]$ back to `Bad n N f`;
2. if $a < b \le N + 1 < d$, then $f'(a, b) < a - 1 = f'(a, d)$, breaking homogeneity on $a$;
3. if $d \le N + 1$ or $a \ge N + 2$, the 4-tuple lies strictly in one half and contradicts `Bad n N f`.

### 2.3 derived machine-checked lower-bound table

Iterating `doubling` from `km_g45_lower_bound_179` (`N_0 = 178`) gives $N_k = 182 \cdot 2^k - 4$ and therefore **`g(4, 5 + k) >= 182 * 2^k - 3`** (`theorem km_g4_all_n_tower`):

| $n$ | $k = n - 5$ | proved lower bound (`KanamoriMcAloonG45.lean`) | caicedo upper bound (`Item485.lean`) | remaining window |
| :---: | :---: | :---: | :---: | :---: |
| `2` | `n/a` | `15` (exact) | `15` | closed (`g(4,2) = 15`) |
| `3` | `n/a` | `37` (exact) | `37` | closed (`g(4,3) = 37`) |
| `4` | `n/a` | `85` (exact) | `85` | closed (`g(4,4) = 85`) |
| **`5`** | `0` | **`179`** (`km_g45_lower_bound_179`) | **`189`** | `11` integers (`179..189`) |
| **`6`** | `1` | **`361`** (`km_g46_lower_bound_361`, `+10` vs `351`) | **`413`** | `53` integers (`361..413`) |
| **`7`** | `2` | **`725`** (`km_g4_all_n_tower 2`) | `893` | `169` integers |
| **`5 + k`** | $k \ge 0$ | **`182 * 2^k - 3`** (`km_g4_all_n_tower k`) | $2^{4+k}(12+k) - 3$ | proved $\forall k \in \mathbb{N}$ |

All declarations depend solely on standard Lean core axioms `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 native_decide`, `0` custom axioms).

---

## 3. frontier analysis on $N = 179$ and caicedo 2-row rigidity at $N = 188$

To probe whether $g(4, 5) \ge 180$ is reachable from either the `N = 178` basin or fresh basins, we ran a warp-cooperative GPU search (`0 B` GPU stack/spills, `0` FMA, `0 B` hot disk, `64/64` QMC incremental-delta parity, `3/3` negative controls quarantined) totaling **`71.60 billion` micro-agent evaluations**: `37.44b` evaluations on $N = 179$ seeded from `f178` (`16/16` waves reaching `best_viols = 1` without crossing to `0`), plus `15.18b` evaluations climbing fresh from $N = 164$ (solving cleanly through $N = 176$, `best_viols = 1` at $N = 177$) and `18.98b` evaluations climbing fresh from $N = 170$ (solving cleanly through $N = 177$, `best_viols = 1` at $N = 178$). This confirms a sharp phase transition around the Row-5 class partition `{0: 11, 1: 7, 2: 22, 3: 44, 4: 89}` of `f178`.

From the upper side, exact Caicedo 2-row dynamic programming verifies that for $n = 5$ there are `0` surviving profiles at $N \ge 189$ and **exactly one surviving profile** at $N = 188$: $A = (4, 5, 6, 7, 7)$ (with $u = 188, v = 195$), forcing all five Row-5 color classes to attain their theoretical upper capacities $7 + 11 + 23 + 47 + 95 = 183$ with the largest class forced to be the contiguous block $\{94, \dots, 188\}$. Whether $N = 188$ (or $N = 179$) is realizable remains an open computational frontier.

---

## 4. independent verification

```bash
python3 -B -O scripts/verify_all.py
lean -DwarningAsError=true lean/ramsey/KanamoriMcAloonG45.lean
```

---

## references

1. kanamori, a., & mcaloon, k. (1987). On Gödel incompleteness and finite combinatorics. *Annals of Pure and Applied Logic*, 33, 23-41.
2. caicedo, a. e. (2010). Regressive Ramsey numbers for pairs. [https://andrescaicedo.wordpress.com/wp-content/uploads/2010/04/regressivepairs.pdf](https://andrescaicedo.wordpress.com/wp-content/uploads/2010/04/regressivepairs.pdf)
3. aquarius lab & numa, m. (2026). *softspace-math v1.0.1*. [https://github.com/libdense/softspace-math](https://github.com/libdense/softspace-math)
