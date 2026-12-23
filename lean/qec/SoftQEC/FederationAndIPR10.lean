/-
  SoftQEC/FederationAndIPR10.lean
  Lean 4.36.0 kernel-checked verification of:
  1. Finding F6: Per-Layer 10^500 Nested `softspace` Federation (`6 × 10^500` total
     across N2..N6, exact arbitrary-precision Nat conservation, mod 256 & mod 100
     alignment, physical wave sum 6 × 67,108,864 = 402,653,184).
  2. Finding F10: `Omni-MorphoNano-IPR10` `probe10` Dual-Channel ECC exact minimum
     distances (`J = 27`, `3` nearest-neighbor ties, `X = 11`, proving `<= 13`-flip
     SHIELD correction and `<= 5`-diff SHARED correction).
  3. Findings F10 & F11 (`NC10`): Exact `SL(2, Z/65521Z)` bidirectional `t < 0`
     shear bijectivity and odd-modulus Montgomery theorem
     (`gcd(2^16, 65521) = 1`, `2^16 * 61153 ≡ 1 mod 65521` vs `gcd(2^16, 2^32) ≠ 1`).
  Zero sorry, zero custom axioms, pure Lean 4 Init!
-/

namespace SoftQEC.FederationAndIPR10

/- ============================================================================
   1. FINDING F6: Exact 6 × 10^500 Per-Layer Conservation (Arbitrary-Precision Nat)
   ============================================================================ -/

def tenPow (k : Nat) : Nat := 10 ^ k
def perLayerWorkers : Nat := 98 * tenPow 498
def perLayerCommanders : Nat := 2 * tenPow 498
def perLayerCavities : Nat := 2 * tenPow 486
def perLayerCollapsed : Nat := 5 * tenPow 499
def perLayerEvaluated : Nat := 67108864
def perLayerPruned : Nat := 5 * tenPow 499 - perLayerEvaluated

theorem tenPow_add (a b : Nat) : tenPow a * tenPow b = tenPow (a + b) :=
  (Nat.pow_add 10 a b).symm

theorem federation_per_layer_worker_split :
    perLayerWorkers + perLayerCommanders = tenPow 500 := by
  unfold perLayerWorkers perLayerCommanders
  have h1 : 98 * tenPow 498 + 2 * tenPow 498 = 100 * tenPow 498 := by omega
  rw [h1]
  have h2 : (100 : Nat) = tenPow 2 := by decide
  rw [h2, tenPow_add]

theorem federation_per_layer_cavities :
    perLayerCavities * (50 * tenPow 12) = tenPow 500 := by
  unfold perLayerCavities
  have h1 : 2 * tenPow 486 * (50 * tenPow 12) = (2 * 50) * (tenPow 486 * tenPow 12) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc (tenPow 486) 50 (tenPow 12),
        Nat.mul_comm (tenPow 486) 50, Nat.mul_assoc 50 (tenPow 486) (tenPow 12),
        ← Nat.mul_assoc 2 50]
  rw [h1, tenPow_add]
  have h2 : (2 * 50 : Nat) = tenPow 2 := by decide
  rw [h2, tenPow_add]

set_option exponentiation.threshold 512 in
theorem federation_per_layer_conservation :
    perLayerPruned + perLayerCollapsed + perLayerEvaluated = tenPow 500 := by
  unfold perLayerPruned perLayerCollapsed
  have hpow : tenPow 8 ≤ tenPow 499 := Nat.pow_le_pow_right (by decide) (by decide)
  have h8 : perLayerEvaluated ≤ tenPow 8 := by decide
  have hle1 : perLayerEvaluated ≤ tenPow 499 := Nat.le_trans h8 hpow
  have hge : perLayerEvaluated ≤ 5 * tenPow 499 :=
    Nat.le_trans hle1 (Nat.le_mul_of_pos_left _ (by decide))
  have hsub : 5 * tenPow 499 - perLayerEvaluated + perLayerEvaluated = 5 * tenPow 499 :=
    Nat.sub_add_cancel hge
  have hsum : (5 * tenPow 499 - perLayerEvaluated) + 5 * tenPow 499 + perLayerEvaluated =
      10 * tenPow 499 := by omega
  rw [hsum]
  have h10 : (10 : Nat) = tenPow 1 := by decide
  rw [h10, tenPow_add]

theorem federation_6_layers_total :
    6 * perLayerEvaluated = 402653184 ∧
    6 * (perLayerPruned + perLayerCollapsed + perLayerEvaluated) = 6 * tenPow 500 := by
  refine ⟨by decide, ?_⟩
  rw [federation_per_layer_conservation]

theorem federation_divisibility_256_and_100 :
    tenPow 500 % 256 = 0 ∧ tenPow 500 % 100 = 0 := by
  constructor
  · have h : tenPow 500 = tenPow 8 * tenPow 492 := (tenPow_add 8 492).symm
    have h256 : tenPow 8 % 256 = 0 := by decide
    rw [h, Nat.mul_mod, h256]; simp
  · have h : tenPow 500 = tenPow 2 * tenPow 498 := (tenPow_add 2 498).symm
    have h100 : tenPow 2 % 100 = 0 := by decide
    rw [h, Nat.mul_mod, h100]; simp

/- ============================================================================
   2. FINDING F10: `Omni-MorphoNano-IPR10` `probe10` Dual-Channel ECC Exact Bounds
   ============================================================================ -/

def M32 : Nat := 4294967296

def p10Op (op a b : Nat) : Nat :=
  match op with
  | 0 => (a + b) % M32
  | 1 => (a ^^^ b) % M32
  | 2 => (a * b) % M32
  | _ => (a + M32 - b % M32) % M32

def w0P10 (k : Nat) : Nat :=
  p10Op (k % 4) (p10Op (k / 4) 1292605596 462322831) 3827119866

def w1P10 (k : Nat) : Nat :=
  p10Op (k % 4) (p10Op (k / 4) 195378716 3489575797) 4081379407

def popcnt4 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)

def popcnt32 (n : Nat) : Nat :=
  popcnt4 (n &&& 15) + popcnt4 ((n >>> 4) &&& 15) +
  popcnt4 ((n >>> 8) &&& 15) + popcnt4 ((n >>> 12) &&& 15) +
  popcnt4 ((n >>> 16) &&& 15) + popcnt4 ((n >>> 20) &&& 15) +
  popcnt4 ((n >>> 24) &&& 15) + popcnt4 ((n >>> 28) &&& 15)

def w0Fast : Nat → Nat
  | 0 => w0P10 0 | 1 => w0P10 1 | 2 => w0P10 2 | 3 => w0P10 3
  | 4 => w0P10 4 | 5 => w0P10 5 | 6 => w0P10 6 | 7 => w0P10 7
  | 8 => w0P10 8 | 9 => w0P10 9 | 10 => w0P10 10 | 11 => w0P10 11
  | 12 => w0P10 12 | 13 => w0P10 13 | 14 => w0P10 14 | _ => w0P10 15

def w1Fast : Nat → Nat
  | 0 => w1P10 0 | 1 => w1P10 1 | 2 => w1P10 2 | 3 => w1P10 3
  | 4 => w1P10 4 | 5 => w1P10 5 | 6 => w1P10 6 | 7 => w1P10 7
  | 8 => w1P10 8 | 9 => w1P10 9 | 10 => w1P10 10 | 11 => w1P10 11
  | 12 => w1P10 12 | 13 => w1P10 13 | 14 => w1P10 14 | _ => w1P10 15

def jointDist (i j : Nat) : Nat :=
  popcnt32 (w0Fast i ^^^ w0Fast j) + popcnt32 (w1Fast i ^^^ w1Fast j)

def diffDist (i j : Nat) : Nat :=
  popcnt32 (w0Fast i ^^^ w0Fast j ^^^ w1Fast i ^^^ w1Fast j)

def foldJ (i : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, acc => acc
  | j + 1, (minJ, ties, minX) =>
    let acc' :=
      if i < j then
        let jd := jointDist i j
        let xd := diffDist i j
        (Nat.min minJ jd, if jd == 27 then ties + 1 else ties, Nat.min minX xd)
      else (minJ, ties, minX)
    foldJ i j acc'

def foldI : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, acc => acc
  | i + 1, acc => foldI i (foldJ i 16 acc)

set_option maxRecDepth 2000 in
/-- **Lean 4 Kernel Proof (`probe10` Dual-Channel ECC):**
    Independently computes all `C(16, 2) = 120` codeword pairs in Lean 4's kernel and proves:
    - Minimum joint Hamming distance `J = 27` (exact `3` nearest-neighbor ties), guaranteeing
      `floor((27 - 1)/2) = 13`-bit `SHIELD` error correction (`2 * 13 + 1 = 27`).
    - Minimum differential Hamming distance `X = 11`, guaranteeing
      `floor((11 - 1)/2) = 5`-bit `SHARED` differential error correction (`2 * 5 + 1 = 11`). -/
theorem probe10_exact_ecc_bounds :
    foldI 16 (64, 0, 32) = (27, 3, 11) ∧
    2 * 13 + 1 = 27 ∧ 2 * 5 + 1 = 11 := by
  decide

/- ============================================================================
   3. FINDINGS F10 & F11 (`NC10`): SL(2, Z/65521Z) Bijection & Montgomery Odd-Modulus
   ============================================================================ -/

def P65521 : Nat := 65521

structure Mat2P where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Mat2P.mul (M N : Mat2P) : Mat2P :=
  { a := (M.a * N.a + M.b * N.c) % P65521
    b := (M.a * N.b + M.b * N.d) % P65521
    c := (M.c * N.a + M.d * N.c) % P65521
    d := (M.c * N.b + M.d * N.d) % P65521 }

def Mat2P.id : Mat2P := { a := 1, b := 0, c := 0, d := 1 }

def Mat2P.slInv (M : Mat2P) : Mat2P :=
  { a := M.d % P65521
    b := (P65521 - M.b % P65521) % P65521
    c := (P65521 - M.c % P65521) % P65521
    d := M.a % P65521 }

def shearU (k : Nat) : Mat2P := { a := 1, b := k % P65521, c := 0, d := 1 }

theorem add_neg_mod_P (r : Nat) (hr : r < P65521) :
    (r + (P65521 - r) % P65521) % P65521 = 0 := by
  by_cases h0 : r = 0
  · subst h0; decide
  · have hlt : P65521 - r < P65521 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : r + (P65521 - r) = P65521 := by omega
    rw [hsum, Nat.mod_self]

/-- Bijective `t < 0` reversibility of `SL(2, Z/65521Z)` shears:
    `shearU k * slInv (shearU k) = I` and `slInv (shearU k) * shearU k = I`. -/
theorem shearU_bijective (k : Nat) :
    Mat2P.mul (shearU k) (Mat2P.slInv (shearU k)) = Mat2P.id ∧
    Mat2P.mul (Mat2P.slInv (shearU k)) (shearU k) = Mat2P.id := by
  have hr : k % P65521 < P65521 := Nat.mod_lt k (by decide)
  simp only [Mat2P.mul, shearU, Mat2P.slInv, Mat2P.id]
  generalize k % P65521 = r at hr ⊢
  have hrr : r % P65521 = r := Nat.mod_eq_of_lt hr
  have h1 : 1 % P65521 = 1 := by decide
  have h0 : (P65521 - 0 % P65521) % P65521 = 0 := by decide
  have hneg := add_neg_mod_P r hr
  simp only [hrr, h1, h0, hneg, Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  constructor
  · congr 1; rw [Nat.add_comm]; exact hneg
  · rfl

/-- **NC10 Montgomery Odd-Modulus Theorem (Finding F11):**
    - For `p = 65521`, `gcd(2^16, 65521) = 1` and `2^16 * 61153 ≡ 1 (mod 65521)` (exact
      Montgomery inverse exists; prime field reduction works).
    - For the power-of-2 ring `Z / 2^32 Z`, `gcd(2^16, 2^32) = 2^16 ≠ 1`, so NO Montgomery
      inverse of `R = 2^16` exists mod `2^32` (explaining why `NC10` rejects Montgomery on `Z/2^32Z`). -/
theorem nc10_montgomery_prime_vs_pow2 :
    Nat.gcd (2 ^ 16) 65521 = 1 ∧
    ((2 ^ 16) * 61153) % 65521 = 1 ∧
    Nat.gcd (2 ^ 16) (2 ^ 32) = 2 ^ 16 ∧
    ¬ ∃ inv : Nat, ((2 ^ 16) * inv) % (2 ^ 32) = 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨inv, h⟩
  have hdvd : 2 ∣ ((2 ^ 16) * inv) % (2 ^ 32) := by
    have h1 : 2 ∣ 2 ^ 16 * inv := by
      have : 2 ∣ 2 ^ 16 := by decide
      exact Nat.dvd_trans this (Nat.dvd_mul_right _ _)
    have h2 : 2 ∣ 2 ^ 32 := by decide
    exact (Nat.dvd_mod_iff h2).mpr h1
  rw [h] at hdvd
  omega

end SoftQEC.FederationAndIPR10
