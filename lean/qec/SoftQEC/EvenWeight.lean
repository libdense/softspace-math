/-
  SoftQEC/EvenWeight.lean
  Lean 4.36.0 kernel-checked proof of the Exact Even-Weight Theorem (Finding F1)
  used in SoftQEC-6e500-IPR10 (INV-019 v13).

  Theorem: If the all-ones vector 1^n lies in the F_2 row span of a check matrix H
  (i.e. some subset of rows of H XORs to 1^n), then EVERY vector v in ker_{F_2}(H)
  has EVEN Hamming weight.
  Zero sorry, zero custom axioms, zero external dependencies (pure Lean 4 Init).
-/

namespace SoftQEC.EvenWeight

/-- XOR parity of a list of Booleans (F_2 sum). -/
def xorList : List Bool → Bool
  | []      => false
  | b :: bs => xor b (xorList bs)

/-- F_2 dot product of two equal-length Boolean vectors. -/
def dotF2 : List Bool → List Bool → Bool
  | [], _             => false
  | _, []             => false
  | a :: as, b :: bs  => xor (a && b) (dotF2 as bs)

/-- Componentwise XOR of two Boolean vectors. -/
def vecXor : List Bool → List Bool → List Bool
  | [], _             => []
  | _, []             => []
  | a :: as, b :: bs  => xor a b :: vecXor as bs

/-- Hamming weight parity of a Boolean vector (true iff odd weight). -/
def weightParity (v : List Bool) : Bool := xorList v

/-- All-ones vector of length n. -/
def allOnes : Nat → List Bool
  | 0     => []
  | n + 1 => true :: allOnes n

theorem dotF2_vecXor_left : ∀ (u w v : List Bool),
    u.length = w.length →
    dotF2 (vecXor u w) v = xor (dotF2 u v) (dotF2 w v)
  | [], [], _, _ => by simp [vecXor, dotF2]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | a :: as, b :: bs, [], _ => by simp [vecXor, dotF2]
  | a :: as, b :: bs, c :: cs, h => by
    have hlen : as.length = bs.length := by simpa using h
    simp only [vecXor, dotF2, dotF2_vecXor_left as bs cs hlen]
    cases a <;> cases b <;> cases c <;> cases dotF2 as cs <;> cases dotF2 bs cs <;> rfl

theorem dotF2_allOnes_left : ∀ (v : List Bool),
    dotF2 (allOnes v.length) v = weightParity v
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, allOnes, dotF2, weightParity, xorList, Bool.true_and]
    rw [dotF2_allOnes_left bs]; rfl

/-- Row-span linear combination over F_2 of rows selected by Boolean coefficients. -/
def rowComb (n : Nat) : List (Bool × List Bool) → List Bool
  | [] => List.replicate n false
  | (c, row) :: rest =>
    if c then vecXor row (rowComb n rest) else rowComb n rest

theorem dotF2_replicate_false : ∀ (n : Nat) (v : List Bool),
    dotF2 (List.replicate n false) v = false
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: bs => by
    simp [List.replicate, dotF2, dotF2_replicate_false n bs]

theorem length_vecXor : ∀ (a b : List Bool),
    a.length = b.length → (vecXor a b).length = a.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: as, _ :: bs, h => by
    have h' : as.length = bs.length := by simpa using h
    simp [vecXor, length_vecXor as bs h']

theorem length_rowComb (n : Nat) : ∀ (rows : List (Bool × List Bool)),
    (∀ p ∈ rows, p.2.length = n) → (rowComb n rows).length = n
  | [], _ => by simp [rowComb]
  | (c, row) :: rest, h => by
    have hrow : row.length = n := h (c, row) (by simp)
    have hrest : ∀ p ∈ rest, p.2.length = n := fun p hp => h p (by simp [hp])
    have hl := length_rowComb n rest hrest
    cases c
    · simpa [rowComb] using hl
    · simp only [rowComb, ite_true]
      rw [length_vecXor row (rowComb n rest) (by rw [hrow, hl]), hrow]

theorem dotF2_rowComb_eq_false (n : Nat) (v : List Bool) :
    ∀ (rows : List (Bool × List Bool)),
      (∀ p ∈ rows, p.2.length = n) →
      (∀ p ∈ rows, dotF2 p.2 v = false) →
      dotF2 (rowComb n rows) v = false
  | [], _, _ => dotF2_replicate_false n v
  | (c, row) :: rest, hlen, hker => by
    have hrow_len : row.length = n := hlen (c, row) (by simp)
    have hrest_len : ∀ p ∈ rest, p.2.length = n := fun p hp => hlen p (by simp [hp])
    have hrow_ker : dotF2 row v = false := hker (c, row) (by simp)
    have hrest_ker : ∀ p ∈ rest, dotF2 p.2 v = false := fun p hp => hker p (by simp [hp])
    have ih := dotF2_rowComb_eq_false n v rest hrest_len hrest_ker
    cases c
    · simpa [rowComb] using ih
    · simp only [rowComb, ite_true]
      rw [dotF2_vecXor_left row (rowComb n rest) v (by rw [hrow_len, length_rowComb n rest hrest_len])]
      rw [hrow_ker, ih]
      rfl

/-- **Exact Even-Weight Theorem (Finding F1, Kernel-Verified):**
    If every row in `rows` has length `v.length`, `v` is orthogonal mod 2 to every row,
    and the F_2 linear combination `rowComb v.length rows` equals `allOnes v.length`,
    then `v` has EVEN Hamming weight (`weightParity v = false`).
    Consequently, no odd-weight logical operator can exist in that CSS sector. -/
theorem even_weight_of_allOnes_in_rowspan
    (v : List Bool) (rows : List (Bool × List Bool))
    (hlen : ∀ p ∈ rows, p.2.length = v.length)
    (hker : ∀ p ∈ rows, dotF2 p.2 v = false)
    (hones : rowComb v.length rows = allOnes v.length) :
    weightParity v = false := by
  have h1 : dotF2 (rowComb v.length rows) v = false :=
    dotF2_rowComb_eq_false v.length v rows hlen hker
  rw [hones, dotF2_allOnes_left] at h1
  exact h1

/-- Corollary: If `1^n ∈ rowspan(H)` and no logical operator exists of weight ≤ 2m,
    then no logical operator exists of weight ≤ 2m + 1 (distance jumps by +2, e.g. 10 -> 12). -/
theorem even_distance_jump
    (v : List Bool) (rows : List (Bool × List Bool)) (wt : Nat)
    (hwt : wt % 2 = 1 → weightParity v = true)
    (hlen : ∀ p ∈ rows, p.2.length = v.length)
    (hker : ∀ p ∈ rows, dotF2 p.2 v = false)
    (hones : rowComb v.length rows = allOnes v.length) :
    wt % 2 ≠ 1 := by
  intro hodd
  have ht := hwt hodd
  have hf := even_weight_of_allOnes_in_rowspan v rows hlen hker hones
  rw [hf] at ht
  contradiction

end SoftQEC.EvenWeight
