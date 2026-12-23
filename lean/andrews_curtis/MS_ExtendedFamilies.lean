/-
  MS_ExtendedFamilies.lean — Pure-Kernel Lean 4.37.1 Universal Machine Proofs of
  Extended Infinite Miller-Schupp Families (Families 29, 30, 31):

    1. Family 29 (`family_29_nested_powers_all`):
         MS(n, tau_{-k}(X^{h+1} y^{a * n^h} x^h y^b)) ~_AC <x, y>
       for ALL n : Nat, ALL arbitrary height h : Nat, ALL a, b, k : Int!
       (5-parameter infinite family with UNBOUNDED stable-letter count h!)

    2. Family 30 (`family_30_divisor_all`):
         MS(n, X y^k X y^m x y^{-m}) ~_AC <x, y>
       for ALL n : Nat, ALL m, k : Int whenever |m| divides n OR |m| divides (n + 1)!
       (Exponential-peak O(2^q) universal divisor family covering BOTH n and n + 1!)

    3. Family 31 (`family_31A_slide_all`, `family_31B_slide_all`):
         MS(n, tau_{-k}(X^2 y^{q*n} x y^c)) ~_AC <x, y>
         MS(n, tau_{-k}(X^2 y^c x y^{q*(n+1)})) ~_AC <x, y>
       for ALL n : Nat, ALL q, c, k : Int!

    4. Family 32 (`family_32_commutator_tower_all`, 6 parameters):
         MS(n, tau_{-k}(y^c [X^h, y^{a * n^h}] X y^b)) ~_AC <x, y>
       for ALL n, h : Nat, ALL a, b, c, k : Int!

    5. Family 33 (`family_33_twin_opposite_towers_all`, 8 parameters):
         MS(n, tau_{-k}(X^h y^{a * n^h} x^h X y^c x^m y^{d * (n+1)^m} X^m y^b)) ~_AC <x, y>
       for ALL n, h, m : Nat, ALL a, b, c, d, k : Int!

    6. Family 34 (`family_34_iterated_tower_power_all`, 7 parameters):
         MS(n, tau_{-k}(X y^a (X^h y^{q * n^h} x^h)^p y^b)) ~_AC <x, y>
       for ALL n, h, p : Nat, ALL a, b, q, k : Int!

    7. Family 35 (`family_35_tower_divisor_exp_all`, 6 parameters, O(2^q) peak):
         MS(n, tau_{-k}(X^{h+1} y^{a * n^h} x^h y^c X y^m x y^{-m})) ~_AC <x, y>
       for ALL n, h : Nat, ALL a, c, m, k : Int whenever |m| | n OR |m| | (n + 1)!

  Zero Mathlib (Init only), zero sorryAx, zero native_decide, zero custom axioms.
  Compiles cleanly under `lean -DwarningAsError=true`.
-/
import Init

namespace MSExtendedFamilies

inductive Letter where
  | x | y | X | Y
  deriving DecidableEq, Repr

open Letter

abbrev Word := List Letter
abbrev Pair := Word × Word

def bar : Letter → Letter
  | .x => .X | .X => .x | .y => .Y | .Y => .y

@[simp] theorem bar_x : bar x = X := rfl
@[simp] theorem bar_X : bar X = x := rfl
@[simp] theorem bar_y : bar y = Y := rfl
@[simp] theorem bar_Y : bar Y = y := rfl
@[simp] theorem bar_bar (l : Letter) : bar (bar l) = l := by cases l <;> rfl

def inv : Word → Word
  | [] => []
  | a :: t => inv t ++ [bar a]

@[simp] theorem inv_nil : inv [] = [] := rfl
@[simp] theorem inv_cons (a : Letter) (t : Word) : inv (a :: t) = inv t ++ [bar a] := rfl

theorem inv_append (u v : Word) : inv (u ++ v) = inv v ++ inv u := by
  induction u with
  | nil => simp
  | cons a t ih => simp [ih, List.append_assoc]

@[simp] theorem inv_inv (w : Word) : inv (inv w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [inv_append, ih]

def pow (l : Letter) : Nat → Word
  | 0 => []
  | n + 1 => l :: pow l n

@[simp] theorem pow_zero (l : Letter) : pow l 0 = [] := rfl

theorem pow_succ_right (l : Letter) (n : Nat) : pow l (n + 1) = pow l n ++ [l] := by
  induction n with
  | zero => rfl
  | succ k ih => change l :: pow l (k + 1) = l :: (pow l k ++ [l]); rw [ih]

theorem pow_add (l : Letter) (a b : Nat) : pow l (a + b) = pow l a ++ pow l b := by
  induction a with
  | zero => simp
  | succ k ih =>
    have h : k + 1 + b = (k + b) + 1 := by omega
    rw [h]; change l :: pow l (k + b) = l :: (pow l k ++ pow l b); rw [ih]

@[simp] theorem inv_pow (l : Letter) (n : Nat) : inv (pow l n) = pow (bar l) n := by
  induction n with
  | zero => rfl
  | succ k ih => change inv (l :: pow l k) = pow (bar l) (k + 1); rw [inv_cons, ih, pow_succ_right]

def zpow (l : Letter) (k : Int) : Word :=
  if k ≥ 0 then pow l k.toNat else pow (bar l) (-k).toNat

-- ============================================================================
-- 1. Free Group Equivalence FEq & Integer-Exponent Laws
-- ============================================================================

inductive FEq : Word → Word → Prop where
  | refl (w : Word) : FEq w w
  | symm {u v : Word} : FEq u v → FEq v u
  | trans {u v w : Word} : FEq u v → FEq v w → FEq u w
  | app {u1 v1 u2 v2 : Word} : FEq u1 v1 → FEq u2 v2 → FEq (u1 ++ u2) (v1 ++ v2)
  | cancel (l : Letter) : FEq [l, bar l] []

infix:50 " ≈ᶠ " => FEq

instance : Trans FEq FEq FEq where trans := FEq.trans
instance : Trans Eq FEq FEq where trans h1 h2 := h1 ▸ h2
instance : Trans FEq Eq FEq where trans h1 h2 := h2 ▸ h1

theorem feq_of_eq {u v : Word} (h : u = v) : u ≈ᶠ v := h ▸ FEq.refl u
theorem feq_app_left (w : Word) {u v : Word} (h : u ≈ᶠ v) : w ++ u ≈ᶠ w ++ v := FEq.app (FEq.refl w) h
theorem feq_app_right (w : Word) {u v : Word} (h : u ≈ᶠ v) : u ++ w ≈ᶠ v ++ w := FEq.app h (FEq.refl w)

theorem feq_cancel_left (l : Letter) : [bar l, l] ≈ᶠ [] := by
  have h := FEq.cancel (bar l); simpa using h

theorem feq_cancel_mid (u v : Word) (l : Letter) : u ++ [l, bar l] ++ v ≈ᶠ u ++ v :=
  calc u ++ [l, bar l] ++ v
    _ ≈ᶠ u ++ [] ++ v := feq_app_right v (feq_app_left u (FEq.cancel l))
    _ = u ++ v := by simp

theorem feq_cancel_mid_bar (u v : Word) (l : Letter) : u ++ [bar l, l] ++ v ≈ᶠ u ++ v :=
  calc u ++ [bar l, l] ++ v
    _ ≈ᶠ u ++ [] ++ v := feq_app_right v (feq_app_left u (feq_cancel_left l))
    _ = u ++ v := by simp

theorem feq_inv_right (w : Word) : w ++ inv w ≈ᶠ [] := by
  induction w with
  | nil => exact FEq.refl []
  | cons a t ih =>
    calc (a :: t) ++ inv (a :: t)
      _ = [a] ++ (t ++ inv t) ++ [bar a] := by simp [List.append_assoc]
      _ ≈ᶠ [a] ++ [] ++ [bar a] := feq_app_right [bar a] (feq_app_left [a] ih)
      _ = [a, bar a] := by simp
      _ ≈ᶠ [] := FEq.cancel a

theorem feq_inv_left (w : Word) : inv w ++ w ≈ᶠ [] := by
  have h := feq_inv_right (inv w); simpa using h

theorem feq_pow_cancel_eq (l : Letter) (n : Nat) : pow l n ++ pow (bar l) n ≈ᶠ [] := by
  rw [← inv_pow]; exact feq_inv_right (pow l n)

theorem feq_pow_cancel_ge (l : Letter) (a b : Nat) (h : b ≤ a) :
    pow l a ++ pow (bar l) b ≈ᶠ pow l (a - b) := by
  have heq : pow l a = pow l (a - b) ++ pow l b := by
    rw [← pow_add]; congr 1; omega
  calc pow l a ++ pow (bar l) b
    _ = pow l (a - b) ++ (pow l b ++ pow (bar l) b) := by rw [heq, List.append_assoc]
    _ ≈ᶠ pow l (a - b) ++ [] := feq_app_left (pow l (a - b)) (feq_pow_cancel_eq l b)
    _ = pow l (a - b) := by simp

theorem feq_pow_cancel_le (l : Letter) (a b : Nat) (h : a ≤ b) :
    pow l a ++ pow (bar l) b ≈ᶠ pow (bar l) (b - a) := by
  have heq : pow (bar l) b = pow (bar l) a ++ pow (bar l) (b - a) := by
    rw [← pow_add]; congr 1; omega
  calc pow l a ++ pow (bar l) b
    _ = (pow l a ++ pow (bar l) a) ++ pow (bar l) (b - a) := by rw [heq, ← List.append_assoc]
    _ ≈ᶠ [] ++ pow (bar l) (b - a) := feq_app_right (pow (bar l) (b - a)) (feq_pow_cancel_eq l a)
    _ = pow (bar l) (b - a) := by simp

theorem inv_zpow_eq (l : Letter) (k : Int) : inv (zpow l k) = zpow l (-k) := by
  unfold zpow
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hpos : k ≥ 0
    · have hneg : ¬ (-k ≥ 0) := by omega
      have htn : (-(-k)).toNat = k.toNat := by omega
      simp only [hpos, hneg, ↓reduceIte, inv_pow, htn]
    · have hneg : -k ≥ 0 := by omega
      simp only [hpos, hneg, ↓reduceIte, inv_pow, bar_bar]

theorem feq_zpow_add (l : Letter) (a b : Int) : zpow l a ++ zpow l b ≈ᶠ zpow l (a + b) := by
  unfold zpow
  by_cases ha : a ≥ 0 <;> by_cases hb : b ≥ 0
  · have hab : a + b ≥ 0 := by omega
    simp only [ha, hb, hab, ↓reduceIte]; rw [← pow_add]
    have hn : a.toNat + b.toNat = (a + b).toNat := by omega
    rw [hn]; exact FEq.refl _
  · by_cases hab : a + b ≥ 0
    · simp only [ha, hb, hab, ↓reduceIte]
      have hle : (-b).toNat ≤ a.toNat := by omega
      have hsub : a.toNat - (-b).toNat = (a + b).toNat := by omega
      rw [← hsub]; exact feq_pow_cancel_ge l a.toNat (-b).toNat hle
    · simp only [ha, hb, hab, ↓reduceIte]
      have hle : a.toNat ≤ (-b).toNat := by omega
      have hsub : (-b).toNat - a.toNat = (-(a + b)).toNat := by omega
      rw [← hsub]; exact feq_pow_cancel_le l a.toNat (-b).toNat hle
  · by_cases hab : a + b ≥ 0
    · simp only [ha, hb, hab, ↓reduceIte]
      have hle : (-a).toNat ≤ b.toNat := by omega
      have hsub : b.toNat - (-a).toNat = (a + b).toNat := by omega
      rw [← hsub]
      have h1 := feq_pow_cancel_le (bar l) (-a).toNat b.toNat hle
      simpa using h1
    · simp only [ha, hb, hab, ↓reduceIte]
      have hle : b.toNat ≤ (-a).toNat := by omega
      have hsub : (-a).toNat - b.toNat = (-(a + b)).toNat := by omega
      rw [← hsub]
      have h1 := feq_pow_cancel_ge (bar l) (-a).toNat b.toNat hle
      simpa using h1
  · have hab : ¬ (a + b ≥ 0) := by omega
    simp only [ha, hb, hab, ↓reduceIte]; rw [← pow_add]
    have hn : (-a).toNat + (-b).toNat = (-(a + b)).toNat := by omega
    rw [hn]; exact FEq.refl _

theorem zpow_ofNat (l : Letter) (n : Nat) : zpow l (Int.ofNat n) = pow l n := by
  unfold zpow
  have h : (Int.ofNat n) ≥ 0 := by change (↑n : Int) ≥ 0; omega
  simp only [h, ↓reduceIte]; rfl

theorem zpow_neg_ofNat (l : Letter) (n : Nat) : zpow l (-(Int.ofNat n)) = pow (bar l) n := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold zpow
    have h : ¬ (-(Int.ofNat (k + 1)) ≥ 0) := by change ¬ (-(↑(k + 1) : Int) ≥ 0); omega
    simp only [h, ↓reduceIte]
    have h2 : (-(-(Int.ofNat (k + 1)))).toNat = k + 1 := by change (-(-(↑(k + 1) : Int))).toNat = k + 1; omega
    rw [h2]

theorem feq_zpow_conj_cancel (l : Letter) (k s : Int) :
    zpow l (-k) ++ zpow l s ++ zpow l k ≈ᶠ zpow l s := by
  calc zpow l (-k) ++ zpow l s ++ zpow l k
    _ ≈ᶠ zpow l (-k + s) ++ zpow l k := feq_app_right (zpow l k) (feq_zpow_add l (-k) s)
    _ ≈ᶠ zpow l (-k + s + k) := feq_zpow_add l (-k + s) k
    _ = zpow l s := by congr 1; omega

-- ============================================================================
-- 2. Rank-2 Andrews-Curtis Equivalence ACReach & General Contextual Substitution
-- ============================================================================

inductive ACReach : Pair → Pair → Prop where
  | refl (p : Pair) : ACReach p p
  | symm {p q : Pair} : ACReach p q → ACReach q p
  | trans {p q r : Pair} : ACReach p q → ACReach q r → ACReach p r
  | feq {a1 b1 a2 b2 : Word} : a1 ≈ᶠ b1 → a2 ≈ᶠ b2 → ACReach (a1, a2) (b1, b2)
  | swap (a b : Word) : ACReach (a, b) (b, a)
  | invL (a b : Word) : ACReach (a, b) (inv a, b)
  | conjL (g : Letter) (a b : Word) : ACReach (a, b) ([g] ++ a ++ [bar g], b)
  | mulRL (a b : Word) : ACReach (a, b) (a ++ b, b)

infix:45 " ∼ " => ACReach

instance : Trans ACReach ACReach ACReach where trans := ACReach.trans
instance : Trans Eq ACReach ACReach where trans h1 h2 := h1 ▸ h2
instance : Trans ACReach Eq ACReach where trans h1 h2 := h2 ▸ h1

theorem ac_feqL {a1 b1 : Word} (h : a1 ≈ᶠ b1) (c : Word) : (a1, c) ∼ (b1, c) := ACReach.feq h (FEq.refl c)
theorem ac_feqR (c : Word) {a2 b2 : Word} (h : a2 ≈ᶠ b2) : (c, a2) ∼ (c, b2) := ACReach.feq (FEq.refl c) h

theorem ac_invR (a b : Word) : (a, b) ∼ (a, inv b) :=
  ACReach.trans (ACReach.swap a b) (ACReach.trans (ACReach.invL b a) (ACReach.swap (inv b) a))

theorem ac_conjL_word (w a b : Word) : (a, b) ∼ (w ++ a ++ inv w, b) := by
  induction w generalizing a with
  | nil => simp; exact ACReach.refl _
  | cons g t ih =>
    calc (a, b)
      _ ∼ (t ++ a ++ inv t, b) := ih a
      _ ∼ ([g] ++ (t ++ a ++ inv t) ++ [bar g], b) := ACReach.conjL g _ b
      _ = ((g :: t) ++ a ++ inv (g :: t), b) := by simp [List.append_assoc]

theorem ac_conjR_word (w a b : Word) : (a, b) ∼ (a, w ++ b ++ inv w) :=
  ACReach.trans (ACReach.swap a b)
    (ACReach.trans (ac_conjL_word w b a) (ACReach.swap _ a))

theorem ac_rotL (u v b : Word) : (u ++ v, b) ∼ (v ++ u, b) := by
  calc (u ++ v, b)
    _ ∼ (inv u ++ (u ++ v) ++ inv (inv u), b) := ac_conjL_word (inv u) (u ++ v) b
    _ = ((inv u ++ u) ++ (v ++ u), b) := by simp [List.append_assoc]
    _ ∼ ([] ++ (v ++ u), b) := ac_feqL (feq_app_right (v ++ u) (feq_inv_left u)) b
    _ = (v ++ u, b) := by simp

theorem ac_rotR (a u v : Word) : (a, u ++ v) ∼ (a, v ++ u) :=
  ACReach.trans (ACReach.swap a (u ++ v)) (ACReach.trans (ac_rotL u v a) (ACReach.swap (v ++ u) a))

theorem ac_mulLL (a b : Word) : (a, b) ∼ (b ++ a, b) :=
  ACReach.trans (ACReach.mulRL a b) (ac_rotL a b b)

theorem ac_mulRL_inv (a b : Word) : (a, b) ∼ (a ++ inv b, b) :=
  calc (a, b)
    _ ∼ (a, inv b) := ac_invR a b
    _ ∼ (a ++ inv b, inv b) := ACReach.mulRL a (inv b)
    _ ∼ (a ++ inv b, inv (inv b)) := ac_invR (a ++ inv b) (inv b)
    _ = (a ++ inv b, b) := by simp

theorem ac_strip_pow_right (l : Letter) (a : Word) (n : Nat) :
    (a ++ pow l n, [l]) ∼ (a, [l]) := by
  induction n with
  | zero => simp; exact ACReach.refl _
  | succ k ih =>
    calc (a ++ pow l (k + 1), [l])
      _ = ((a ++ pow l k) ++ [l], [l]) := by rw [pow_succ_right, List.append_assoc]
      _ ∼ (((a ++ pow l k) ++ [l]) ++ inv [l], [l]) := ac_mulRL_inv _ [l]
      _ = ((a ++ pow l k) ++ [l, bar l] ++ [], [l]) := by simp [List.append_assoc]
      _ ∼ ((a ++ pow l k) ++ [], [l]) := ac_feqL (feq_cancel_mid (a ++ pow l k) [] l) [l]
      _ = (a ++ pow l k, [l]) := by simp
      _ ∼ (a, [l]) := ih

theorem ac_strip_bar_pow_right (l : Letter) (a : Word) (n : Nat) :
    (a ++ pow (bar l) n, [l]) ∼ (a, [l]) := by
  induction n with
  | zero => simp; exact ACReach.refl _
  | succ k ih =>
    calc (a ++ pow (bar l) (k + 1), [l])
      _ = ((a ++ pow (bar l) k) ++ [bar l], [l]) := by rw [pow_succ_right, List.append_assoc]
      _ ∼ (((a ++ pow (bar l) k) ++ [bar l]) ++ [l], [l]) := ACReach.mulRL _ [l]
      _ = ((a ++ pow (bar l) k) ++ [bar l, l] ++ [], [l]) := by simp [List.append_assoc]
      _ ∼ ((a ++ pow (bar l) k) ++ [], [l]) := ac_feqL (feq_cancel_mid_bar (a ++ pow (bar l) k) [] l) [l]
      _ = (a ++ pow (bar l) k, [l]) := by simp
      _ ∼ (a, [l]) := ih

theorem ac_strip_zpow_right (l : Letter) (a : Word) (k : Int) :
    (a ++ zpow l k, [l]) ∼ (a, [l]) := by
  unfold zpow
  by_cases hk : k ≥ 0
  · simp only [hk, ↓reduceIte]; exact ac_strip_pow_right l a k.toNat
  · simp only [hk, ↓reduceIte]; exact ac_strip_bar_pow_right l a (-k).toNat

theorem ac_strip_zpow_left (l : Letter) (a : Word) (k : Int) :
    (zpow l k ++ a, [l]) ∼ (a, [l]) :=
  ACReach.trans (ac_rotL (zpow l k) a [l]) (ac_strip_zpow_right l a k)

/-- General contextual substitution in the LEFT relator using RIGHT relator `v ++ inv u`:
    replaces `u` by `v` inside `p ++ u ++ s` while leaving the right relator invariant! -/
theorem ac_subL (p u v s : Word) :
    (p ++ u ++ s, v ++ inv u) ∼ (p ++ v ++ s, v ++ inv u) := by
  have hfeq : (p ++ (v ++ inv u) ++ inv p) ++ (p ++ u ++ s) ≈ᶠ p ++ v ++ s := by
    calc (p ++ (v ++ inv u) ++ inv p) ++ (p ++ u ++ s)
      _ = p ++ v ++ inv u ++ ((inv p ++ p) ++ (u ++ s)) := by simp [List.append_assoc]
      _ ≈ᶠ p ++ v ++ inv u ++ ([] ++ (u ++ s)) :=
          feq_app_left (p ++ v ++ inv u) (feq_app_right (u ++ s) (feq_inv_left p))
      _ = p ++ v ++ ((inv u ++ u) ++ s) := by simp [List.append_assoc]
      _ ≈ᶠ p ++ v ++ ([] ++ s) := feq_app_left (p ++ v) (feq_app_right s (feq_inv_left u))
      _ = p ++ v ++ s := by simp
  calc (p ++ u ++ s, v ++ inv u)
    _ ∼ (p ++ u ++ s, p ++ (v ++ inv u) ++ inv p) := ac_conjR_word p (p ++ u ++ s) (v ++ inv u)
    _ ∼ ((p ++ (v ++ inv u) ++ inv p) ++ (p ++ u ++ s), p ++ (v ++ inv u) ++ inv p) :=
        ac_mulLL (p ++ u ++ s) (p ++ (v ++ inv u) ++ inv p)
    _ ∼ (p ++ v ++ s, p ++ (v ++ inv u) ++ inv p) := ac_feqL hfeq _
    _ ∼ (p ++ v ++ s, v ++ inv u) := ACReach.symm (ac_conjR_word p (p ++ v ++ s) (v ++ inv u))

/-- General contextual substitution in the RIGHT relator using LEFT relator `v ++ inv u`. -/
theorem ac_subR (p u v s : Word) :
    (v ++ inv u, p ++ u ++ s) ∼ (v ++ inv u, p ++ v ++ s) :=
  ACReach.trans (ACReach.swap _ _)
    (ACReach.trans (ac_subL p u v s) (ACReach.swap _ _))

/-- Contextual substitution when left relator `r` is AC-equivalent (by conjugacy/inversion alone,
    i.e., invariant under the right relator) to `v ++ inv u` via `∀ w, (r, w) ∼ (v ++ inv u, w)`. -/
theorem ac_subR_of_equiv {r u v : Word} (hr : ∀ w, (r, w) ∼ (v ++ inv u, w)) (p s : Word) :
    (r, p ++ u ++ s) ∼ (r, p ++ v ++ s) :=
  ACReach.trans (hr _) (ACReach.trans (ac_subR p u v s) (ACReach.symm (hr _)))

theorem ac_subL_of_equiv {r u v : Word} (hr : ∀ w, (w, r) ∼ (w, v ++ inv u)) (p s : Word) :
    (p ++ u ++ s, r) ∼ (p ++ v ++ s, r) :=
  ACReach.trans (hr _) (ACReach.trans (ac_subL p u v s) (ACReach.symm (hr _)))

-- ============================================================================
-- 3. Homomorphism Transport (sigma & tau_k) & Miller-Schupp Base Relator r0(n)
-- ============================================================================

def applyHom (φ : Letter → Word) : Word → Word
  | [] => []
  | l :: t => φ l ++ applyHom φ t

@[simp] theorem applyHom_nil (φ : Letter → Word) : applyHom φ [] = [] := rfl
@[simp] theorem applyHom_cons (φ : Letter → Word) (l : Letter) (t : Word) :
    applyHom φ (l :: t) = φ l ++ applyHom φ t := rfl

theorem applyHom_append (φ : Letter → Word) (u v : Word) :
    applyHom φ (u ++ v) = applyHom φ u ++ applyHom φ v := by
  induction u with
  | nil => rfl
  | cons l t ih => simp [ih, List.append_assoc]

theorem applyHom_pow (φ : Letter → Word) (l l' : Letter) (n : Nat)
    (hl : φ l = [l']) : applyHom φ (pow l n) = pow l' n := by
  induction n with
  | zero => rfl
  | succ k ih => change φ l ++ applyHom φ (pow l k) = l' :: pow l' k; rw [hl, ih]; rfl

theorem applyHom_inv (φ : Letter → Word)
    (hinv : ∀ l, φ (bar l) ≈ᶠ inv (φ l)) (w : Word) :
    applyHom φ (inv w) ≈ᶠ inv (applyHom φ w) := by
  induction w with
  | nil => exact FEq.refl []
  | cons l t ih =>
    calc applyHom φ (inv (l :: t))
      _ = applyHom φ (inv t) ++ φ (bar l) := by simp [applyHom_append]
      _ ≈ᶠ inv (applyHom φ t) ++ inv (φ l) := FEq.app ih (hinv l)
      _ = inv (φ l ++ applyHom φ t) := (inv_append _ _).symm

theorem applyHom_feq (φ : Letter → Word)
    (hinv : ∀ l, φ (bar l) ≈ᶠ inv (φ l)) {u v : Word} (h : u ≈ᶠ v) :
    applyHom φ u ≈ᶠ applyHom φ v := by
  induction h with
  | refl _ => exact FEq.refl _
  | symm _ ih => exact FEq.symm ih
  | trans _ _ ih1 ih2 => exact FEq.trans ih1 ih2
  | app _ _ ih1 ih2 => rw [applyHom_append, applyHom_append]; exact FEq.app ih1 ih2
  | cancel l =>
    calc applyHom φ [l, bar l]
      _ = φ l ++ φ (bar l) := by simp
      _ ≈ᶠ φ l ++ inv (φ l) := feq_app_left (φ l) (hinv l)
      _ ≈ᶠ [] := feq_inv_right (φ l)

theorem hom_preserves_ac (φ : Letter → Word)
    (hinv : ∀ l, φ (bar l) ≈ᶠ inv (φ l)) {p q : Pair} (h : p ∼ q) :
    (applyHom φ p.1, applyHom φ p.2) ∼ (applyHom φ q.1, applyHom φ q.2) := by
  induction h with
  | refl _ => exact ACReach.refl _
  | symm _ ih => exact ACReach.symm ih
  | trans _ _ ih1 ih2 => exact ACReach.trans ih1 ih2
  | feq h1 h2 => exact ACReach.feq (applyHom_feq φ hinv h1) (applyHom_feq φ hinv h2)
  | swap _ _ => exact ACReach.swap _ _
  | invL a _ =>
    exact ACReach.trans (ACReach.invL _ _) (ac_feqL (FEq.symm (applyHom_inv φ hinv a)) _)
  | conjL g a b =>
    calc (applyHom φ a, applyHom φ b)
      _ ∼ (φ g ++ applyHom φ a ++ inv (φ g), applyHom φ b) := ac_conjL_word (φ g) _ _
      _ ∼ (φ g ++ applyHom φ a ++ φ (bar g), applyHom φ b) :=
          ac_feqL (feq_app_left (φ g ++ applyHom φ a) (FEq.symm (hinv g))) _
      _ = (applyHom φ ([g] ++ a ++ [bar g]), applyHom φ b) := by simp [applyHom_append, List.append_assoc]
  | mulRL _ _ => rw [applyHom_append]; exact ACReach.mulRL _ _

def r0 (n : Nat) : Word := [X] ++ pow y n ++ [x] ++ pow Y (n + 1)

def sigmaMap : Letter → Word
  | .x => [x] | .X => [X] | .y => [Y] | .Y => [y]

theorem sigmaMap_inv (l : Letter) : sigmaMap (bar l) ≈ᶠ inv (sigmaMap l) := by
  cases l <;> exact FEq.refl _

theorem applyHom_sigma_zpow (z : Int) :
    applyHom sigmaMap (zpow y z) = zpow y (-z) := by
  unfold zpow
  by_cases hz0 : z = 0
  · subst hz0; rfl
  · by_cases hpos : z ≥ 0
    · have hneg : ¬ (-z ≥ 0) := by omega
      have hn : (-(-z)).toNat = z.toNat := by omega
      simp only [hpos, hneg, ↓reduceIte, hn]
      exact applyHom_pow sigmaMap y Y z.toNat rfl
    · have hneg : -z ≥ 0 := by omega
      simp only [hpos, hneg, ↓reduceIte]
      exact applyHom_pow sigmaMap Y y (-z).toNat rfl

theorem sigma_r0_ac (n : Nat) (r : Word) :
    (r0 n, r) ∼ (applyHom sigmaMap (r0 n), r) := by
  have hsig : applyHom sigmaMap (r0 n) = ([X] ++ pow Y n ++ [x]) ++ pow y (n + 1) := by
    simp [r0, applyHom_append, applyHom_pow sigmaMap y Y n rfl,
          applyHom_pow sigmaMap Y y (n + 1) rfl, sigmaMap, List.append_assoc]
  have hinv : inv (r0 n) = pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]) := by
    simp [r0, inv_append, bar, List.append_assoc]
  calc (r0 n, r)
    _ ∼ (inv (r0 n), r) := ACReach.invL (r0 n) r
    _ = (pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]), r) := by rw [hinv]
    _ ∼ (([X] ++ pow Y n ++ [x]) ++ pow y (n + 1), r) := ac_rotL _ _ r
    _ = (applyHom sigmaMap (r0 n), r) := by rw [hsig]

theorem sigma_preserves_ms_triv (n : Nat) (r : Word)
    (h : (r0 n, r) ∼ ([x], [y])) :
    (r0 n, applyHom sigmaMap r) ∼ ([x], [y]) := by
  have h1 := hom_preserves_ac sigmaMap sigmaMap_inv h
  have h1' : (applyHom sigmaMap (r0 n), applyHom sigmaMap r) ∼ ([x], [Y]) := by
    simpa [sigmaMap] using h1
  calc (r0 n, applyHom sigmaMap r)
    _ ∼ (applyHom sigmaMap (r0 n), applyHom sigmaMap r) := sigma_r0_ac n (applyHom sigmaMap r)
    _ ∼ ([x], [Y]) := h1'
    _ ∼ ([x], inv [Y]) := ac_invR [x] [Y]
    _ = ([x], [y]) := rfl

def tauMap (k : Int) : Letter → Word
  | .x => zpow y k ++ [x]
  | .X => [X] ++ zpow y (-k)
  | .y => [y]
  | .Y => [Y]

theorem tauMap_inv (k : Int) (l : Letter) : tauMap k (bar l) ≈ᶠ inv (tauMap k l) := by
  cases l with
  | x =>
    apply feq_of_eq; change [X] ++ zpow y (-k) = inv (zpow y k ++ [x])
    rw [inv_append, inv_zpow_eq]; rfl
  | X =>
    apply feq_of_eq; have hk : -(-k) = k := by omega
    change zpow y k ++ [x] = inv ([X] ++ zpow y (-k))
    rw [inv_append, inv_zpow_eq, hk]; rfl
  | y => exact FEq.refl _
  | Y => exact FEq.refl _

theorem applyHom_tau_zpow (k z : Int) :
    applyHom (tauMap k) (zpow y z) = zpow y z := by
  unfold zpow
  by_cases hz : z ≥ 0
  · simp only [hz, ↓reduceIte]; exact applyHom_pow (tauMap k) y y z.toNat rfl
  · simp only [hz, ↓reduceIte]; exact applyHom_pow (tauMap k) Y Y (-z).toNat rfl

theorem tau_fixes_r0 (n : Nat) (k : Int) :
    applyHom (tauMap k) (r0 n) ≈ᶠ r0 n := by
  have h1 : applyHom (tauMap k) (r0 n) =
      [X] ++ (zpow y (-k) ++ zpow y (Int.ofNat n) ++ zpow y k) ++ ([x] ++ pow Y (n + 1)) := by
    rw [zpow_ofNat]
    simp [r0, applyHom_append, applyHom_pow (tauMap k) y y n rfl,
          applyHom_pow (tauMap k) Y Y (n + 1) rfl, tauMap, List.append_assoc]
  calc applyHom (tauMap k) (r0 n)
    _ = [X] ++ (zpow y (-k) ++ zpow y (Int.ofNat n) ++ zpow y k) ++ ([x] ++ pow Y (n + 1)) := h1
    _ ≈ᶠ [X] ++ zpow y (Int.ofNat n) ++ ([x] ++ pow Y (n + 1)) :=
        feq_app_right _ (feq_app_left [X] (feq_zpow_conj_cancel y k (Int.ofNat n)))
    _ = r0 n := by rw [zpow_ofNat]; simp [r0, List.append_assoc]

theorem tau_transport (n : Nat) (k : Int) (r : Word)
    (h : (r0 n, r) ∼ ([x], [y])) :
    (r0 n, applyHom (tauMap k) r) ∼ ([x], [y]) := by
  have h1 := hom_preserves_ac (tauMap k) (tauMap_inv k) h
  have h1' : (applyHom (tauMap k) (r0 n), applyHom (tauMap k) r) ∼ (zpow y k ++ [x], [y]) := by
    simpa [tauMap] using h1
  calc (r0 n, applyHom (tauMap k) r)
    _ ∼ (applyHom (tauMap k) (r0 n), applyHom (tauMap k) r) :=
        ac_feqL (FEq.symm (tau_fixes_r0 n k)) _
    _ ∼ (zpow y k ++ [x], [y]) := h1'
    _ ∼ ([x], [y]) := ac_strip_zpow_left y [x] k

-- ============================================================================
-- 4. One-Stable-Letter Finisher: MS(n, X y^e) ~_AC <x, y>
-- ============================================================================

theorem ms_one_stable_triv (n : Nat) (e : Int) :
    (r0 n, [X] ++ zpow y e) ∼ ([x], [y]) := by
  have hr_eq : ∀ w, (w, [X] ++ zpow y e) ∼ (w, zpow y e ++ inv [x]) := by
    intro w
    calc (w, [X] ++ zpow y e)
      _ ∼ (w, zpow y e ++ [X]) := ac_rotR w [X] (zpow y e)
      _ = (w, zpow y e ++ inv [x]) := rfl
  have hr_eq_inv : ∀ w, (w, [X] ++ zpow y e) ∼ (w, zpow y (-e) ++ inv [X]) := by
    intro w
    calc (w, [X] ++ zpow y e)
      _ ∼ (w, inv ([X] ++ zpow y e)) := ac_invR w _
      _ = (w, zpow y (-e) ++ [x]) := by rw [inv_append, inv_zpow_eq]; rfl
      _ = (w, zpow y (-e) ++ inv [X]) := rfl
  have hfeq : zpow y (-e) ++ pow y n ++ zpow y e ++ pow Y (n + 1) ≈ᶠ [Y] := by
    calc zpow y (-e) ++ pow y n ++ zpow y e ++ pow Y (n + 1)
      _ = (zpow y (-e) ++ zpow y (Int.ofNat n) ++ zpow y e) ++ zpow y (-(Int.ofNat (n + 1))) := by
          rw [zpow_ofNat, zpow_neg_ofNat]; rfl
      _ ≈ᶠ zpow y (Int.ofNat n) ++ zpow y (-(Int.ofNat (n + 1))) :=
          feq_app_right _ (feq_zpow_conj_cancel y e (Int.ofNat n))
      _ ≈ᶠ zpow y (Int.ofNat n + -(Int.ofNat (n + 1))) := feq_zpow_add y _ _
      _ = zpow y (-1) := by
          congr 1; change (↑n : Int) + -(↑(n + 1) : Int) = -1; omega
      _ = [Y] := rfl
  calc (r0 n, [X] ++ zpow y e)
    _ = ([] ++ [X] ++ (pow y n ++ [x] ++ pow Y (n + 1)), [X] ++ zpow y e) := by simp [r0, List.append_assoc]
    _ ∼ ([] ++ zpow y (-e) ++ (pow y n ++ [x] ++ pow Y (n + 1)), [X] ++ zpow y e) :=
        ac_subL_of_equiv hr_eq_inv [] (pow y n ++ [x] ++ pow Y (n + 1))
    _ = ((zpow y (-e) ++ pow y n) ++ [x] ++ pow Y (n + 1), [X] ++ zpow y e) := by simp [List.append_assoc]
    _ ∼ ((zpow y (-e) ++ pow y n) ++ zpow y e ++ pow Y (n + 1), [X] ++ zpow y e) :=
        ac_subL_of_equiv hr_eq (zpow y (-e) ++ pow y n) (pow Y (n + 1))
    _ ∼ ([Y], [X] ++ zpow y e) := ac_feqL hfeq _
    _ ∼ (inv [Y], [X] ++ zpow y e) := ACReach.invL [Y] _
    _ = ([y], [X] ++ zpow y e) := rfl
    _ ∼ ([X] ++ zpow y e, [y]) := ACReach.swap _ _
    _ ∼ ([X], [y]) := ac_strip_zpow_right y [X] e
    _ ∼ (inv [X], [y]) := ACReach.invL [X] [y]
    _ = ([x], [y]) := rfl

-- ============================================================================
-- 5. Miller-Schupp Block Collapse Lemmas (Both Directions!)
-- ============================================================================

/-- Left-relator normal form: `r0 n ~ pow y (n+1) ++ inv ([X] ++ pow y n ++ [x])`. -/
theorem r0_equiv_pos_block (n : Nat) (w : Word) :
    (r0 n, w) ∼ (pow y (n + 1) ++ inv ([X] ++ pow y n ++ [x]), w) := by
  have hinv : inv (r0 n) = pow y (n + 1) ++ inv ([X] ++ pow y n ++ [x]) := by
    simp [r0, inv_append, bar, List.append_assoc]
  calc (r0 n, w)
    _ ∼ (inv (r0 n), w) := ACReach.invL (r0 n) w
    _ = (pow y (n + 1) ++ inv ([X] ++ pow y n ++ [x]), w) := by rw [hinv]

/-- Left-relator normal form: `r0 n ~ pow Y (n+1) ++ inv ([X] ++ pow Y n ++ [x])`. -/
theorem r0_equiv_neg_block (n : Nat) (w : Word) :
    (r0 n, w) ∼ (pow Y (n + 1) ++ inv ([X] ++ pow Y n ++ [x]), w) := by
  have hinv : inv ([X] ++ pow Y n ++ [x]) = [X] ++ pow y n ++ [x] := by
    simp [inv_append]
  calc (r0 n, w)
    _ = (([X] ++ pow y n ++ [x]) ++ pow Y (n + 1), w) := by simp [r0, List.append_assoc]
    _ ∼ (pow Y (n + 1) ++ ([X] ++ pow y n ++ [x]), w) := ac_rotL _ _ w
    _ = (pow Y (n + 1) ++ inv ([X] ++ pow Y n ++ [x]), w) := by rw [hinv]

theorem ms_collapse_pos_nat (n : Nat) :
    ∀ (q : Nat) (p s : Word),
      (r0 n, p ++ [X] ++ pow y (q * n) ++ [x] ++ s) ∼
      (r0 n, p ++ pow y (q * (n + 1)) ++ s)
  | 0, p, s => by
    have h0a : 0 * n = 0 := Nat.zero_mul n
    have h0b : 0 * (n + 1) = 0 := Nat.zero_mul (n + 1)
    rw [h0a, h0b, pow_zero]
    have h : p ++ [X] ++ [] ++ [x] ++ s ≈ᶠ p ++ [] ++ s := by
      simpa [List.append_assoc] using feq_cancel_mid_bar p s x
    exact ac_feqR (r0 n) h
  | q + 1, p, s => by
    have hsplit : p ++ [X] ++ pow y ((q + 1) * n) ++ [x] ++ s ≈ᶠ
        (p ++ [X] ++ pow y (q * n) ++ [x]) ++ ([X] ++ pow y n ++ [x]) ++ s := by
      have hm : (q + 1) * n = q * n + n := by rw [Nat.add_mul, Nat.one_mul]
      rw [hm, pow_add]
      have hc := feq_cancel_mid (p ++ [X] ++ pow y (q * n)) (pow y n ++ [x] ++ s) x
      exact FEq.symm (by simpa [List.append_assoc] using hc)
    have hmul : (q + 1) * (n + 1) = q * (n + 1) + (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hfin : p ++ pow y (q * (n + 1)) ++ (pow y (n + 1) ++ s) = p ++ pow y ((q + 1) * (n + 1)) ++ s := by
      rw [List.append_assoc, ← List.append_assoc (pow y (q * (n + 1))), ← pow_add, ← hmul]
      simp only [List.append_assoc]
    calc (r0 n, p ++ [X] ++ pow y ((q + 1) * n) ++ [x] ++ s)
      _ ∼ (r0 n, (p ++ [X] ++ pow y (q * n) ++ [x]) ++ ([X] ++ pow y n ++ [x]) ++ s) :=
          ac_feqR (r0 n) hsplit
      _ ∼ (r0 n, (p ++ [X] ++ pow y (q * n) ++ [x]) ++ pow y (n + 1) ++ s) :=
          ac_subR_of_equiv (r0_equiv_pos_block n) (p ++ [X] ++ pow y (q * n) ++ [x]) s
      _ = (r0 n, p ++ [X] ++ pow y (q * n) ++ [x] ++ (pow y (n + 1) ++ s)) := by simp [List.append_assoc]
      _ ∼ (r0 n, p ++ pow y (q * (n + 1)) ++ (pow y (n + 1) ++ s)) :=
          ms_collapse_pos_nat n q p (pow y (n + 1) ++ s)
      _ = (r0 n, p ++ pow y ((q + 1) * (n + 1)) ++ s) := by rw [hfin]

theorem ms_collapse_neg_nat (n : Nat) :
    ∀ (q : Nat) (p s : Word),
      (r0 n, p ++ [X] ++ pow Y (q * n) ++ [x] ++ s) ∼
      (r0 n, p ++ pow Y (q * (n + 1)) ++ s)
  | 0, p, s => by
    have h0a : 0 * n = 0 := Nat.zero_mul n
    have h0b : 0 * (n + 1) = 0 := Nat.zero_mul (n + 1)
    rw [h0a, h0b, pow_zero]
    have h : p ++ [X] ++ [] ++ [x] ++ s ≈ᶠ p ++ [] ++ s := by
      simpa [List.append_assoc] using feq_cancel_mid_bar p s x
    exact ac_feqR (r0 n) h
  | q + 1, p, s => by
    have hsplit : p ++ [X] ++ pow Y ((q + 1) * n) ++ [x] ++ s ≈ᶠ
        (p ++ [X] ++ pow Y (q * n) ++ [x]) ++ ([X] ++ pow Y n ++ [x]) ++ s := by
      have hm : (q + 1) * n = q * n + n := by rw [Nat.add_mul, Nat.one_mul]
      rw [hm, pow_add]
      have hc := feq_cancel_mid (p ++ [X] ++ pow Y (q * n)) (pow Y n ++ [x] ++ s) x
      exact FEq.symm (by simpa [List.append_assoc] using hc)
    have hmul : (q + 1) * (n + 1) = q * (n + 1) + (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hfin : p ++ pow Y (q * (n + 1)) ++ (pow Y (n + 1) ++ s) = p ++ pow Y ((q + 1) * (n + 1)) ++ s := by
      rw [List.append_assoc, ← List.append_assoc (pow Y (q * (n + 1))), ← pow_add, ← hmul]
      simp only [List.append_assoc]
    calc (r0 n, p ++ [X] ++ pow Y ((q + 1) * n) ++ [x] ++ s)
      _ ∼ (r0 n, (p ++ [X] ++ pow Y (q * n) ++ [x]) ++ ([X] ++ pow Y n ++ [x]) ++ s) :=
          ac_feqR (r0 n) hsplit
      _ ∼ (r0 n, (p ++ [X] ++ pow Y (q * n) ++ [x]) ++ pow Y (n + 1) ++ s) :=
          ac_subR_of_equiv (r0_equiv_neg_block n) (p ++ [X] ++ pow Y (q * n) ++ [x]) s
      _ = (r0 n, p ++ [X] ++ pow Y (q * n) ++ [x] ++ (pow Y (n + 1) ++ s)) := by simp [List.append_assoc]
      _ ∼ (r0 n, p ++ pow Y (q * (n + 1)) ++ (pow Y (n + 1) ++ s)) :=
          ms_collapse_neg_nat n q p (pow Y (n + 1) ++ s)
      _ = (r0 n, p ++ pow Y ((q + 1) * (n + 1)) ++ s) := by rw [hfin]

/-- Signed Miller-Schupp block collapse: `X y^{q*n} x ↦ y^{q*(n+1)}` for EVERY integer `q : Int`! -/
theorem ms_collapse_zpow (n : Nat) (q : Int) (p s : Word) :
    (r0 n, p ++ [X] ++ zpow y (q * Int.ofNat n) ++ [x] ++ s) ∼
    (r0 n, p ++ zpow y (q * Int.ofNat (n + 1)) ++ s) := by
  by_cases hq : q ≥ 0
  · have hqn : q = Int.ofNat q.toNat := by change q = (↑q.toNat : Int); omega
    rw [hqn]
    have h1 : Int.ofNat q.toNat * Int.ofNat n = Int.ofNat (q.toNat * n) := rfl
    have h2 : Int.ofNat q.toNat * Int.ofNat (n + 1) = Int.ofNat (q.toNat * (n + 1)) := rfl
    rw [h1, h2, zpow_ofNat, zpow_ofNat]
    exact ms_collapse_pos_nat n q.toNat p s
  · have hqn : q = -(Int.ofNat (-q).toNat) := by change q = -(↑(-q).toNat : Int); omega
    rw [hqn]
    have h1 : -(Int.ofNat (-q).toNat) * Int.ofNat n = -(Int.ofNat ((-q).toNat * n)) := by
      rw [Int.neg_mul]; rfl
    have h2 : -(Int.ofNat (-q).toNat) * Int.ofNat (n + 1) = -(Int.ofNat ((-q).toNat * (n + 1))) := by
      rw [Int.neg_mul]; rfl
    rw [h1, h2, zpow_neg_ofNat, zpow_neg_ofNat]
    exact ms_collapse_neg_nat n (-q).toNat p s

-- ============================================================================
-- 6. FAMILY 29: 5-Parameter Arbitrary-Height Nested Powers (UNBOUNDED h >= 0!)
-- ============================================================================

def nestedWord (n h : Nat) (a b : Int) : Word :=
  pow X (h + 1) ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++ zpow y b

theorem family_29_nested_untwisted (n : Nat) :
    ∀ (h : Nat) (a b : Int), (r0 n, nestedWord n h a b) ∼ ([x], [y])
  | 0, a, b => by
    have hfeq : nestedWord n 0 a b ≈ᶠ [X] ++ zpow y (a + b) := by
      have ha1 : a * (Int.ofNat n) ^ 0 = a := by simp
      simp only [nestedWord, pow, ha1, List.nil_append, List.append_assoc]
      exact feq_app_left [X] (feq_zpow_add y a b)
    exact ACReach.trans (ac_feqR (r0 n) hfeq) (ms_one_stable_triv n (a + b))
  | h + 1, a, b => by
    have hpow : a * (Int.ofNat n) ^ (h + 1) = (a * (Int.ofNat n) ^ h) * Int.ofNat n := by
      rw [Int.pow_succ, Int.mul_assoc]
    have hpow2 : (a * (Int.ofNat n) ^ h) * Int.ofNat (n + 1) =
        (a * Int.ofNat (n + 1)) * (Int.ofNat n) ^ h := by
      rw [Int.mul_right_comm]
    have hrew : nestedWord n (h + 1) a b =
        pow X (h + 1) ++ [X] ++ zpow y ((a * (Int.ofNat n) ^ h) * Int.ofNat n) ++ [x] ++
          (pow x h ++ zpow y b) := by
      unfold nestedWord
      rw [pow_succ_right X (h + 1), hpow]
      have hpx : pow x (h + 1) = [x] ++ pow x h := rfl
      rw [hpx]; simp [List.append_assoc]
    calc (r0 n, nestedWord n (h + 1) a b)
      _ = (r0 n, pow X (h + 1) ++ [X] ++ zpow y ((a * (Int.ofNat n) ^ h) * Int.ofNat n) ++ [x] ++
            (pow x h ++ zpow y b)) := by rw [hrew]
      _ ∼ (r0 n, pow X (h + 1) ++ zpow y ((a * (Int.ofNat n) ^ h) * Int.ofNat (n + 1)) ++
            (pow x h ++ zpow y b)) :=
          ms_collapse_zpow n (a * (Int.ofNat n) ^ h) (pow X (h + 1)) (pow x h ++ zpow y b)
      _ = (r0 n, nestedWord n h (a * Int.ofNat (n + 1)) b) := by
          simp only [nestedWord, hpow2, List.append_assoc]
      _ ∼ ([x], [y]) := family_29_nested_untwisted n h (a * Int.ofNat (n + 1)) b

/-- **FAMILY 29 (5-Parameter Unbounded-Height Nested Powers — ALL n, h : Nat, ALL a, b, k : Int):**
    `MS(n, tau_{-k}(X^{h+1} y^{a * n^h} x^h y^b)) ~_AC <x, y>`. -/
theorem family_29_nested_powers_all (n h : Nat) (a b k : Int) :
    (r0 n, applyHom (tauMap (-k)) (nestedWord n h a b)) ∼ ([x], [y]) :=
  tau_transport n (-k) (nestedWord n h a b) (family_29_nested_untwisted n h a b)

-- ============================================================================
-- 7. FAMILY 31: Dual Arbitrary-Quotient Slides (ALL n : Nat, ALL q, c, k : Int)
-- ============================================================================

/-- **FAMILY 31A (Left Slide — ALL n : Nat, ALL q, c, k : Int):**
    `MS(n, tau_{-k}(X^2 y^{q*n} x y^c)) ~_AC <x, y>`. -/
theorem family_31A_slide_all (n : Nat) (q c k : Int) :
    (r0 n, applyHom (tauMap (-k)) ([X, X] ++ zpow y (q * Int.ofNat n) ++ [x] ++ zpow y c)) ∼ ([x], [y]) := by
  have heq : [X, X] ++ zpow y (q * Int.ofNat n) ++ [x] ++ zpow y c = nestedWord n 1 q c := by
    unfold nestedWord
    rw [Int.pow_one]
    simp [pow]
  rw [heq]
  exact family_29_nested_powers_all n 1 q c k

/-- Reverse-direction block collapse: `x y^{q*(n+1)} X ↦ y^{q*n}` for all `q : Int`. -/
theorem ms_collapse_rev_zpow (n : Nat) (q : Int) (p s : Word) :
    (r0 n, p ++ [x] ++ zpow y (q * Int.ofNat (n + 1)) ++ [X] ++ s) ∼
    (r0 n, p ++ zpow y (q * Int.ofNat n) ++ s) := by
  have h1 : (r0 n, p ++ [x] ++ zpow y (q * Int.ofNat (n + 1)) ++ [X] ++ s) ∼
            (r0 n, p ++ [x] ++ ([X] ++ zpow y (q * Int.ofNat n) ++ [x]) ++ [X] ++ s) := by
    have h0 := ACReach.symm (ms_collapse_zpow n q (p ++ [x]) ([X] ++ s))
    simpa [List.append_assoc] using h0
  have hfeq : p ++ [x] ++ ([X] ++ zpow y (q * Int.ofNat n) ++ [x]) ++ [X] ++ s ≈ᶠ
      p ++ zpow y (q * Int.ofNat n) ++ s := by
    calc p ++ [x] ++ ([X] ++ zpow y (q * Int.ofNat n) ++ [x]) ++ [X] ++ s
      _ = p ++ [x, X] ++ (zpow y (q * Int.ofNat n) ++ [x, X] ++ s) := by simp [List.append_assoc]
      _ ≈ᶠ p ++ (zpow y (q * Int.ofNat n) ++ [x, X] ++ s) := feq_cancel_mid p _ x
      _ = (p ++ zpow y (q * Int.ofNat n)) ++ [x, X] ++ s := by simp [List.append_assoc]
      _ ≈ᶠ (p ++ zpow y (q * Int.ofNat n)) ++ s := feq_cancel_mid _ s x
  exact ACReach.trans h1 (ac_feqR (r0 n) hfeq)

/-- **FAMILY 31B (Right Slide — ALL n : Nat, ALL q, c, k : Int):**
    `MS(n, tau_{-k}(X^2 y^c x y^{q*(n+1)})) ~_AC <x, y>`. -/
theorem family_31B_slide_all (n : Nat) (q c k : Int) :
    (r0 n, applyHom (tauMap (-k)) ([X, X] ++ zpow y c ++ [x] ++ zpow y (q * Int.ofNat (n + 1)))) ∼ ([x], [y]) := by
  apply tau_transport n (-k)
  have hfeq : [X] ++ zpow y c ++ zpow y (q * Int.ofNat n) ≈ᶠ [X] ++ zpow y (c + q * Int.ofNat n) := by
    simpa [List.append_assoc] using feq_app_left [X] (feq_zpow_add y c (q * Int.ofNat n))
  calc (r0 n, [X, X] ++ zpow y c ++ [x] ++ zpow y (q * Int.ofNat (n + 1)))
    _ = (r0 n, [X] ++ ([X] ++ zpow y c ++ [x] ++ zpow y (q * Int.ofNat (n + 1)))) := by simp [List.append_assoc]
    _ ∼ (r0 n, ([X] ++ zpow y c ++ [x] ++ zpow y (q * Int.ofNat (n + 1))) ++ [X]) := ac_rotR (r0 n) [X] _
    _ = (r0 n, ([X] ++ zpow y c) ++ [x] ++ zpow y (q * Int.ofNat (n + 1)) ++ [X] ++ []) := by simp [List.append_assoc]
    _ ∼ (r0 n, ([X] ++ zpow y c) ++ zpow y (q * Int.ofNat n) ++ []) :=
        ms_collapse_rev_zpow n q ([X] ++ zpow y c) []
    _ = (r0 n, [X] ++ zpow y c ++ zpow y (q * Int.ofNat n)) := by simp
    _ ∼ (r0 n, [X] ++ zpow y (c + q * Int.ofNat n)) := ac_feqR (r0 n) hfeq
    _ ∼ ([x], [y]) := ms_one_stable_triv n (c + q * Int.ofNat n)

-- ============================================================================
-- 8. FAMILY 30: Signed Divisor of n OR (n+1) Exponential-Peak O(2^q) Family!
-- ============================================================================

def divRel (m : Int) : Word := [X, X] ++ zpow y m ++ [x] ++ zpow y (-m)

theorem divRel_equiv_dbl_x (m : Int) (w : Word) :
    (w, divRel m) ∼ (w, [x, x] ++ inv (zpow y m ++ [x] ++ zpow y (-m))) := by
  have hinv : inv (divRel m) = (zpow y m ++ [X] ++ zpow y (-m)) ++ [x, x] := by
    have hm : -(-m) = m := by omega
    simp [divRel, inv_append, inv_zpow_eq, hm, bar, List.append_assoc]
  have hinv2 : inv (zpow y m ++ [x] ++ zpow y (-m)) = zpow y m ++ [X] ++ zpow y (-m) := by
    have hm : -(-m) = m := by omega
    simp [inv_append, inv_zpow_eq, hm, bar, List.append_assoc]
  calc (w, divRel m)
    _ ∼ (w, inv (divRel m)) := ac_invR w (divRel m)
    _ = (w, (zpow y m ++ [X] ++ zpow y (-m)) ++ [x, x]) := by rw [hinv]
    _ ∼ (w, [x, x] ++ (zpow y m ++ [X] ++ zpow y (-m))) := ac_rotR w _ [x, x]
    _ = (w, [x, x] ++ inv (zpow y m ++ [x] ++ zpow y (-m))) := by rw [hinv2]

theorem divRel_double_pow_x (m : Int) :
    ∀ (t : Nat) (p s : Word),
      (p ++ zpow y m ++ pow x t ++ zpow y (-m) ++ s, divRel m) ∼
      (p ++ pow x (2 * t) ++ s, divRel m)
  | 0, p, s => by
    have h : p ++ zpow y m ++ [] ++ zpow y (-m) ++ s ≈ᶠ p ++ [] ++ s := by
      have hz : zpow y m ++ zpow y (-m) ≈ᶠ [] := by
        have hm0 : m + -m = 0 := by omega
        calc zpow y m ++ zpow y (-m)
          _ ≈ᶠ zpow y (m + -m) := feq_zpow_add y m (-m)
          _ = zpow y 0 := by rw [hm0]
          _ = [] := rfl
      calc p ++ zpow y m ++ [] ++ zpow y (-m) ++ s
        _ = p ++ (zpow y m ++ zpow y (-m)) ++ s := by simp [List.append_assoc]
        _ ≈ᶠ p ++ [] ++ s := feq_app_right s (feq_app_left p hz)
    simpa [pow] using ac_feqL h (divRel m)
  | t + 1, p, s => by
    have hz : zpow y (-m) ++ zpow y m ≈ᶠ [] := by
      have hm0 : -m + m = 0 := by omega
      calc zpow y (-m) ++ zpow y m
        _ ≈ᶠ zpow y (-m + m) := feq_zpow_add y (-m) m
        _ = zpow y 0 := by rw [hm0]
        _ = [] := rfl
    have hsplit : p ++ zpow y m ++ pow x (t + 1) ++ zpow y (-m) ++ s ≈ᶠ
        p ++ (zpow y m ++ [x] ++ zpow y (-m)) ++ (zpow y m ++ pow x t ++ zpow y (-m) ++ s) := by
      apply FEq.symm
      calc p ++ (zpow y m ++ [x] ++ zpow y (-m)) ++ (zpow y m ++ pow x t ++ zpow y (-m) ++ s)
        _ = (p ++ zpow y m ++ [x]) ++ (zpow y (-m) ++ zpow y m) ++ (pow x t ++ zpow y (-m) ++ s) := by
            simp [List.append_assoc]
        _ ≈ᶠ (p ++ zpow y m ++ [x]) ++ [] ++ (pow x t ++ zpow y (-m) ++ s) :=
            feq_app_right _ (feq_app_left _ hz)
        _ = p ++ zpow y m ++ pow x (t + 1) ++ zpow y (-m) ++ s := by simp [pow, List.append_assoc]
    have h2t : 2 * (t + 1) = 2 + 2 * t := by omega
    have hfin : (p ++ [x, x]) ++ pow x (2 * t) ++ s = p ++ pow x (2 * (t + 1)) ++ s := by
      rw [h2t, pow_add]; simp [pow, List.append_assoc]
    calc (p ++ zpow y m ++ pow x (t + 1) ++ zpow y (-m) ++ s, divRel m)
      _ ∼ (p ++ (zpow y m ++ [x] ++ zpow y (-m)) ++ (zpow y m ++ pow x t ++ zpow y (-m) ++ s), divRel m) :=
          ac_feqL hsplit (divRel m)
      _ ∼ (p ++ [x, x] ++ (zpow y m ++ pow x t ++ zpow y (-m) ++ s), divRel m) :=
          ac_subL_of_equiv (divRel_equiv_dbl_x m) p (zpow y m ++ pow x t ++ zpow y (-m) ++ s)
      _ = ((p ++ [x, x]) ++ zpow y m ++ pow x t ++ zpow y (-m) ++ s, divRel m) := by simp [List.append_assoc]
      _ ∼ ((p ++ [x, x]) ++ pow x (2 * t) ++ s, divRel m) := divRel_double_pow_x m t (p ++ [x, x]) s
      _ = (p ++ pow x (2 * (t + 1)) ++ s, divRel m) := by rw [hfin]

/-- Exponential-peak `2^q` tower lemma: `y^{q*m} x y^{-q*m} ↦ x^{2^q}`! -/
theorem divRel_exp_tower (m : Int) :
    ∀ (q : Nat) (p s : Word),
      (p ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ s, divRel m) ∼
      (p ++ pow x (2 ^ q) ++ s, divRel m)
  | 0, p, s => by
    simp [zpow, pow]; exact ACReach.refl _
  | q + 1, p, s => by
    have hadd1 : zpow y (Int.ofNat (q + 1) * m) ≈ᶠ zpow y m ++ zpow y (Int.ofNat q * m) := by
      have hm : Int.ofNat (q + 1) * m = m + Int.ofNat q * m := by
        have hq : Int.ofNat (q + 1) = 1 + Int.ofNat q := by change (↑(q + 1) : Int) = 1 + (↑q : Int); omega
        rw [hq, Int.add_mul, Int.one_mul]
      rw [hm]; exact FEq.symm (feq_zpow_add y m (Int.ofNat q * m))
    have hadd2 : zpow y (-(Int.ofNat (q + 1) * m)) ≈ᶠ zpow y (-(Int.ofNat q * m)) ++ zpow y (-m) := by
      have hm : -(Int.ofNat (q + 1) * m) = -(Int.ofNat q * m) + (-m) := by
        have hq : Int.ofNat (q + 1) = Int.ofNat q + 1 := by change (↑(q + 1) : Int) = (↑q : Int) + 1; omega
        rw [hq, Int.add_mul, Int.one_mul]; omega
      rw [hm]; exact FEq.symm (feq_zpow_add y (-(Int.ofNat q * m)) (-m))
    have hfeq : p ++ zpow y (Int.ofNat (q + 1) * m) ++ [x] ++ zpow y (-(Int.ofNat (q + 1) * m)) ++ s ≈ᶠ
        (p ++ zpow y m) ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ (zpow y (-m) ++ s) := by
      have h1 := FEq.app (feq_app_left p hadd1) (feq_app_left [x] (feq_app_right s hadd2))
      simpa [List.append_assoc] using h1
    have h2p : 2 * 2 ^ q = 2 ^ (q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    calc (p ++ zpow y (Int.ofNat (q + 1) * m) ++ [x] ++ zpow y (-(Int.ofNat (q + 1) * m)) ++ s, divRel m)
      _ ∼ ((p ++ zpow y m) ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ (zpow y (-m) ++ s), divRel m) :=
          ac_feqL hfeq (divRel m)
      _ ∼ ((p ++ zpow y m) ++ pow x (2 ^ q) ++ (zpow y (-m) ++ s), divRel m) :=
          divRel_exp_tower m q (p ++ zpow y m) (zpow y (-m) ++ s)
      _ = (p ++ zpow y m ++ pow x (2 ^ q) ++ zpow y (-m) ++ s, divRel m) := by simp [List.append_assoc]
      _ ∼ (p ++ pow x (2 * 2 ^ q) ++ s, divRel m) := divRel_double_pow_x m (2 ^ q) p s
      _ = (p ++ pow x (2 ^ (q + 1)) ++ s, divRel m) := by rw [h2p]

/-- Finish `([Y] ++ zpow x e, divRel m) ~ ([x], [y])` by substituting `y = x^e` into `divRel m`! -/
theorem divRel_finish (e m : Int) :
    ([Y] ++ zpow x e, divRel m) ∼ ([x], [y]) := by
  have hr_y : ∀ w, ([Y] ++ zpow x e, w) ∼ (zpow x e ++ inv [y], w) := by
    intro w
    calc ([Y] ++ zpow x e, w)
      _ ∼ (zpow x e ++ [Y], w) := ac_rotL [Y] (zpow x e) w
      _ = (zpow x e ++ inv [y], w) := rfl
  have hr_Y : ∀ w, ([Y] ++ zpow x e, w) ∼ (zpow x (-e) ++ inv [Y], w) := by
    intro w
    calc ([Y] ++ zpow x e, w)
      _ ∼ (inv ([Y] ++ zpow x e), w) := ACReach.invL _ w
      _ = (zpow x (-e) ++ [y], w) := by rw [inv_append, inv_zpow_eq]; rfl
      _ = (zpow x (-e) ++ inv [Y], w) := rfl
  have sub_pow_y : ∀ (t : Nat) (p s : Word),
      ([Y] ++ zpow x e, p ++ pow y t ++ s) ∼ ([Y] ++ zpow x e, p ++ zpow x (Int.ofNat t * e) ++ s) := by
    intro t
    induction t with
    | zero => intro p s; simp [pow, zpow]; exact ACReach.refl _
    | succ k ih =>
      intro p s
      have hmul : Int.ofNat (k + 1) * e = e + Int.ofNat k * e := by
        have hk : Int.ofNat (k + 1) = 1 + Int.ofNat k := by change (↑(k + 1) : Int) = 1 + (↑k : Int); omega
        rw [hk, Int.add_mul, Int.one_mul]
      calc ([Y] ++ zpow x e, p ++ pow y (k + 1) ++ s)
        _ = ([Y] ++ zpow x e, p ++ [y] ++ (pow y k ++ s)) := by simp [pow, List.append_assoc]
        _ ∼ ([Y] ++ zpow x e, p ++ zpow x e ++ (pow y k ++ s)) := ac_subR_of_equiv hr_y p (pow y k ++ s)
        _ = ([Y] ++ zpow x e, (p ++ zpow x e) ++ pow y k ++ s) := by simp [List.append_assoc]
        _ ∼ ([Y] ++ zpow x e, (p ++ zpow x e) ++ zpow x (Int.ofNat k * e) ++ s) := ih (p ++ zpow x e) s
        _ ∼ ([Y] ++ zpow x e, p ++ zpow x (e + Int.ofNat k * e) ++ s) :=
            ac_feqR _ (by simpa [List.append_assoc] using feq_app_right s (feq_app_left p (feq_zpow_add x e (Int.ofNat k * e))))
        _ = ([Y] ++ zpow x e, p ++ zpow x (Int.ofNat (k + 1) * e) ++ s) := by rw [hmul]
  have sub_pow_Y : ∀ (t : Nat) (p s : Word),
      ([Y] ++ zpow x e, p ++ pow Y t ++ s) ∼ ([Y] ++ zpow x e, p ++ zpow x (-(Int.ofNat t * e)) ++ s) := by
    intro t
    induction t with
    | zero => intro p s; simp [pow, zpow]; exact ACReach.refl _
    | succ k ih =>
      intro p s
      have hmul : -(Int.ofNat (k + 1) * e) = -e + -(Int.ofNat k * e) := by
        have hk : Int.ofNat (k + 1) = 1 + Int.ofNat k := by change (↑(k + 1) : Int) = 1 + (↑k : Int); omega
        rw [hk, Int.add_mul, Int.one_mul]; omega
      calc ([Y] ++ zpow x e, p ++ pow Y (k + 1) ++ s)
        _ = ([Y] ++ zpow x e, p ++ [Y] ++ (pow Y k ++ s)) := by simp [pow, List.append_assoc]
        _ ∼ ([Y] ++ zpow x e, p ++ zpow x (-e) ++ (pow Y k ++ s)) := ac_subR_of_equiv hr_Y p (pow Y k ++ s)
        _ = ([Y] ++ zpow x e, (p ++ zpow x (-e)) ++ pow Y k ++ s) := by simp [List.append_assoc]
        _ ∼ ([Y] ++ zpow x e, (p ++ zpow x (-e)) ++ zpow x (-(Int.ofNat k * e)) ++ s) := ih (p ++ zpow x (-e)) s
        _ ∼ ([Y] ++ zpow x e, p ++ zpow x (-e + -(Int.ofNat k * e)) ++ s) :=
            ac_feqR _ (by simpa [List.append_assoc] using feq_app_right s (feq_app_left p (feq_zpow_add x (-e) (-(Int.ofNat k * e)))))
        _ = ([Y] ++ zpow x e, p ++ zpow x (-(Int.ofNat (k + 1) * e)) ++ s) := by rw [hmul]
  have sub_zpow_y : ∀ (z : Int) (p s : Word),
      ([Y] ++ zpow x e, p ++ zpow y z ++ s) ∼ ([Y] ++ zpow x e, p ++ zpow x (z * e) ++ s) := by
    intro z p s
    by_cases hz : z ≥ 0
    · have hzn : z = Int.ofNat z.toNat := by change z = (↑z.toNat : Int); omega
      rw [hzn, zpow_ofNat]; exact sub_pow_y z.toNat p s
    · have hzn : z = -(Int.ofNat (-z).toNat) := by change z = -(↑(-z).toNat : Int); omega
      rw [hzn, zpow_neg_ofNat]
      have hmul : -(Int.ofNat (-z).toNat) * e = -(Int.ofNat (-z).toNat * e) := Int.neg_mul _ _
      rw [hmul]; exact sub_pow_Y (-z).toNat p s
  have hcol : [X, X] ++ zpow x (m * e) ++ [x] ++ zpow x ((-m) * e) ≈ᶠ [X] := by
    have h1 : zpow x (m * e) ++ [x] ++ zpow x ((-m) * e) ≈ᶠ zpow x 1 := by
      have hm1 : [x] = zpow x 1 := rfl
      have hsum : m * e + 1 + (-m) * e = 1 := by rw [Int.neg_mul]; omega
      calc zpow x (m * e) ++ [x] ++ zpow x ((-m) * e)
        _ = zpow x (m * e) ++ zpow x 1 ++ zpow x ((-m) * e) := by rw [hm1]
        _ ≈ᶠ zpow x (m * e + 1) ++ zpow x ((-m) * e) := feq_app_right _ (feq_zpow_add x _ _)
        _ ≈ᶠ zpow x (m * e + 1 + (-m) * e) := feq_zpow_add x _ _
        _ = zpow x 1 := by rw [hsum]
    calc [X, X] ++ zpow x (m * e) ++ [x] ++ zpow x ((-m) * e)
      _ = [X, X] ++ (zpow x (m * e) ++ [x] ++ zpow x ((-m) * e)) := by simp [List.append_assoc]
      _ ≈ᶠ [X, X] ++ [x] := feq_app_left [X, X] h1
      _ = [X] ++ [X, x] ++ [] := by simp
      _ ≈ᶠ [X] ++ [] := feq_cancel_mid_bar [X] [] x
      _ = [X] := by simp
  calc ([Y] ++ zpow x e, divRel m)
    _ = ([Y] ++ zpow x e, [X, X] ++ zpow y m ++ ([x] ++ zpow y (-m))) := by simp [divRel, List.append_assoc]
    _ ∼ ([Y] ++ zpow x e, [X, X] ++ zpow x (m * e) ++ ([x] ++ zpow y (-m))) :=
        sub_zpow_y m [X, X] ([x] ++ zpow y (-m))
    _ = ([Y] ++ zpow x e, ([X, X] ++ zpow x (m * e) ++ [x]) ++ zpow y (-m) ++ []) := by simp [List.append_assoc]
    _ ∼ ([Y] ++ zpow x e, ([X, X] ++ zpow x (m * e) ++ [x]) ++ zpow x ((-m) * e) ++ []) :=
        sub_zpow_y (-m) ([X, X] ++ zpow x (m * e) ++ [x]) []
    _ = ([Y] ++ zpow x e, [X, X] ++ zpow x (m * e) ++ [x] ++ zpow x ((-m) * e)) := by simp [List.append_assoc]
    _ ∼ ([Y] ++ zpow x e, [X]) := ac_feqR _ hcol
    _ ∼ ([Y] ++ zpow x e, inv [X]) := ac_invR _ [X]
    _ = ([Y] ++ zpow x e, [x]) := rfl
    _ ∼ ([Y], [x]) := ac_strip_zpow_right x [Y] e
    _ ∼ (inv [Y], [x]) := ACReach.invL [Y] [x]
    _ = ([y], [x]) := rfl
    _ ∼ ([x], [y]) := ACReach.swap [y] [x]

/-- Helper: `MS(n, divRel m)` is AC-trivial whenever `n = q * m` (`q : Nat`). -/
theorem family_30_div_n_pos (n q : Nat) (m : Int) (h : Int.ofNat n = Int.ofNat q * m) :
    (r0 n, divRel m) ∼ ([x], [y]) := by
  have hr0 : r0 n ≈ᶠ [X] ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ [Y] := by
    have hnp1 : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    have hz1 : pow y n = zpow y (Int.ofNat n) := (zpow_ofNat y n).symm
    have hz2 : pow Y n = zpow y (-(Int.ofNat n)) := (zpow_neg_ofNat y n).symm
    apply feq_of_eq
    rw [r0, hnp1, hz1, hz2, h]
    simp [List.append_assoc]
  have h2q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (r0 n, divRel m)
    _ ∼ ([X] ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ [Y], divRel m) :=
        ac_feqL hr0 (divRel m)
    _ ∼ ([X] ++ pow x (2 ^ q) ++ [Y], divRel m) := divRel_exp_tower m q [X] [Y]
    _ ∼ (zpow x (Int.ofNat (2 ^ q - 1)) ++ [Y], divRel m) := ac_feqL (by
        have hp : pow x (2 ^ q) = [x] ++ pow x (2 ^ q - 1) := by
          have hk : 2 ^ q = (2 ^ q - 1) + 1 := by omega
          conv => lhs; rw [hk]
          rfl
        calc [X] ++ pow x (2 ^ q) ++ [Y]
          _ = [] ++ [X, x] ++ (pow x (2 ^ q - 1) ++ [Y]) := by rw [hp]; simp
          _ ≈ᶠ [] ++ (pow x (2 ^ q - 1) ++ [Y]) := feq_cancel_mid_bar [] _ x
          _ = zpow x (Int.ofNat (2 ^ q - 1)) ++ [Y] := by rw [zpow_ofNat]; simp) (divRel m)
    _ ∼ ([Y] ++ zpow x (Int.ofNat (2 ^ q - 1)), divRel m) := ac_rotL _ [Y] (divRel m)
    _ ∼ ([x], [y]) := divRel_finish (Int.ofNat (2 ^ q - 1)) m

/-- Helper: `MS(n, divRel m)` is AC-trivial whenever `n + 1 = q * m` (`q : Nat`). -/
theorem family_30_div_np1_pos (n q : Nat) (m : Int) (h : Int.ofNat (n + 1) = Int.ofNat q * m) :
    (r0 n, divRel m) ∼ ([x], [y]) := by
  have hr0 : r0 n ≈ᶠ [X, Y] ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ [] := by
    have hyn : pow y n ≈ᶠ [Y] ++ pow y (n + 1) := by
      calc pow y n
        _ = [] ++ pow y n := by simp
        _ ≈ᶠ [Y, y] ++ pow y n := FEq.symm (feq_app_right (pow y n) (feq_cancel_left y))
        _ = [Y] ++ pow y (n + 1) := by rfl
    have hz1 : pow y (n + 1) = zpow y (Int.ofNat (n + 1)) := (zpow_ofNat y (n + 1)).symm
    have hz2 : pow Y (n + 1) = zpow y (-(Int.ofNat (n + 1))) := (zpow_neg_ofNat y (n + 1)).symm
    calc r0 n
      _ = [X] ++ pow y n ++ ([x] ++ pow Y (n + 1)) := by simp [r0, List.append_assoc]
      _ ≈ᶠ [X] ++ ([Y] ++ pow y (n + 1)) ++ ([x] ++ pow Y (n + 1)) :=
          feq_app_right _ (feq_app_left [X] hyn)
      _ = [X, Y] ++ zpow y (Int.ofNat (n + 1)) ++ [x] ++ zpow y (-(Int.ofNat (n + 1))) ++ [] := by
          rw [hz1, hz2]; simp [List.append_assoc]
      _ = [X, Y] ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ [] := by rw [h]
  have h2q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (r0 n, divRel m)
    _ ∼ ([X, Y] ++ zpow y (Int.ofNat q * m) ++ [x] ++ zpow y (-(Int.ofNat q * m)) ++ [], divRel m) :=
        ac_feqL hr0 (divRel m)
    _ ∼ ([X, Y] ++ pow x (2 ^ q) ++ [], divRel m) := divRel_exp_tower m q [X, Y] []
    _ = ([X] ++ ([Y] ++ pow x (2 ^ q)), divRel m) := by simp
    _ ∼ (([Y] ++ pow x (2 ^ q)) ++ [X], divRel m) := ac_rotL [X] _ (divRel m)
    _ ∼ ([Y] ++ zpow x (Int.ofNat (2 ^ q - 1)), divRel m) := ac_feqL (by
        have hp : pow x (2 ^ q) = pow x (2 ^ q - 1) ++ [x] := by
          have hk : 2 ^ q = (2 ^ q - 1) + 1 := by omega
          conv => lhs; rw [hk]
          exact pow_succ_right x (2 ^ q - 1)
        calc ([Y] ++ pow x (2 ^ q)) ++ [X]
          _ = ([Y] ++ pow x (2 ^ q - 1)) ++ [x, X] ++ [] := by rw [hp]; simp [List.append_assoc]
          _ ≈ᶠ ([Y] ++ pow x (2 ^ q - 1)) ++ [] := feq_cancel_mid _ [] x
          _ = [Y] ++ zpow x (Int.ofNat (2 ^ q - 1)) := by rw [zpow_ofNat]; simp) (divRel m)
    _ ∼ ([x], [y]) := divRel_finish (Int.ofNat (2 ^ q - 1)) m

theorem applyHom_sigma_divRel (m : Int) :
    applyHom sigmaMap (divRel m) = divRel (-m) := by
  have hm : -(-m) = m := by omega
  simp [divRel, applyHom_append, applyHom_sigma_zpow, sigmaMap, hm, List.append_assoc]

theorem applyHom_tau_divRel (k m : Int) :
    applyHom (tauMap (-k)) (divRel m) ≈ᶠ [X] ++ zpow y k ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m) := by
  have hk : -(-k) = k := by omega
  have h1 : applyHom (tauMap (-k)) (divRel m) =
      [X] ++ zpow y k ++ [X] ++ (zpow y k ++ zpow y m ++ zpow y (-k)) ++ ([x] ++ zpow y (-m)) := by
    simp [divRel, applyHom_append, applyHom_tau_zpow, tauMap, hk, List.append_assoc]
  have hcc : zpow y k ++ zpow y m ++ zpow y (-k) ≈ᶠ zpow y m := by
    have h := feq_zpow_conj_cancel y (-k) m
    simpa [hk] using h
  calc applyHom (tauMap (-k)) (divRel m)
    _ = [X] ++ zpow y k ++ [X] ++ (zpow y k ++ zpow y m ++ zpow y (-k)) ++ ([x] ++ zpow y (-m)) := h1
    _ ≈ᶠ [X] ++ zpow y k ++ [X] ++ zpow y m ++ ([x] ++ zpow y (-m)) :=
        feq_app_right _ (feq_app_left ([X] ++ zpow y k ++ [X]) hcc)
    _ = [X] ++ zpow y k ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m) := by simp [List.append_assoc]

/-- **FAMILY 30 (Signed Divisor of n OR n+1 — ALL n : Nat, ALL m, k : Int):**
    Whenever `|m|` divides `n` OR `|m|` divides `n + 1` (either sign of `m`!),
    `MS(n, X y^k X y^m x y^{-m}) ~_AC <x, y>`! -/
theorem family_30_divisor_all (n : Nat) (m k : Int)
    (hdiv : (∃ q : Nat, Int.ofNat n = Int.ofNat q * m) ∨
            (∃ q : Nat, Int.ofNat n = Int.ofNat q * (-m)) ∨
            (∃ q : Nat, Int.ofNat (n + 1) = Int.ofNat q * m) ∨
            (∃ q : Nat, Int.ofNat (n + 1) = Int.ofNat q * (-m))) :
    (r0 n, [X] ++ zpow y k ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m)) ∼ ([x], [y]) := by
  have hbase : (r0 n, divRel m) ∼ ([x], [y]) := by
    rcases hdiv with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · exact family_30_div_n_pos n q m hq
    · have h1 := sigma_preserves_ms_triv n (divRel (-m)) (family_30_div_n_pos n q (-m) hq)
      have hm : -(-m) = m := by omega
      rw [applyHom_sigma_divRel, hm] at h1; exact h1
    · exact family_30_div_np1_pos n q m hq
    · have h1 := sigma_preserves_ms_triv n (divRel (-m)) (family_30_div_np1_pos n q (-m) hq)
      have hm : -(-m) = m := by omega
      rw [applyHom_sigma_divRel, hm] at h1; exact h1
  have ht := tau_transport n (-k) (divRel m) hbase
  exact ACReach.trans (ac_feqR (r0 n) (FEq.symm (applyHom_tau_divRel k m))) ht

-- ============================================================================
-- 9. TWO-WAY ARBITRARY-HEIGHT TOWER COLLAPSE & FAMILIES 32–35
-- ============================================================================

/-- Downward arbitrary-height tower collapse: `X^h y^{a * n^h} x^h ↦ y^{a * (n+1)^h}`. -/
theorem ms_collapse_tower_down (n : Nat) :
    ∀ (h : Nat) (a : Int) (p s : Word),
      (r0 n, p ++ pow X h ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++ s) ∼
      (r0 n, p ++ zpow y (a * (Int.ofNat (n + 1)) ^ h) ++ s)
  | 0, a, p, s => by
    simp only [pow_zero, Int.pow_zero, Int.mul_one, List.append_nil]
    exact ACReach.refl _
  | h + 1, a, p, s => by
    have hp1 : a * (Int.ofNat n) ^ (h + 1) = (a * (Int.ofNat n) ^ h) * Int.ofNat n := by
      rw [Int.pow_succ, Int.mul_assoc]
    have hp2 : (a * (Int.ofNat n) ^ h) * Int.ofNat (n + 1) =
        (a * Int.ofNat (n + 1)) * (Int.ofNat n) ^ h := by
      rw [Int.mul_right_comm]
    have hp3 : (a * Int.ofNat (n + 1)) * (Int.ofNat (n + 1)) ^ h =
        a * (Int.ofNat (n + 1)) ^ (h + 1) := by
      rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm (Int.ofNat (n + 1)) ((Int.ofNat (n + 1)) ^ h)]
    have hrew : p ++ pow X (h + 1) ++ zpow y (a * (Int.ofNat n) ^ (h + 1)) ++ pow x (h + 1) ++ s =
        (p ++ pow X h) ++ [X] ++ zpow y ((a * (Int.ofNat n) ^ h) * Int.ofNat n) ++ [x] ++ (pow x h ++ s) := by
      rw [pow_succ_right X h, hp1]
      have hpx : pow x (h + 1) = [x] ++ pow x h := rfl
      rw [hpx]; simp [List.append_assoc]
    calc (r0 n, p ++ pow X (h + 1) ++ zpow y (a * (Int.ofNat n) ^ (h + 1)) ++ pow x (h + 1) ++ s)
      _ = (r0 n, (p ++ pow X h) ++ [X] ++ zpow y ((a * (Int.ofNat n) ^ h) * Int.ofNat n) ++ [x] ++ (pow x h ++ s)) := by
          rw [hrew]
      _ ∼ (r0 n, (p ++ pow X h) ++ zpow y ((a * (Int.ofNat n) ^ h) * Int.ofNat (n + 1)) ++ (pow x h ++ s)) :=
          ms_collapse_zpow n (a * (Int.ofNat n) ^ h) (p ++ pow X h) (pow x h ++ s)
      _ = (r0 n, p ++ pow X h ++ zpow y ((a * Int.ofNat (n + 1)) * (Int.ofNat n) ^ h) ++ pow x h ++ s) := by
          rw [hp2]; simp [List.append_assoc]
      _ ∼ (r0 n, p ++ zpow y ((a * Int.ofNat (n + 1)) * (Int.ofNat (n + 1)) ^ h) ++ s) :=
          ms_collapse_tower_down n h (a * Int.ofNat (n + 1)) p s
      _ = (r0 n, p ++ zpow y (a * (Int.ofNat (n + 1)) ^ (h + 1)) ++ s) := by rw [hp3]

/-- Reverse signed single-step collapse: `x y^{q * (n+1)} X ↦ y^{q * n}`. -/
theorem ms_collapse_zpow_up (n : Nat) (q : Int) (p s : Word) :
    (r0 n, p ++ [x] ++ zpow y (q * Int.ofNat (n + 1)) ++ [X] ++ s) ∼
    (r0 n, p ++ zpow y (q * Int.ofNat n) ++ s) := by
  have hstep := ms_collapse_zpow n q (p ++ [x]) ([X] ++ s)
  have h1 : (p ++ [x]) ++ [X] ++ zpow y (q * Int.ofNat n) ++ [x] ++ ([X] ++ s) ≈ᶠ
      p ++ zpow y (q * Int.ofNat n) ++ s := by
    have hc1 := feq_cancel_mid p (zpow y (q * Int.ofNat n) ++ [x, X] ++ s) x
    have hc2 := feq_cancel_mid (p ++ zpow y (q * Int.ofNat n)) s x
    exact FEq.trans (by simpa [List.append_assoc] using hc1) (by simpa [List.append_assoc] using hc2)
  have h2 : (p ++ [x]) ++ zpow y (q * Int.ofNat (n + 1)) ++ ([X] ++ s) =
      p ++ [x] ++ zpow y (q * Int.ofNat (n + 1)) ++ [X] ++ s := by
    simp [List.append_assoc]
  rw [h2] at hstep
  exact ACReach.trans (ACReach.symm hstep) (ac_feqR (r0 n) h1)

/-- Upward arbitrary-height tower collapse: `x^h y^{a * (n+1)^h} X^h ↦ y^{a * n^h}`. -/
theorem ms_collapse_tower_up (n : Nat) :
    ∀ (h : Nat) (a : Int) (p s : Word),
      (r0 n, p ++ pow x h ++ zpow y (a * (Int.ofNat (n + 1)) ^ h) ++ pow X h ++ s) ∼
      (r0 n, p ++ zpow y (a * (Int.ofNat n) ^ h) ++ s)
  | 0, a, p, s => by
    simp only [pow_zero, Int.pow_zero, Int.mul_one, List.append_nil]
    exact ACReach.refl _
  | h + 1, a, p, s => by
    have hp1 : a * (Int.ofNat (n + 1)) ^ (h + 1) = (a * (Int.ofNat (n + 1)) ^ h) * Int.ofNat (n + 1) := by
      rw [Int.pow_succ, Int.mul_assoc]
    have hp2 : (a * (Int.ofNat (n + 1)) ^ h) * Int.ofNat n =
        (a * Int.ofNat n) * (Int.ofNat (n + 1)) ^ h := by
      rw [Int.mul_right_comm]
    have hp3 : (a * Int.ofNat n) * (Int.ofNat n) ^ h = a * (Int.ofNat n) ^ (h + 1) := by
      rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm (Int.ofNat n) ((Int.ofNat n) ^ h)]
    have hrew : p ++ pow x (h + 1) ++ zpow y (a * (Int.ofNat (n + 1)) ^ (h + 1)) ++ pow X (h + 1) ++ s =
        (p ++ pow x h) ++ [x] ++ zpow y ((a * (Int.ofNat (n + 1)) ^ h) * Int.ofNat (n + 1)) ++ [X] ++ (pow X h ++ s) := by
      rw [pow_succ_right x h, hp1]
      have hpX : pow X (h + 1) = [X] ++ pow X h := rfl
      rw [hpX]; simp [List.append_assoc]
    calc (r0 n, p ++ pow x (h + 1) ++ zpow y (a * (Int.ofNat (n + 1)) ^ (h + 1)) ++ pow X (h + 1) ++ s)
      _ = (r0 n, (p ++ pow x h) ++ [x] ++ zpow y ((a * (Int.ofNat (n + 1)) ^ h) * Int.ofNat (n + 1)) ++ [X] ++ (pow X h ++ s)) := by
          rw [hrew]
      _ ∼ (r0 n, (p ++ pow x h) ++ zpow y ((a * (Int.ofNat (n + 1)) ^ h) * Int.ofNat n) ++ (pow X h ++ s)) :=
          ms_collapse_zpow_up n (a * (Int.ofNat (n + 1)) ^ h) (p ++ pow x h) (pow X h ++ s)
      _ = (r0 n, p ++ pow x h ++ zpow y ((a * Int.ofNat n) * (Int.ofNat (n + 1)) ^ h) ++ pow X h ++ s) := by
          rw [hp2]; simp [List.append_assoc]
      _ ∼ (r0 n, p ++ zpow y ((a * Int.ofNat n) * (Int.ofNat n) ^ h) ++ s) :=
          ms_collapse_tower_up n h (a * Int.ofNat n) p s
      _ = (r0 n, p ++ zpow y (a * (Int.ofNat n) ^ (h + 1)) ++ s) := by rw [hp3]

/-- Helper: `MS(n, y^L X y^R) ~_AC <x, y>` for ANY `L, R : Int`. -/
theorem ms_yLyR_one_stable_triv (n : Nat) (L R : Int) :
    (r0 n, zpow y L ++ [X] ++ zpow y R) ∼ ([x], [y]) := by
  calc (r0 n, zpow y L ++ [X] ++ zpow y R)
    _ = (r0 n, zpow y L ++ ([X] ++ zpow y R)) := by simp
    _ ∼ (r0 n, ([X] ++ zpow y R) ++ zpow y L) := ac_rotR (r0 n) (zpow y L) ([X] ++ zpow y R)
    _ = (r0 n, [X] ++ (zpow y R ++ zpow y L)) := by simp
    _ ∼ (r0 n, [X] ++ zpow y (R + L)) := ac_feqR (r0 n) (feq_app_left [X] (feq_zpow_add y R L))
    _ ∼ ([x], [y]) := ms_one_stable_triv n (R + L)

/-- **FAMILY 32 (6-Parameter Arbitrary-Height Commutator Tower — ALL n, h : Nat, ALL a, b, c, k : Int):**
    `MS(n, tau_{-k}(y^c [X^h, y^{a * n^h}] X y^b)) ~_AC <x, y>`. -/
theorem family_32_commutator_tower_all (n h : Nat) (a b c k : Int) :
    (r0 n, applyHom (tauMap (-k))
      (zpow y c ++ pow X h ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++
       zpow y (-(a * (Int.ofNat n) ^ h)) ++ [X] ++ zpow y b)) ∼ ([x], [y]) := by
  apply tau_transport n (-k)
  let e1 : Int := a * (Int.ofNat (n + 1)) ^ h
  let e0 : Int := -(a * (Int.ofNat n) ^ h)
  have h1 := ms_collapse_tower_down n h a (zpow y c) (zpow y e0 ++ [X] ++ zpow y b)
  have hfeq : zpow y c ++ zpow y e1 ++ (zpow y e0 ++ [X] ++ zpow y b) ≈ᶠ
      zpow y (c + e1 + e0) ++ [X] ++ zpow y b := by
    calc zpow y c ++ zpow y e1 ++ (zpow y e0 ++ [X] ++ zpow y b)
      _ = ((zpow y c ++ zpow y e1) ++ zpow y e0) ++ ([X] ++ zpow y b) := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y (c + e1) ++ zpow y e0) ++ ([X] ++ zpow y b) :=
          feq_app_right _ (feq_app_right _ (feq_zpow_add y c e1))
      _ ≈ᶠ zpow y (c + e1 + e0) ++ ([X] ++ zpow y b) :=
          feq_app_right _ (feq_zpow_add y (c + e1) e0)
      _ = zpow y (c + e1 + e0) ++ [X] ++ zpow y b := by simp [List.append_assoc]
  have h1' : (r0 n, zpow y c ++ pow X h ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++
      zpow y e0 ++ [X] ++ zpow y b) ∼ (r0 n, zpow y c ++ zpow y e1 ++ (zpow y e0 ++ [X] ++ zpow y b)) := by
    simpa [e1, List.append_assoc] using h1
  exact ACReach.trans h1' (ACReach.trans (ac_feqR (r0 n) hfeq) (ms_yLyR_one_stable_triv n (c + e1 + e0) b))

/-- **FAMILY 33 (8-Parameter Bidirectional Twin Opposite Towers — ALL n, h, m : Nat, ALL a, b, c, d, k : Int):**
    `MS(n, tau_{-k}(X^h y^{a * n^h} x^h X y^c x^m y^{d * (n+1)^m} X^m y^b)) ~_AC <x, y>`. -/
theorem family_33_twin_opposite_towers_all (n h m : Nat) (a b c d k : Int) :
    (r0 n, applyHom (tauMap (-k))
      (pow X h ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++ [X] ++ zpow y c ++
       pow x m ++ zpow y (d * (Int.ofNat (n + 1)) ^ m) ++ pow X m ++ zpow y b)) ∼ ([x], [y]) := by
  apply tau_transport n (-k)
  let eL : Int := a * (Int.ofNat (n + 1)) ^ h
  let eR : Int := d * (Int.ofNat n) ^ m
  have hL := ms_collapse_tower_down n h a [] ([X] ++ zpow y c ++ pow x m ++ zpow y (d * (Int.ofNat (n + 1)) ^ m) ++ pow X m ++ zpow y b)
  have hR := ms_collapse_tower_up n m d (zpow y eL ++ [X] ++ zpow y c) (zpow y b)
  have hfeq : zpow y eL ++ [X] ++ zpow y c ++ zpow y eR ++ zpow y b ≈ᶠ
      zpow y eL ++ [X] ++ zpow y (c + eR + b) := by
    calc zpow y eL ++ [X] ++ zpow y c ++ zpow y eR ++ zpow y b
      _ = (zpow y eL ++ [X]) ++ ((zpow y c ++ zpow y eR) ++ zpow y b) := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y eL ++ [X]) ++ (zpow y (c + eR) ++ zpow y b) :=
          feq_app_left _ (feq_app_right _ (feq_zpow_add y c eR))
      _ ≈ᶠ (zpow y eL ++ [X]) ++ zpow y (c + eR + b) :=
          feq_app_left _ (feq_zpow_add y (c + eR) b)
      _ = zpow y eL ++ [X] ++ zpow y (c + eR + b) := by simp [List.append_assoc]
  have hL' : (r0 n, pow X h ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++ [X] ++ zpow y c ++
      pow x m ++ zpow y (d * (Int.ofNat (n + 1)) ^ m) ++ pow X m ++ zpow y b) ∼
      (r0 n, (zpow y eL ++ [X] ++ zpow y c) ++ pow x m ++ zpow y (d * (Int.ofNat (n + 1)) ^ m) ++ pow X m ++ zpow y b) := by
    simpa [eL, List.append_assoc] using hL
  have hR' : (r0 n, (zpow y eL ++ [X] ++ zpow y c) ++ pow x m ++ zpow y (d * (Int.ofNat (n + 1)) ^ m) ++ pow X m ++ zpow y b) ∼
      (r0 n, zpow y eL ++ [X] ++ zpow y c ++ zpow y eR ++ zpow y b) := by
    simpa [eR, List.append_assoc] using hR
  exact ACReach.trans hL' (ACReach.trans hR' (ACReach.trans (ac_feqR (r0 n) hfeq) (ms_yLyR_one_stable_triv n eL (c + eR + b))))

def repeatWord (w : Word) : Nat → Word
  | 0 => []
  | p + 1 => w ++ repeatWord w p

theorem ms_collapse_repeat_tower (n h : Nat) (q : Int) :
    ∀ (p : Nat) (pre suf : Word),
      (r0 n, pre ++ repeatWord (pow X h ++ zpow y (q * (Int.ofNat n) ^ h) ++ pow x h) p ++ suf) ∼
      (r0 n, pre ++ zpow y (Int.ofNat p * (q * (Int.ofNat (n + 1)) ^ h)) ++ suf)
  | 0, pre, suf => by
    have h0 : Int.ofNat 0 * (q * (Int.ofNat (n + 1)) ^ h) = 0 := Int.zero_mul _
    rw [h0]
    exact ACReach.refl _
  | p + 1, pre, suf => by
    let e := q * (Int.ofNat (n + 1)) ^ h
    have h1 := ms_collapse_tower_down n h q pre (repeatWord (pow X h ++ zpow y (q * (Int.ofNat n) ^ h) ++ pow x h) p ++ suf)
    have h2 := ms_collapse_repeat_tower n h q p (pre ++ zpow y e) suf
    have hadd : e + Int.ofNat p * e = Int.ofNat (p + 1) * e := by
      have hsucc : Int.ofNat (p + 1) = 1 + Int.ofNat p := by change (↑(p + 1) : Int) = 1 + (↑p : Int); omega
      rw [hsucc, Int.add_mul, Int.one_mul]
    have hfeq : (pre ++ zpow y e) ++ zpow y (Int.ofNat p * e) ++ suf ≈ᶠ pre ++ zpow y (Int.ofNat (p + 1) * e) ++ suf := by
      calc (pre ++ zpow y e) ++ zpow y (Int.ofNat p * e) ++ suf
        _ = pre ++ (zpow y e ++ zpow y (Int.ofNat p * e)) ++ suf := by simp [List.append_assoc]
        _ ≈ᶠ pre ++ zpow y (e + Int.ofNat p * e) ++ suf := feq_app_right suf (feq_app_left pre (feq_zpow_add y e _))
        _ = pre ++ zpow y (Int.ofNat (p + 1) * e) ++ suf := by rw [hadd]
    have h1' : (r0 n, pre ++ repeatWord (pow X h ++ zpow y (q * (Int.ofNat n) ^ h) ++ pow x h) (p + 1) ++ suf) ∼
        (r0 n, (pre ++ zpow y e) ++ repeatWord (pow X h ++ zpow y (q * (Int.ofNat n) ^ h) ++ pow x h) p ++ suf) := by
      simpa [e, repeatWord, List.append_assoc] using h1
    exact ACReach.trans h1' (ACReach.trans h2 (ac_feqR (r0 n) hfeq))

/-- **FAMILY 34 (7-Parameter Arbitrary p-Fold Iterated Tower Power — ALL n, h, p : Nat, ALL a, b, q, k : Int):**
    `MS(n, tau_{-k}(X y^a (X^h y^{q * n^h} x^h)^p y^b)) ~_AC <x, y>`. -/
theorem family_34_iterated_tower_power_all (n h p : Nat) (a b q k : Int) :
    (r0 n, applyHom (tauMap (-k))
      ([X] ++ zpow y a ++ repeatWord (pow X h ++ zpow y (q * (Int.ofNat n) ^ h) ++ pow x h) p ++ zpow y b)) ∼ ([x], [y]) := by
  apply tau_transport n (-k)
  let ep : Int := Int.ofNat p * (q * (Int.ofNat (n + 1)) ^ h)
  have h1 := ms_collapse_repeat_tower n h q p ([X] ++ zpow y a) (zpow y b)
  have hfeq : ([X] ++ zpow y a) ++ zpow y ep ++ zpow y b ≈ᶠ [X] ++ zpow y (a + ep + b) := by
    calc ([X] ++ zpow y a) ++ zpow y ep ++ zpow y b
      _ = [X] ++ ((zpow y a ++ zpow y ep) ++ zpow y b) := by simp [List.append_assoc]
      _ ≈ᶠ [X] ++ (zpow y (a + ep) ++ zpow y b) := feq_app_left [X] (feq_app_right _ (feq_zpow_add y a ep))
      _ ≈ᶠ [X] ++ zpow y (a + ep + b) := feq_app_left [X] (feq_zpow_add y (a + ep) b)
  have h1' : (r0 n, [X] ++ zpow y a ++ repeatWord (pow X h ++ zpow y (q * (Int.ofNat n) ^ h) ++ pow x h) p ++ zpow y b) ∼
      (r0 n, ([X] ++ zpow y a) ++ zpow y ep ++ zpow y b) := by
    simpa [ep, List.append_assoc] using h1
  exact ACReach.trans h1' (ACReach.trans (ac_feqR (r0 n) hfeq) (ms_one_stable_triv n (a + ep + b)))

/-- **FAMILY 35 (6-Parameter Arbitrary-Height Tower + Signed Divisor Exponential-Peak O(2^q) Family):**
    Whenever `|m|` divides `n` OR `|m|` divides `n + 1`,
    `MS(n, tau_{-k}(X^{h+1} y^{a * n^h} x^h y^c X y^m x y^{-m})) ~_AC <x, y>` for ALL `n, h : Nat, a, c, m, k : Int`! -/
theorem family_35_tower_divisor_exp_all (n h : Nat) (a c m k : Int)
    (hdiv : (∃ q : Nat, Int.ofNat n = Int.ofNat q * m) ∨
            (∃ q : Nat, Int.ofNat n = Int.ofNat q * (-m)) ∨
            (∃ q : Nat, Int.ofNat (n + 1) = Int.ofNat q * m) ∨
            (∃ q : Nat, Int.ofNat (n + 1) = Int.ofNat q * (-m))) :
    (r0 n, applyHom (tauMap (-k))
      (pow X (h + 1) ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++ zpow y c ++
       [X] ++ zpow y m ++ [x] ++ zpow y (-m))) ∼ ([x], [y]) := by
  apply tau_transport n (-k)
  let e1 : Int := a * (Int.ofNat (n + 1)) ^ h
  have hpX : pow X (h + 1) = [X] ++ pow X h := rfl
  have h1 := ms_collapse_tower_down n h a [X] (zpow y c ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m))
  have hfeq : [X] ++ zpow y e1 ++ (zpow y c ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m)) ≈ᶠ
      [X] ++ zpow y (e1 + c) ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m) := by
    calc [X] ++ zpow y e1 ++ (zpow y c ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m))
      _ = [X] ++ (zpow y e1 ++ zpow y c) ++ ([X] ++ zpow y m ++ [x] ++ zpow y (-m)) := by simp [List.append_assoc]
      _ ≈ᶠ [X] ++ zpow y (e1 + c) ++ ([X] ++ zpow y m ++ [x] ++ zpow y (-m)) :=
          feq_app_right _ (feq_app_left [X] (feq_zpow_add y e1 c))
      _ = [X] ++ zpow y (e1 + c) ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m) := by simp [List.append_assoc]
  have h1' : (r0 n, pow X (h + 1) ++ zpow y (a * (Int.ofNat n) ^ h) ++ pow x h ++ zpow y c ++
      [X] ++ zpow y m ++ [x] ++ zpow y (-m)) ∼
      (r0 n, [X] ++ zpow y e1 ++ (zpow y c ++ [X] ++ zpow y m ++ [x] ++ zpow y (-m))) := by
    rw [hpX]; simpa [e1, List.append_assoc] using h1
  exact ACReach.trans h1' (ACReach.trans (ac_feqR (r0 n) hfeq) (family_30_divisor_all n m (e1 + c) hdiv))

end MSExtendedFamilies

#print axioms MSExtendedFamilies.family_29_nested_powers_all
#print axioms MSExtendedFamilies.family_30_divisor_all
#print axioms MSExtendedFamilies.family_31A_slide_all
#print axioms MSExtendedFamilies.family_31B_slide_all
#print axioms MSExtendedFamilies.family_32_commutator_tower_all
#print axioms MSExtendedFamilies.family_33_twin_opposite_towers_all
#print axioms MSExtendedFamilies.family_34_iterated_tower_power_all
#print axioms MSExtendedFamilies.family_35_tower_divisor_exp_all
