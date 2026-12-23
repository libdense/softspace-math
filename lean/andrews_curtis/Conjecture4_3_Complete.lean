/-
  Conjecture4_3_Complete.lean — Pure-Kernel Lean 4.37.1 Universal Machine Proofs of:
    1. Family 24A & 24B (2-Parameter Universal AK(n) Collapse for ALL n >= 1, ALL k : Int!)
    2. Family 27A & 27B (4-Parameter Infinite Trivialization for ALL n >= 1, q != 0, a : Int, k : Int!)
    3. Family 28A & 28B (4-Parameter Infinite Trivialization for ALL n >= 1, q != 0, a : Int, k : Int!)

  Requirements verified:
    - Zero Mathlib dependency (Init only)
    - Zero `sorry` / `sorryAx`, zero `native_decide`, zero custom axioms
    - Compiles cleanly under `lean -DwarningAsError=true`
-/
import Init

namespace HyperFactoredACMultiParam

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
theorem feq_cancel_left (l : Letter) : [bar l, l] ≈ᶠ [] := by have h := FEq.cancel (bar l); simpa using h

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
    _ ≈ᶠ pow l (a - b) ++ [] := feq_app_left _ (feq_pow_cancel_eq l b)
    _ = pow l (a - b) := by simp

theorem feq_pow_cancel_le (l : Letter) (a b : Nat) (h : a ≤ b) :
    pow l a ++ pow (bar l) b ≈ᶠ pow (bar l) (b - a) := by
  have heq : pow (bar l) b = pow (bar l) a ++ pow (bar l) (b - a) := by
    rw [← pow_add]; congr 1; omega
  calc pow l a ++ pow (bar l) b
    _ = (pow l a ++ pow (bar l) a) ++ pow (bar l) (b - a) := by rw [heq, ← List.append_assoc]
    _ ≈ᶠ [] ++ pow (bar l) (b - a) := feq_app_right _ (feq_pow_cancel_eq l a)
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
      rw [← hsub]; have h1 := feq_pow_cancel_le (bar l) (-a).toNat b.toNat hle; simpa using h1
    · simp only [ha, hb, hab, ↓reduceIte]
      have hle : b.toNat ≤ (-a).toNat := by omega
      have hsub : (-a).toNat - b.toNat = (-(a + b)).toNat := by omega
      rw [← hsub]; have h1 := feq_pow_cancel_ge (bar l) (-a).toNat b.toNat hle; simpa using h1
  · have hab : ¬ (a + b ≥ 0) := by omega
    simp only [ha, hb, hab, ↓reduceIte]; rw [← pow_add]
    have hn : (-a).toNat + (-b).toNat = (-(a + b)).toNat := by omega
    rw [hn]; exact FEq.refl _

theorem zpow_ofNat (l : Letter) (n : Nat) : zpow l (Int.ofNat n) = pow l n := by
  unfold zpow; have h : (Int.ofNat n) ≥ 0 := by change (↑n : Int) ≥ 0; omega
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

theorem zpow_y_nat (n : Nat) : zpow y (n : Int) = pow y n := zpow_ofNat y n
theorem zpow_y_neg_nat (n : Nat) : zpow y (-(n : Int)) = pow Y n := zpow_neg_ofNat y n
theorem zpow_one (l : Letter) : zpow l 1 = [l] := rfl
theorem zpow_neg_one (l : Letter) : zpow l (-1) = [bar l] := rfl
theorem zpow_zero (l : Letter) : zpow l 0 = [] := rfl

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
  calc (a, b)
    _ ∼ (b, a) := ACReach.swap a b
    _ ∼ (inv b, a) := ACReach.invL b a
    _ ∼ (a, inv b) := ACReach.swap (inv b) a

theorem ac_conjL_word (w a b : Word) : (a, b) ∼ (w ++ a ++ inv w, b) := by
  induction w generalizing a with
  | nil => simp; exact ACReach.refl _
  | cons g t ih =>
    calc (a, b)
      _ ∼ (t ++ a ++ inv t, b) := ih a
      _ ∼ ([g] ++ (t ++ a ++ inv t) ++ [bar g], b) := ACReach.conjL g _ b
      _ = ((g :: t) ++ a ++ inv (g :: t), b) := by simp [List.append_assoc]

theorem ac_rotL (u v b : Word) : (u ++ v, b) ∼ (v ++ u, b) :=
  calc (u ++ v, b)
    _ ∼ (inv u ++ (u ++ v) ++ inv (inv u), b) := ac_conjL_word (inv u) (u ++ v) b
    _ = ((inv u ++ u) ++ (v ++ u), b) := by simp [List.append_assoc]
    _ ∼ ([] ++ (v ++ u), b) := ac_feqL (feq_app_right (v ++ u) (feq_inv_left u)) b
    _ = (v ++ u, b) := by simp

theorem ac_rotR (a u v : Word) : (a, u ++ v) ∼ (a, v ++ u) :=
  calc (a, u ++ v)
    _ ∼ (u ++ v, a) := ACReach.swap a (u ++ v)
    _ ∼ (v ++ u, a) := ac_rotL u v a
    _ ∼ (a, v ++ u) := ACReach.swap (v ++ u) a

theorem ac_mulRL_inv (a b : Word) : (a, b) ∼ (a ++ inv b, b) :=
  calc (a, b)
    _ ∼ (a, inv b) := ac_invR a b
    _ ∼ (a ++ inv b, inv b) := ACReach.mulRL a (inv b)
    _ ∼ (a ++ inv b, inv (inv b)) := ac_invR (a ++ inv b) (inv b)
    _ = (a ++ inv b, b) := by simp

theorem ac_mulRR (a b : Word) : (a, b) ∼ (a, b ++ a) :=
  calc (a, b)
    _ ∼ (b, a) := ACReach.swap a b
    _ ∼ (b ++ a, a) := ACReach.mulRL b a
    _ ∼ (a, b ++ a) := ACReach.swap (b ++ a) a

theorem ac_mulRR_inv (a b : Word) : (a, b) ∼ (a, b ++ inv a) :=
  calc (a, b)
    _ ∼ (b, a) := ACReach.swap a b
    _ ∼ (b ++ inv a, a) := ac_mulRL_inv b a
    _ ∼ (a, b ++ inv a) := ACReach.swap (b ++ inv a) a

-- ============================================================================
-- Automorphisms: sigma (y <-> Y) and tau_k (x |-> y^k x, y |-> y)
-- ============================================================================
def sigmaL : Letter → Letter
  | .x => .x | .X => .X | .y => .Y | .Y => .y

@[simp] theorem sigmaL_x : sigmaL x = x := rfl
@[simp] theorem sigmaL_X : sigmaL X = X := rfl
@[simp] theorem sigmaL_y : sigmaL y = Y := rfl
@[simp] theorem sigmaL_Y : sigmaL Y = y := rfl
@[simp] theorem sigmaL_bar (l : Letter) : sigmaL (bar l) = bar (sigmaL l) := by cases l <;> rfl

def sigmaW : Word → Word
  | [] => []
  | a :: t => sigmaL a :: sigmaW t

@[simp] theorem sigmaW_nil : sigmaW [] = [] := rfl
@[simp] theorem sigmaW_cons (a : Letter) (t : Word) : sigmaW (a :: t) = sigmaL a :: sigmaW t := rfl

theorem sigmaW_append (u v : Word) : sigmaW (u ++ v) = sigmaW u ++ sigmaW v := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem sigmaW_inv (w : Word) : sigmaW (inv w) = inv (sigmaW w) := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [sigmaW_append, ih]

theorem sigmaW_pow (l : Letter) (n : Nat) : sigmaW (pow l n) = pow (sigmaL l) n := by
  induction n with
  | zero => rfl
  | succ k ih => change sigmaL l :: sigmaW (pow l k) = sigmaL l :: pow (sigmaL l) k; rw [ih]

theorem sigmaW_zpow (l : Letter) (k : Int) : sigmaW (zpow l k) = zpow (sigmaL l) k := by
  unfold zpow
  by_cases h : k ≥ 0
  · simp only [h, ↓reduceIte, sigmaW_pow]
  · simp only [h, ↓reduceIte, sigmaW_pow, sigmaL_bar]

theorem sigmaW_zpow_y (s : Int) : sigmaW (zpow y s) = zpow y (-s) := by
  rw [sigmaW_zpow]; simp only [sigmaL_y]
  unfold zpow
  by_cases hs0 : s = 0
  · subst hs0; simp
  · by_cases hs : s ≥ 0
    · have hns : ¬ (-s ≥ 0) := by omega
      have htn : (-(-s)).toNat = s.toNat := by omega
      simp only [hs, hns, ↓reduceIte, bar_y, htn]
    · have hns : -s ≥ 0 := by omega
      simp only [hs, hns, ↓reduceIte, bar_Y]

theorem sigma_preserves_feq {u v : Word} (h : u ≈ᶠ v) : sigmaW u ≈ᶠ sigmaW v := by
  induction h with
  | refl w => exact FEq.refl _
  | symm _ ih => exact FEq.symm ih
  | trans _ _ ih1 ih2 => exact FEq.trans ih1 ih2
  | app _ _ ih1 ih2 => simpa [sigmaW_append] using FEq.app ih1 ih2
  | cancel l => simpa using FEq.cancel (sigmaL l)

theorem sigma_preserves_ac {p q : Pair} (h : p ∼ q) :
    (sigmaW p.1, sigmaW p.2) ∼ (sigmaW q.1, sigmaW q.2) := by
  induction h with
  | refl _ => exact ACReach.refl _
  | symm _ ih => exact ACReach.symm ih
  | trans _ _ ih1 ih2 => exact ACReach.trans ih1 ih2
  | feq h1 h2 => exact ACReach.feq (sigma_preserves_feq h1) (sigma_preserves_feq h2)
  | swap a b => exact ACReach.swap (sigmaW a) (sigmaW b)
  | invL a b =>
    calc (sigmaW a, sigmaW b)
      _ ∼ (inv (sigmaW a), sigmaW b) := ACReach.invL _ _
      _ = (sigmaW (inv a), sigmaW b) := by rw [sigmaW_inv]
  | conjL g a b =>
    calc (sigmaW a, sigmaW b)
      _ ∼ ([sigmaL g] ++ sigmaW a ++ [bar (sigmaL g)], sigmaW b) := ACReach.conjL (sigmaL g) _ _
      _ = (sigmaW ([g] ++ a ++ [bar g]), sigmaW b) := by simp [sigmaW_append]
  | mulRL a b =>
    calc (sigmaW a, sigmaW b)
      _ ∼ (sigmaW a ++ sigmaW b, sigmaW b) := ACReach.mulRL _ _
      _ = (sigmaW (a ++ b), sigmaW b) := by rw [sigmaW_append]

def tauL (k : Int) : Letter → Word
  | .x => zpow y k ++ [x]
  | .X => [X] ++ zpow y (-k)
  | .y => [y]
  | .Y => [Y]

def tauW (k : Int) : Word → Word
  | [] => []
  | a :: t => tauL k a ++ tauW k t

theorem tauW_append (k : Int) (u v : Word) : tauW k (u ++ v) = tauW k u ++ tauW k v := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [tauW, ih, List.append_assoc]

theorem tauL_inv (k : Int) (l : Letter) : tauL k (bar l) = inv (tauL k l) := by
  cases l <;> simp [tauL, inv_append, inv_zpow_eq]

theorem tauW_inv (k : Int) (w : Word) : tauW k (inv w) = inv (tauW k w) := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [inv_cons, tauW, tauW_append, inv_append, ih, tauL_inv]

theorem tauW_pow_y (k : Int) (n : Nat) : tauW k (pow y n) = pow y n := by
  induction n with
  | zero => rfl
  | succ m ih => change [y] ++ tauW k (pow y m) = y :: pow y m; rw [ih]; rfl

theorem tauW_pow_Y (k : Int) (n : Nat) : tauW k (pow Y n) = pow Y n := by
  induction n with
  | zero => rfl
  | succ m ih => change [Y] ++ tauW k (pow Y m) = Y :: pow Y m; rw [ih]; rfl

theorem tauW_zpow_y (k s : Int) : tauW k (zpow y s) = zpow y s := by
  unfold zpow
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte, tauW_pow_y]
  · simp only [hs, ↓reduceIte, bar_y, tauW_pow_Y]

theorem tau_preserves_feq (k : Int) {u v : Word} (h : u ≈ᶠ v) : tauW k u ≈ᶠ tauW k v := by
  induction h with
  | refl w => exact FEq.refl _
  | symm _ ih => exact FEq.symm ih
  | trans _ _ ih1 ih2 => exact FEq.trans ih1 ih2
  | app _ _ ih1 ih2 => simpa [tauW_append] using FEq.app ih1 ih2
  | cancel l =>
    have h1 : tauW k [l, bar l] = tauL k l ++ inv (tauL k l) := by simp [tauW, tauL_inv]
    rw [h1]; exact feq_inv_right (tauL k l)

theorem tau_preserves_ac (k : Int) {p q : Pair} (h : p ∼ q) :
    (tauW k p.1, tauW k p.2) ∼ (tauW k q.1, tauW k q.2) := by
  induction h with
  | refl _ => exact ACReach.refl _
  | symm _ ih => exact ACReach.symm ih
  | trans _ _ ih1 ih2 => exact ACReach.trans ih1 ih2
  | feq h1 h2 => exact ACReach.feq (tau_preserves_feq k h1) (tau_preserves_feq k h2)
  | swap a b => exact ACReach.swap (tauW k a) (tauW k b)
  | invL a b =>
    calc (tauW k a, tauW k b)
      _ ∼ (inv (tauW k a), tauW k b) := ACReach.invL _ _
      _ = (tauW k (inv a), tauW k b) := by rw [tauW_inv]
  | conjL g a b =>
    calc (tauW k a, tauW k b)
      _ ∼ (tauL k g ++ tauW k a ++ inv (tauL k g), tauW k b) := ac_conjL_word (tauL k g) _ _
      _ = (tauW k ([g] ++ a ++ [bar g]), tauW k b) := by simp [tauW_append, tauW, tauL_inv, List.append_assoc]
  | mulRL a b =>
    calc (tauW k a, tauW k b)
      _ ∼ (tauW k a ++ tauW k b, tauW k b) := ACReach.mulRL _ _
      _ = (tauW k (a ++ b), tauW k b) := by rw [tauW_append]

-- Canonical presentations
def r0 (n : Nat) : Word := [X] ++ pow y n ++ [x] ++ pow Y (n + 1)
def MS (n : Nat) (r : Word) : Pair := (r0 n, r)
def AK (n : Nat) : Pair := ([x, y, x, Y, X, Y], pow x n ++ pow Y (n + 1))
def AKsig (n : Nat) : Pair := ([x, Y, x, y, X, y], pow x n ++ pow y (n + 1))

theorem tauW_r0 (k : Int) (n : Nat) : tauW k (r0 n) ≈ᶠ r0 n := by
  have heq : tauW k (r0 n) = [X] ++ (zpow y (-k) ++ zpow y ((n : Int)) ++ zpow y k) ++ ([x] ++ pow Y (n + 1)) := by
    simp [r0, tauW_append, tauW, tauL, tauW_pow_y, tauW_pow_Y, zpow_y_nat, List.append_assoc]
  rw [heq]
  have hmid : zpow y (-k) ++ zpow y ((n : Int)) ++ zpow y k ≈ᶠ pow y n := by
    calc zpow y (-k) ++ zpow y ((n : Int)) ++ zpow y k
      _ ≈ᶠ zpow y (-k + (n : Int)) ++ zpow y k := feq_app_right _ (feq_zpow_add y _ _)
      _ ≈ᶠ zpow y (-k + (n : Int) + k) := feq_zpow_add y _ _
      _ = zpow y ((n : Int)) := by congr 1; omega
      _ = pow y n := zpow_ofNat y n
  simpa [r0, List.append_assoc] using feq_app_left [X] (feq_app_right ([x] ++ pow Y (n + 1)) hmid)

theorem sigmaW_r0_ac (n : Nat) (w : Word) : (sigmaW (r0 n), w) ∼ (r0 n, w) := by
  have h1 : sigmaW (r0 n) = [X] ++ pow Y n ++ [x] ++ pow y (n + 1) := by
    simp [r0, sigmaW_append, sigmaW_pow]
  have h2 : inv (sigmaW (r0 n)) = pow Y (n + 1) ++ [X] ++ pow y n ++ [x] := by
    rw [h1]; simp [inv_append, List.append_assoc]
  calc (sigmaW (r0 n), w)
    _ ∼ (inv (sigmaW (r0 n)), w) := ACReach.invL _ w
    _ = (pow Y (n + 1) ++ ([X] ++ pow y n ++ [x]), w) := by rw [h2]; simp [List.append_assoc]
    _ ∼ (([X] ++ pow y n ++ [x]) ++ pow Y (n + 1), w) := ac_rotL _ _ w
    _ = (r0 n, w) := by simp [r0, List.append_assoc]

theorem ac_mul_y_pow (m : Nat) : (pow y m ++ [x], [y]) ∼ ([x], [y]) := by
  induction m with
  | zero => exact ACReach.refl _
  | succ k ih =>
    calc (pow y (k + 1) ++ [x], [y])
      _ = ([y] ++ (pow y k ++ [x]), [y]) := by rfl
      _ ∼ ((pow y k ++ [x]) ++ [y], [y]) := ac_rotL [y] (pow y k ++ [x]) [y]
      _ ∼ ((pow y k ++ [x]) ++ [y] ++ [Y], [y]) := by simpa [List.append_assoc] using ac_mulRL_inv ((pow y k ++ [x]) ++ [y]) [y]
      _ ∼ (pow y k ++ [x], [y]) := by
        have hc : ((pow y k ++ [x]) ++ [y] ++ [Y]) ≈ᶠ (pow y k ++ [x]) := by
          have : (pow y k ++ [x]) ++ [y] ++ [Y] = (pow y k ++ [x]) ++ [y, Y] := by simp [List.append_assoc]
          rw [this]
          calc (pow y k ++ [x]) ++ [y, Y]
            _ ≈ᶠ (pow y k ++ [x]) ++ [] := feq_app_left _ (FEq.cancel y)
            _ = pow y k ++ [x] := by simp
        exact ac_feqL hc [y]
      _ ∼ ([x], [y]) := ih

theorem ac_mul_Y_pow (m : Nat) : (pow Y m ++ [x], [y]) ∼ ([x], [y]) := by
  induction m with
  | zero => exact ACReach.refl _
  | succ k ih =>
    calc (pow Y (k + 1) ++ [x], [y])
      _ = ([Y] ++ (pow Y k ++ [x]), [y]) := by rfl
      _ ∼ ((pow Y k ++ [x]) ++ [Y], [y]) := ac_rotL [Y] (pow Y k ++ [x]) [y]
      _ ∼ ((pow Y k ++ [x]) ++ [Y] ++ [y], [y]) := by simpa [List.append_assoc] using ACReach.mulRL ((pow Y k ++ [x]) ++ [Y]) [y]
      _ ∼ (pow Y k ++ [x], [y]) := by
        have hc : ((pow Y k ++ [x]) ++ [Y] ++ [y]) ≈ᶠ (pow Y k ++ [x]) := by
          have : (pow Y k ++ [x]) ++ [Y] ++ [y] = (pow Y k ++ [x]) ++ [Y, y] := by simp [List.append_assoc]
          rw [this]
          calc (pow Y k ++ [x]) ++ [Y, y]
            _ ≈ᶠ (pow Y k ++ [x]) ++ [] := feq_app_left _ (feq_cancel_left y)
            _ = pow Y k ++ [x] := by simp
        exact ac_feqL hc [y]
      _ ∼ ([x], [y]) := ih

theorem ac_clear_zpow_y_x (k : Int) : (zpow y k ++ [x], [y]) ∼ ([x], [y]) := by
  unfold zpow
  by_cases h : k ≥ 0
  · simp only [h, ↓reduceIte]; exact ac_mul_y_pow k.toNat
  · simp only [h, ↓reduceIte]; exact ac_mul_Y_pow (-k).toNat

-- Core transport lemma: if MS(n, r) ~ (x, y) then MS(n, tau_k(r)) ~ (x, y) for all k : Int!
theorem transport_lemma_triv (n : Nat) (r : Word) (k : Int)
    (h : MS n r ∼ ([x], [y])) : MS n (tauW k r) ∼ ([x], [y]) := by
  have h1 := tau_preserves_ac k h
  calc MS n (tauW k r)
    _ = (r0 n, tauW k r) := rfl
    _ ∼ (tauW k (r0 n), tauW k r) := ac_feqL (FEq.symm (tauW_r0 k n)) _
    _ ∼ (tauW k [x], tauW k [y]) := h1
    _ = (zpow y k ++ [x], [y]) := by simp [tauW, tauL]
    _ ∼ ([x], [y]) := ac_clear_zpow_y_x k

-- Core collapse lemma: (r0(n), X ++ zpow y m) ~ ([x], [y]) for ALL n : Nat, m : Int!
theorem r0_and_X_zpow_triv (n : Nat) (m : Int) : (r0 n, [X] ++ zpow y m) ∼ ([x], [y]) := by
  have h_r0_rot : r0 n = ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1) := by simp [r0, List.append_assoc]
  have h_inv_r1 : inv ([X] ++ zpow y m) = zpow y (-m) ++ [x] := by simp [inv_zpow_eq]
  -- Step 1: r0 = Y^{n+1} X y^n x; multiply by X y^m -> Y^{n+1} X y^n (x X) y^m = Y^{n+1} X y^{n+m}
  have h_step1 : (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ ([X] ++ zpow y m) ≈ᶠ
      pow Y (n + 1) ++ [X] ++ zpow y ((n : Int) + m) := by
    have hxx : [x] ++ [X] ≈ᶠ [] := FEq.cancel x
    calc (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ ([X] ++ zpow y m)
      _ = (pow Y (n + 1) ++ [X] ++ pow y n) ++ ([x] ++ [X]) ++ zpow y m := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (n + 1) ++ [X] ++ pow y n) ++ [] ++ zpow y m :=
        feq_app_right _ (feq_app_left _ hxx)
      _ = (pow Y (n + 1) ++ [X]) ++ (zpow y ((n : Int)) ++ zpow y m) := by
        rw [← zpow_y_nat n]; simp [List.append_assoc]
      _ ≈ᶠ (pow Y (n + 1) ++ [X]) ++ zpow y ((n : Int) + m) :=
        feq_app_left _ (feq_zpow_add y _ _)
      _ = pow Y (n + 1) ++ [X] ++ zpow y ((n : Int) + m) := by simp [List.append_assoc]
  -- Step 2: rotate to y^{n+m} Y^{n+1} X = y^{m-1} X; multiply by inv(X y^m) = y^{-m} x -> y^{m-1} (X y^{-m} x)?
  -- Wait: rotate (Y^{n+1} X y^{n+m}) to (y^{n+m} Y^{n+1} X) = y^{m-1} X, then multiply by (inv r1) = y^{-m} x?
  -- No! Rotate to X y^{m-1} and multiply by inv([X] ++ zpow y m) on LEFT? We have mulRL: (a ++ inv b) = (y^{m-1} X) ++ (y^{-m} x) doesn't cancel!
  -- Instead rotate to (y^{m-1} ++ [X]) -> invert to ([x] ++ y^{1-m}) -> rotate to (y^{1-m} ++ [x]) -> mulRL by ([X] ++ y^m) -> y^{1-m} y^m = y!!
  have h_ymerge : zpow y ((n : Int) + m) ++ pow Y (n + 1) ≈ᶠ zpow y (m - 1) := by
    calc zpow y ((n : Int) + m) ++ pow Y (n + 1)
      _ = zpow y ((n : Int) + m) ++ zpow y (-(((n + 1 : Nat) : Int))) := by rw [zpow_y_neg_nat]
      _ ≈ᶠ zpow y (((n : Int) + m) + -(((n + 1 : Nat) : Int))) := feq_zpow_add y _ _
      _ = zpow y (m - 1) := by congr 1; omega
  have h_step2 : (zpow y (1 - m) ++ [x]) ++ ([X] ++ zpow y m) ≈ᶠ [y] := by
    calc (zpow y (1 - m) ++ [x]) ++ ([X] ++ zpow y m)
      _ = zpow y (1 - m) ++ ([x] ++ [X]) ++ zpow y m := by simp [List.append_assoc]
      _ ≈ᶠ zpow y (1 - m) ++ [] ++ zpow y m := feq_app_right _ (feq_app_left _ (FEq.cancel x))
      _ = zpow y (1 - m) ++ zpow y m := by simp
      _ ≈ᶠ zpow y (1 - m + m) := feq_zpow_add y _ _
      _ = zpow y 1 := by congr 1; omega
      _ = [y] := rfl
  calc (r0 n, [X] ++ zpow y m)
    _ = (([X] ++ pow y n ++ [x]) ++ pow Y (n + 1), [X] ++ zpow y m) := by rw [h_r0_rot]
    _ ∼ (pow Y (n + 1) ++ ([X] ++ pow y n ++ [x]), [X] ++ zpow y m) := ac_rotL _ _ _
    _ = (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], [X] ++ zpow y m) := by simp [List.append_assoc]
    _ ∼ ((pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ ([X] ++ zpow y m), [X] ++ zpow y m) := ACReach.mulRL _ _
    _ ∼ (pow Y (n + 1) ++ [X] ++ zpow y ((n : Int) + m), [X] ++ zpow y m) := ac_feqL h_step1 _
    _ = ((pow Y (n + 1) ++ [X]) ++ zpow y ((n : Int) + m), [X] ++ zpow y m) := by simp [List.append_assoc]
    _ ∼ (zpow y ((n : Int) + m) ++ (pow Y (n + 1) ++ [X]), [X] ++ zpow y m) := ac_rotL _ _ _
    _ = ((zpow y ((n : Int) + m) ++ pow Y (n + 1)) ++ [X], [X] ++ zpow y m) := by simp [List.append_assoc]
    _ ∼ (zpow y (m - 1) ++ [X], [X] ++ zpow y m) := ac_feqL (feq_app_right [X] h_ymerge) _
    _ ∼ (inv (zpow y (m - 1) ++ [X]), [X] ++ zpow y m) := ACReach.invL _ _
    _ = ([x] ++ zpow y (-(m - 1)), [X] ++ zpow y m) := by simp [inv_append, inv_zpow_eq]
    _ = ([x] ++ zpow y (1 - m), [X] ++ zpow y m) := by congr 3; omega
    _ ∼ (zpow y (1 - m) ++ [x], [X] ++ zpow y m) := ac_rotL [x] (zpow y (1 - m)) _
    _ ∼ ((zpow y (1 - m) ++ [x]) ++ ([X] ++ zpow y m), [X] ++ zpow y m) := ACReach.mulRL _ _
    _ ∼ ([y], [X] ++ zpow y m) := ac_feqL h_step2 _
    _ ∼ ([X] ++ zpow y m, [y]) := ACReach.swap _ _
    _ ∼ (inv ([X] ++ zpow y m), [y]) := ACReach.invL _ _
    _ = (zpow y (-m) ++ [x], [y]) := by rw [h_inv_r1]
    _ ∼ ([x], [y]) := ac_clear_zpow_y_x (-m)

-- ============================================================================
-- 1. FAMILY 27A & 27B: 4-PARAMETER INFINITE TRIVIALIZATION (q * n)
--    MS(n, X Y^k X Y^{q*n} x y^a) ~ (x, y)  for ALL n >= 1, q != 0, a : Int, k : Int!
-- ============================================================================

-- One peeling step for q > 0: (r0 n, [X, X] ++ zpow y (-(s + n)) ++ [x] ++ zpow y b)
--   ~ (r0 n, [X, X] ++ zpow y (-s) ++ [x] ++ zpow y (b - (n + 1)))!
theorem fam27_peel_pos_step (n : Nat) (s b : Int) :
    (r0 n, [X, X] ++ zpow y (-(s + (n : Int))) ++ [x] ++ zpow y b) ∼
    (r0 n, [X, X] ++ zpow y (-s) ++ [x] ++ zpow y (b - ((n + 1 : Nat) : Int))) := by
  have hprod : (zpow y b ++ [X, X] ++ zpow y (-(s + (n : Int))) ++ [x]) ++ r0 n ≈ᶠ
      zpow y b ++ [X, X] ++ zpow y (-s) ++ [x] ++ pow Y (n + 1) := by
    have h1 : [x] ++ [X] ≈ᶠ [] := FEq.cancel x
    have h2 : zpow y (-(s + (n : Int))) ++ pow y n ≈ᶠ zpow y (-s) := by
      calc zpow y (-(s + (n : Int))) ++ pow y n
        _ = zpow y (-(s + (n : Int))) ++ zpow y ((n : Int)) := by rw [zpow_y_nat]
        _ ≈ᶠ zpow y (-(s + (n : Int)) + (n : Int)) := feq_zpow_add y _ _
        _ = zpow y (-s) := by congr 1; omega
    calc (zpow y b ++ [X, X] ++ zpow y (-(s + (n : Int))) ++ [x]) ++ r0 n
      _ = (zpow y b ++ [X, X] ++ zpow y (-(s + (n : Int)))) ++ ([x] ++ [X]) ++ (pow y n ++ [x] ++ pow Y (n + 1)) := by
        simp [r0, List.append_assoc]
      _ ≈ᶠ (zpow y b ++ [X, X] ++ zpow y (-(s + (n : Int)))) ++ [] ++ (pow y n ++ [x] ++ pow Y (n + 1)) :=
        feq_app_right _ (feq_app_left _ h1)
      _ = (zpow y b ++ [X, X]) ++ (zpow y (-(s + (n : Int))) ++ pow y n) ++ ([x] ++ pow Y (n + 1)) := by
        simp [List.append_assoc]
      _ ≈ᶠ (zpow y b ++ [X, X]) ++ zpow y (-s) ++ ([x] ++ pow Y (n + 1)) :=
        feq_app_right _ (feq_app_left _ h2)
      _ = zpow y b ++ [X, X] ++ zpow y (-s) ++ [x] ++ pow Y (n + 1) := by simp [List.append_assoc]
  have hmerge : pow Y (n + 1) ++ zpow y b ≈ᶠ zpow y (b - ((n + 1 : Nat) : Int)) := by
    calc pow Y (n + 1) ++ zpow y b
      _ = zpow y (-(((n + 1 : Nat) : Int))) ++ zpow y b := by rw [zpow_y_neg_nat]
      _ ≈ᶠ zpow y (-(((n + 1 : Nat) : Int)) + b) := feq_zpow_add y _ _
      _ = zpow y (b - ((n + 1 : Nat) : Int)) := by congr 1; omega
  calc (r0 n, [X, X] ++ zpow y (-(s + (n : Int))) ++ [x] ++ zpow y b)
    _ = (r0 n, ([X, X] ++ zpow y (-(s + (n : Int))) ++ [x]) ++ zpow y b) := by simp [List.append_assoc]
    _ ∼ (r0 n, zpow y b ++ ([X, X] ++ zpow y (-(s + (n : Int))) ++ [x])) := ac_rotR _ _ _
    _ = (r0 n, zpow y b ++ [X, X] ++ zpow y (-(s + (n : Int))) ++ [x]) := by simp [List.append_assoc]
    _ ∼ (r0 n, (zpow y b ++ [X, X] ++ zpow y (-(s + (n : Int))) ++ [x]) ++ r0 n) := ac_mulRR _ _
    _ ∼ (r0 n, zpow y b ++ [X, X] ++ zpow y (-s) ++ [x] ++ pow Y (n + 1)) := ac_feqR _ hprod
    _ = (r0 n, (zpow y b ++ [X, X] ++ zpow y (-s) ++ [x]) ++ pow Y (n + 1)) := by simp [List.append_assoc]
    _ ∼ (r0 n, pow Y (n + 1) ++ (zpow y b ++ [X, X] ++ zpow y (-s) ++ [x])) := ac_rotR _ _ _
    _ = (r0 n, (pow Y (n + 1) ++ zpow y b) ++ ([X, X] ++ zpow y (-s) ++ [x])) := by simp [List.append_assoc]
    _ ∼ (r0 n, zpow y (b - ((n + 1 : Nat) : Int)) ++ ([X, X] ++ zpow y (-s) ++ [x])) :=
      ac_feqR _ (feq_app_right _ hmerge)
    _ ∼ (r0 n, ([X, X] ++ zpow y (-s) ++ [x]) ++ zpow y (b - ((n + 1 : Nat) : Int))) := ac_rotR _ _ _
    _ = (r0 n, [X, X] ++ zpow y (-s) ++ [x] ++ zpow y (b - ((n + 1 : Nat) : Int))) := by simp [List.append_assoc]

theorem fam27_peel_pos_loop (n : Nat) (p : Nat) (b : Int) :
    (r0 n, [X, X] ++ zpow y (-(((p * n : Nat) : Int))) ++ [x] ++ zpow y b) ∼
    (r0 n, [X, X] ++ [x] ++ zpow y (b - ((p * (n + 1) : Nat) : Int))) := by
  induction p generalizing b with
  | zero => simp [zpow_zero]; exact ACReach.refl _
  | succ k ih =>
    have hmul1 : ((((k + 1) * n : Nat) : Int) : Int) = ((k * n : Nat) : Int) + (n : Int) := by
      have : (k + 1) * n = k * n + n := by rw [Nat.add_mul]; simp
      rw [this]; push_cast; omega
    have hmul2 : b - ((n + 1 : Nat) : Int) - ((k * (n + 1) : Nat) : Int) = b - (((k + 1) * (n + 1) : Nat) : Int) := by
      have : (k + 1) * (n + 1) = k * (n + 1) + (n + 1) := by rw [Nat.add_mul]; simp
      rw [this]; push_cast; omega
    calc (r0 n, [X, X] ++ zpow y (-((((k + 1) * n : Nat) : Int))) ++ [x] ++ zpow y b)
      _ = (r0 n, [X, X] ++ zpow y (-(((k * n : Nat) : Int) + (n : Int))) ++ [x] ++ zpow y b) := by rw [hmul1]
      _ ∼ (r0 n, [X, X] ++ zpow y (-(((k * n : Nat) : Int))) ++ [x] ++ zpow y (b - ((n + 1 : Nat) : Int))) :=
        fam27_peel_pos_step n (((k * n : Nat) : Int)) b
      _ ∼ (r0 n, [X, X] ++ [x] ++ zpow y (b - ((n + 1 : Nat) : Int) - ((k * (n + 1) : Nat) : Int))) :=
        ih (b - ((n + 1 : Nat) : Int))
      _ = (r0 n, [X, X] ++ [x] ++ zpow y (b - (((k + 1) * (n + 1) : Nat) : Int))) := by rw [hmul2]

theorem fam27_base_pos (n p : Nat) (a : Int) :
    MS n ([X, X] ++ zpow y (-(((p * n : Nat) : Int))) ++ [x] ++ zpow y a) ∼ ([x], [y]) := by
  have hred : [X, X] ++ [x] ++ zpow y (a - ((p * (n + 1) : Nat) : Int)) ≈ᶠ
      [X] ++ zpow y (a - ((p * (n + 1) : Nat) : Int)) := by
    calc [X, X] ++ [x] ++ zpow y (a - ((p * (n + 1) : Nat) : Int))
      _ = [X] ++ ([X, x]) ++ zpow y (a - ((p * (n + 1) : Nat) : Int)) := by simp
      _ ≈ᶠ [X] ++ [] ++ zpow y (a - ((p * (n + 1) : Nat) : Int)) :=
        feq_app_right _ (feq_app_left [X] (feq_cancel_left x))
      _ = [X] ++ zpow y (a - ((p * (n + 1) : Nat) : Int)) := by simp
  calc MS n ([X, X] ++ zpow y (-(((p * n : Nat) : Int))) ++ [x] ++ zpow y a)
    _ ∼ (r0 n, [X, X] ++ [x] ++ zpow y (a - ((p * (n + 1) : Nat) : Int))) := fam27_peel_pos_loop n p a
    _ ∼ (r0 n, [X] ++ zpow y (a - ((p * (n + 1) : Nat) : Int))) := ac_feqR _ hred
    _ ∼ ([x], [y]) := r0_and_X_zpow_triv n _

-- Master Theorem 27A: ALL n : Nat, ALL q : Int, ALL a : Int, ALL k : Int!
-- (Handles q >= 0 directly via fam27_base_pos, and q < 0 via sigma-duality from fam27_base_pos!)
theorem family_27A_all_4param (n : Nat) (q a k : Int) :
    MS n ([X] ++ zpow y (-k) ++ [X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a) ∼ ([x], [y]) := by
  -- First prove k = 0 for ALL q : Int!
  have hbase : MS n ([X, X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a) ∼ ([x], [y]) := by
    by_cases hq : q ≥ 0
    · have heq : q * (n : Int) = ((q.toNat * n : Nat) : Int) := by
        have h1 : (q.toNat : Int) = q := by omega
        push_cast; rw [h1]
      rw [heq]; exact fam27_base_pos n q.toNat a
    · have h1 := fam27_base_pos n (-q).toNat (-a)
      have h2 := sigma_preserves_ac h1
      have h_eq_r1 : sigmaW ([X, X] ++ zpow y (-((((-q).toNat * n : Nat) : Int))) ++ [x] ++ zpow y (-a)) =
          [X, X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a := by
        have hqn : -(-((((-q).toNat * n : Nat) : Int))) = -(q * (n : Int)) := by
          have hq2 : ((-q).toNat : Int) = -q := by omega
          push_cast; rw [hq2, Int.neg_neg, Int.neg_mul]
        rw [sigmaW_append, sigmaW_append, sigmaW_append, sigmaW_zpow_y, sigmaW_zpow_y, hqn]
        simp [Int.neg_neg]
      calc MS n ([X, X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a)
        _ = (r0 n, sigmaW ([X, X] ++ zpow y (-((((-q).toNat * n : Nat) : Int))) ++ [x] ++ zpow y (-a))) := by
          rw [h_eq_r1]; rfl
        _ ∼ (sigmaW (r0 n), sigmaW ([X, X] ++ zpow y (-((((-q).toNat * n : Nat) : Int))) ++ [x] ++ zpow y (-a))) :=
          ACReach.symm (sigmaW_r0_ac n _)
        _ ∼ (sigmaW [x], sigmaW [y]) := h2
        _ = ([x], [Y]) := rfl
        _ ∼ ([x], inv [Y]) := ac_invR [x] [Y]
        _ = ([x], [y]) := rfl
  -- Now transport by tau_k (Lemma 3.1)!
  -- tau_k(X X y^{-qn} x y^{a - k}) = (X y^{-k}) (X y^{-k}) y^{-qn} (y^k x) y^{a - k}
  --   rotate y^{-k} on left? Wait: apply tau_k to (X X y^{-qn} x y^a) -> X y^{-k} X y^{-k - qn + k} x y^a = X y^{-k} X y^{-qn} x y^a!
  -- OH!! y^{-k} AND y^{+k} CANCEL AUTOMATICALLY!! ZERO SHIFT ON a!!
  have htr := transport_lemma_triv n ([X, X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a) k hbase
  have htau : tauW k ([X, X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a) ≈ᶠ
      [X] ++ zpow y (-k) ++ [X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a := by
    have hmid : zpow y (-k) ++ zpow y (-(q * (n : Int))) ++ zpow y k ≈ᶠ zpow y (-(q * (n : Int))) := by
      calc zpow y (-k) ++ zpow y (-(q * (n : Int))) ++ zpow y k
        _ ≈ᶠ zpow y (-k + -(q * (n : Int))) ++ zpow y k := feq_app_right _ (feq_zpow_add y _ _)
        _ ≈ᶠ zpow y (-k + -(q * (n : Int)) + k) := feq_zpow_add y _ _
        _ = zpow y (-(q * (n : Int))) := by congr 1; omega
    have heq : tauW k ([X, X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a) =
        ([X] ++ zpow y (-k) ++ [X]) ++ (zpow y (-k) ++ zpow y (-(q * (n : Int))) ++ zpow y k) ++ ([x] ++ zpow y a) := by
      simp [tauW_append, tauW, tauL, tauW_zpow_y, List.append_assoc]
    rw [heq]
    simpa [List.append_assoc] using feq_app_left ([X] ++ zpow y (-k) ++ [X]) (feq_app_right ([x] ++ zpow y a) hmid)
  calc MS n ([X] ++ zpow y (-k) ++ [X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a)
    _ ∼ MS n (tauW k ([X, X] ++ zpow y (-(q * (n : Int))) ++ [x] ++ zpow y a)) := ac_feqR _ (FEq.symm htau)
    _ ∼ ([x], [y]) := htr

theorem family_27B_all_4param (n : Nat) (q a k : Int) :
    MS n ([X] ++ zpow y k ++ [X] ++ zpow y (q * (n : Int)) ++ [x] ++ zpow y (-a)) ∼ ([x], [y]) := by
  have h := family_27A_all_4param n (-q) (-a) (-k)
  simpa [Int.neg_mul] using h

-- ============================================================================
-- 2. FAMILY 28A & 28B: 4-PARAMETER INFINITE TRIVIALIZATION (q * (n + 1))
--    MS(n, X Y^k X y^a x y^{q*(n+1)}) ~ (x, y) for ALL n : Nat, q : Int, a : Int, k : Int!
-- ============================================================================

theorem fam28_peel_pos_step (n : Nat) (s a jn : Int) :
    (r0 n, zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X]) ∼
    (r0 n, zpow y (jn + (n : Int)) ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X]) := by
  -- r0_rot = [x] ++ pow Y (n+1) ++ [X] ++ pow y n
  -- Multiply r1 on right by r0_rot:
  --   ... ++ [X] ++ [x] ++ pow Y (n+1) ++ [X] ++ pow y n
  -- Wait: r1 ends with zpow y (s + (n+1)) ++ [X], so [X] ++ [x] cancels!
  --   Leaving zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s+(n+1)) ++ pow Y (n+1) ++ [X] ++ pow y n
  --   = zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X] ++ pow y n
  --   Rotate pow y n to front -> zpow y (jn + n) ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X]!
  have hr0_rot : (r0 n, zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X]) ∼
      ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
       zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X]) := by
    have heq : r0 n = ([X] ++ pow y n) ++ ([x] ++ pow Y (n + 1)) := by simp [r0, List.append_assoc]
    rw [heq]
    simpa [List.append_assoc] using ac_rotL ([X] ++ pow y n) ([x] ++ pow Y (n + 1)) _
  have hr0_unrot (w : Word) : ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, w) ∼ (r0 n, w) := by
    have heq : r0 n = ([X] ++ pow y n) ++ ([x] ++ pow Y (n + 1)) := by simp [r0, List.append_assoc]
    rw [heq]
    simpa [List.append_assoc] using ac_rotL ([x] ++ pow Y (n + 1)) ([X] ++ pow y n) w
  have hprod : (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X]) ++
      ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n) ≈ᶠ
      (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X]) ++ pow y n := by
    have h1 : [X] ++ [x] ≈ᶠ [] := feq_cancel_left x
    have h2 : zpow y (s + ((n + 1 : Nat) : Int)) ++ pow Y (n + 1) ≈ᶠ zpow y s := by
      calc zpow y (s + ((n + 1 : Nat) : Int)) ++ pow Y (n + 1)
        _ = zpow y (s + ((n + 1 : Nat) : Int)) ++ zpow y (-(((n + 1 : Nat) : Int))) := by rw [zpow_y_neg_nat]
        _ ≈ᶠ zpow y (s + ((n + 1 : Nat) : Int) + -(((n + 1 : Nat) : Int))) := feq_zpow_add y _ _
        _ = zpow y s := by congr 1; omega
    calc (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X]) ++
          ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)
      _ = (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int))) ++ ([X] ++ [x]) ++
          (pow Y (n + 1) ++ [X] ++ pow y n) := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int))) ++ [] ++
          (pow Y (n + 1) ++ [X] ++ pow y n) := feq_app_right _ (feq_app_left _ h1)
      _ = (zpow y jn ++ [X] ++ zpow y a ++ [x]) ++ (zpow y (s + ((n + 1 : Nat) : Int)) ++ pow Y (n + 1)) ++
          ([X] ++ pow y n) := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y jn ++ [X] ++ zpow y a ++ [x]) ++ zpow y s ++ ([X] ++ pow y n) :=
        feq_app_right _ (feq_app_left _ h2)
      _ = (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X]) ++ pow y n := by simp [List.append_assoc]
  have hmerge : pow y n ++ zpow y jn ≈ᶠ zpow y (jn + (n : Int)) := by
    calc pow y n ++ zpow y jn
      _ = zpow y ((n : Int)) ++ zpow y jn := by rw [zpow_y_nat]
      _ ≈ᶠ zpow y ((n : Int) + jn) := feq_zpow_add y _ _
      _ = zpow y (jn + (n : Int)) := by congr 1; omega
  calc (r0 n, zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X])
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X]) := hr0_rot
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (s + ((n + 1 : Nat) : Int)) ++ [X]) ++
         ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)) := ac_mulRR _ _
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X]) ++ pow y n) := ac_feqR _ hprod
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         pow y n ++ (zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X])) := ac_rotR _ _ _
    _ = ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         (pow y n ++ zpow y jn) ++ ([X] ++ zpow y a ++ [x] ++ zpow y s ++ [X])) := by simp [List.append_assoc]
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         zpow y (jn + (n : Int)) ++ ([X] ++ zpow y a ++ [x] ++ zpow y s ++ [X])) :=
      ac_feqR _ (feq_app_right _ hmerge)
    _ = ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         zpow y (jn + (n : Int)) ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X]) := by simp [List.append_assoc]
    _ ∼ (r0 n, zpow y (jn + (n : Int)) ++ [X] ++ zpow y a ++ [x] ++ zpow y s ++ [X]) := hr0_unrot _

theorem fam28_peel_pos_loop (n p : Nat) (a jn : Int) :
    (r0 n, zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int)) ++ [X]) ∼
    (r0 n, zpow y (jn + ((p * n : Nat) : Int)) ++ [X] ++ zpow y a ++ [x] ++ [X]) := by
  induction p generalizing jn with
  | zero => simp [zpow_zero]; exact ACReach.refl _
  | succ k ih =>
    have hmul1 : ((((k + 1) * (n + 1) : Nat) : Int) : Int) = ((k * (n + 1) : Nat) : Int) + ((n + 1 : Nat) : Int) := by
      have : (k + 1) * (n + 1) = k * (n + 1) + (n + 1) := by rw [Nat.add_mul]; simp
      rw [this]; push_cast; omega
    have hmul2 : jn + (n : Int) + ((k * n : Nat) : Int) = jn + (((k + 1) * n : Nat) : Int) := by
      have : (k + 1) * n = k * n + n := by rw [Nat.add_mul]; simp
      rw [this]; push_cast; omega
    calc (r0 n, zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y ((((k + 1) * (n + 1) : Nat) : Int)) ++ [X])
      _ = (r0 n, zpow y jn ++ [X] ++ zpow y a ++ [x] ++ zpow y (((k * (n + 1) : Nat) : Int) + ((n + 1 : Nat) : Int)) ++ [X]) := by
        rw [hmul1]
      _ ∼ (r0 n, zpow y (jn + (n : Int)) ++ [X] ++ zpow y a ++ [x] ++ zpow y (((k * (n + 1) : Nat) : Int)) ++ [X]) :=
        fam28_peel_pos_step n (((k * (n + 1) : Nat) : Int)) a jn
      _ ∼ (r0 n, zpow y (jn + (n : Int) + ((k * n : Nat) : Int)) ++ [X] ++ zpow y a ++ [x] ++ [X]) :=
        ih (jn + (n : Int))
      _ = (r0 n, zpow y (jn + (((k + 1) * n : Nat) : Int)) ++ [X] ++ zpow y a ++ [x] ++ [X]) := by rw [hmul2]

theorem fam28_base_pos (n p : Nat) (a : Int) :
    MS n ([X, X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int))) ∼ ([x], [y]) := by
  have hrot1 : [X, X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int)) =
      [X] ++ ([X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int))) := by simp [List.append_assoc]
  have hred : zpow y (0 + ((p * n : Nat) : Int)) ++ [X] ++ zpow y a ++ [x] ++ [X] ≈ᶠ
      zpow y (((p * n : Nat) : Int)) ++ [X] ++ zpow y a := by
    calc zpow y (0 + ((p * n : Nat) : Int)) ++ [X] ++ zpow y a ++ [x] ++ [X]
      _ = (zpow y (((p * n : Nat) : Int)) ++ [X] ++ zpow y a) ++ ([x] ++ [X]) := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y (((p * n : Nat) : Int)) ++ [X] ++ zpow y a) ++ [] := feq_app_left _ (FEq.cancel x)
      _ = zpow y (((p * n : Nat) : Int)) ++ [X] ++ zpow y a := by simp
  have hmerge : zpow y a ++ zpow y (((p * n : Nat) : Int)) ≈ᶠ zpow y (a + ((p * n : Nat) : Int)) := feq_zpow_add y _ _
  calc MS n ([X, X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int)))
    _ = (r0 n, [X] ++ ([X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int)))) := by rw [hrot1]; rfl
    _ ∼ (r0 n, ([X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int))) ++ [X]) := ac_rotR _ _ _
    _ = (r0 n, zpow y 0 ++ [X] ++ zpow y a ++ [x] ++ zpow y (((p * (n + 1) : Nat) : Int)) ++ [X]) := by
      simp [zpow_zero, List.append_assoc]
    _ ∼ (r0 n, zpow y (0 + ((p * n : Nat) : Int)) ++ [X] ++ zpow y a ++ [x] ++ [X]) := fam28_peel_pos_loop n p a 0
    _ ∼ (r0 n, zpow y (((p * n : Nat) : Int)) ++ [X] ++ zpow y a) := ac_feqR _ hred
    _ = (r0 n, zpow y (((p * n : Nat) : Int)) ++ ([X] ++ zpow y a)) := by simp [List.append_assoc]
    _ ∼ (r0 n, ([X] ++ zpow y a) ++ zpow y (((p * n : Nat) : Int))) := ac_rotR _ _ _
    _ = (r0 n, [X] ++ (zpow y a ++ zpow y (((p * n : Nat) : Int)))) := by simp
    _ ∼ (r0 n, [X] ++ zpow y (a + ((p * n : Nat) : Int))) := ac_feqR _ (feq_app_left [X] hmerge)
    _ ∼ ([x], [y]) := r0_and_X_zpow_triv n _

-- Master Theorem 28A & 28B: ALL n : Nat, ALL q : Int, ALL a : Int, ALL k : Int!
theorem family_28A_all_4param (n : Nat) (q a k : Int) :
    MS n ([X] ++ zpow y (-k) ++ [X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int))) ∼ ([x], [y]) := by
  have hbase : MS n ([X, X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int))) ∼ ([x], [y]) := by
    by_cases hq : q ≥ 0
    · have heq : q * ((n + 1 : Nat) : Int) = ((q.toNat * (n + 1) : Nat) : Int) := by
        have h1 : (q.toNat : Int) = q := by omega
        push_cast; rw [h1]
      rw [heq]; exact fam28_base_pos n q.toNat a
    · have h1 := fam28_base_pos n (-q).toNat (-a)
      have h2 := sigma_preserves_ac h1
      have h_eq_r1 : sigmaW ([X, X] ++ zpow y (-a) ++ [x] ++ zpow y ((((-q).toNat * (n + 1) : Nat) : Int))) =
          [X, X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int)) := by
        have hqn : -((((-q).toNat * (n + 1) : Nat) : Int)) = q * ((n + 1 : Nat) : Int) := by
          have hq2 : ((-q).toNat : Int) = -q := by omega
          push_cast; rw [hq2, Int.neg_mul, Int.neg_neg]
        rw [sigmaW_append, sigmaW_append, sigmaW_append, sigmaW_zpow_y, sigmaW_zpow_y, hqn]
        simp [Int.neg_neg]
      calc MS n ([X, X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int)))
        _ = (r0 n, sigmaW ([X, X] ++ zpow y (-a) ++ [x] ++ zpow y ((((-q).toNat * (n + 1) : Nat) : Int)))) := by
          rw [h_eq_r1]; rfl
        _ ∼ (sigmaW (r0 n), sigmaW ([X, X] ++ zpow y (-a) ++ [x] ++ zpow y ((((-q).toNat * (n + 1) : Nat) : Int)))) :=
          ACReach.symm (sigmaW_r0_ac n _)
        _ ∼ (sigmaW [x], sigmaW [y]) := h2
        _ = ([x], [Y]) := rfl
        _ ∼ ([x], inv [Y]) := ac_invR [x] [Y]
        _ = ([x], [y]) := rfl
  have htr := transport_lemma_triv n ([X, X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int))) k hbase
  have htau : tauW k ([X, X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int))) ≈ᶠ
      [X] ++ zpow y (-k) ++ [X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int)) := by
    have hmid : zpow y (-k) ++ zpow y a ++ zpow y k ≈ᶠ zpow y a := by
      calc zpow y (-k) ++ zpow y a ++ zpow y k
        _ ≈ᶠ zpow y (-k + a) ++ zpow y k := feq_app_right _ (feq_zpow_add y _ _)
        _ ≈ᶠ zpow y (-k + a + k) := feq_zpow_add y _ _
        _ = zpow y a := by congr 1; omega
    have heq : tauW k ([X, X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int))) =
        ([X] ++ zpow y (-k) ++ [X]) ++ (zpow y (-k) ++ zpow y a ++ zpow y k) ++
        ([x] ++ zpow y (q * ((n + 1 : Nat) : Int))) := by
      simp [tauW_append, tauW, tauL, tauW_zpow_y, List.append_assoc]
    rw [heq]
    simpa [List.append_assoc] using feq_app_left ([X] ++ zpow y (-k) ++ [X])
      (feq_app_right ([x] ++ zpow y (q * ((n + 1 : Nat) : Int))) hmid)
  calc MS n ([X] ++ zpow y (-k) ++ [X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int)))
    _ ∼ MS n (tauW k ([X, X] ++ zpow y a ++ [x] ++ zpow y (q * ((n + 1 : Nat) : Int)))) := ac_feqR _ (FEq.symm htau)
    _ ∼ ([x], [y]) := htr

theorem family_28B_all_4param (n : Nat) (q a k : Int) :
    MS n ([X] ++ zpow y k ++ [X] ++ zpow y (-a) ++ [x] ++ zpow y (-(q * ((n + 1 : Nat) : Int)))) ∼ ([x], [y]) := by
  have h := family_28A_all_4param n (-q) (-a) (-k)
  simpa [Int.neg_mul] using h

-- ============================================================================
-- 3. FAMILY 24A & 24B: 2-PARAMETER UNIVERSAL AK(n) COLLAPSE (ALL n >= 1, ALL k : Int!)
--    (Strengthening Paper Table 1 & ipr_theorems.py from k <= n to ALL k : Int!)
-- ============================================================================

-- Exact 3-mult shift: (r0 n, Y X Y x y^k x) ~ (r0 n, Y X Y x y^{k+1} x) for ALL n : Nat, ALL k : Int!
theorem fam24_shift_k (n : Nat) (k : Int) :
    (r0 n, [Y, X, Y, x] ++ zpow y k ++ [x]) ∼ (r0 n, [Y, X, Y, x] ++ zpow y (k + 1) ++ [x]) := by
  -- r0_inv = X Y^n x y^{n+1}
  have hr0_inv_rot : (r0 n, [Y, X, Y, x] ++ zpow y k ++ [x]) ∼
      ([X] ++ pow Y n ++ [x] ++ pow y (n + 1), [Y, X, Y, x] ++ zpow y k ++ [x]) := by
    have hinv : inv (r0 n) = pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]) := by
      simp [r0, inv_append, List.append_assoc]
    calc (r0 n, [Y, X, Y, x] ++ zpow y k ++ [x])
      _ ∼ (inv (r0 n), [Y, X, Y, x] ++ zpow y k ++ [x]) := ACReach.invL _ _
      _ = (pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]), [Y, X, Y, x] ++ zpow y k ++ [x]) := by rw [hinv]
      _ ∼ (([X] ++ pow Y n ++ [x]) ++ pow y (n + 1), [Y, X, Y, x] ++ zpow y k ++ [x]) := ac_rotL _ _ _
      _ = ([X] ++ pow Y n ++ [x] ++ pow y (n + 1), [Y, X, Y, x] ++ zpow y k ++ [x]) := by simp [List.append_assoc]
  have hr0_from_inv (w : Word) : ([X] ++ pow Y n ++ [x] ++ pow y (n + 1), w) ∼ (r0 n, w) := by
    have hinv : inv (r0 n) = pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]) := by
      simp [r0, inv_append, List.append_assoc]
    calc ([X] ++ pow Y n ++ [x] ++ pow y (n + 1), w)
      _ = (([X] ++ pow Y n ++ [x]) ++ pow y (n + 1), w) := by simp [List.append_assoc]
      _ ∼ (pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]), w) := ac_rotL _ _ _
      _ = (inv (r0 n), w) := by rw [hinv]
      _ ∼ (inv (inv (r0 n)), w) := ACReach.invL _ _
      _ = (r0 n, w) := by simp
  -- Mult 1: (Y X Y x y^k x) * (X Y^n x y^{n+1}) = Y X Y x y^{k-n} x y^{n+1}
  -- Rotate y^{n+1} around: y^{n+1} Y X Y x y^{k-n} x = y^n X Y x y^{k-n} x
  have hm1 : ([Y, X, Y, x] ++ zpow y k ++ [x]) ++ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1)) ≈ᶠ
      ([Y, X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) ++ pow y (n + 1) := by
    have h1 : [x] ++ [X] ≈ᶠ [] := FEq.cancel x
    have h2 : zpow y k ++ pow Y n ≈ᶠ zpow y (k - (n : Int)) := by
      calc zpow y k ++ pow Y n
        _ = zpow y k ++ zpow y (-((n : Int))) := by rw [zpow_y_neg_nat]
        _ ≈ᶠ zpow y (k + -((n : Int))) := feq_zpow_add y _ _
        _ = zpow y (k - (n : Int)) := by rfl
    calc ([Y, X, Y, x] ++ zpow y k ++ [x]) ++ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1))
      _ = ([Y, X, Y, x] ++ zpow y k) ++ ([x] ++ [X]) ++ (pow Y n ++ [x] ++ pow y (n + 1)) := by
        simp [List.append_assoc]
      _ ≈ᶠ ([Y, X, Y, x] ++ zpow y k) ++ [] ++ (pow Y n ++ [x] ++ pow y (n + 1)) :=
        feq_app_right _ (feq_app_left _ h1)
      _ = [Y, X, Y, x] ++ (zpow y k ++ pow Y n) ++ ([x] ++ pow y (n + 1)) := by simp [List.append_assoc]
      _ ≈ᶠ [Y, X, Y, x] ++ zpow y (k - (n : Int)) ++ ([x] ++ pow y (n + 1)) :=
        feq_app_right _ (feq_app_left _ h2)
      _ = ([Y, X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) ++ pow y (n + 1) := by simp [List.append_assoc]
  have hm1_rot : pow y (n + 1) ++ ([Y, X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) ≈ᶠ
      pow y n ++ [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] := by
    have hp : pow y (n + 1) = pow y n ++ [y] := pow_succ_right y n
    calc pow y (n + 1) ++ ([Y, X, Y, x] ++ zpow y (k - (n : Int)) ++ [x])
      _ = pow y n ++ ([y] ++ [Y]) ++ ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) := by
        rw [hp]; simp [List.append_assoc]
      _ ≈ᶠ pow y n ++ [] ++ ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) :=
        feq_app_right _ (feq_app_left _ (FEq.cancel y))
      _ = pow y n ++ [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] := by simp [List.append_assoc]
  -- Mult 2: multiply (y^n X Y x y^{k-n} x) on right by (Y X y^n x Y^n) = rot(r0 n)!
  --   Wait: r0 n = X y^n x Y^{n+1} = (X y^n x Y^n) ++ [Y], rot -> [Y] ++ X y^n x Y^n!
  --   Product: (y^n X Y x y^{k-n} x) ++ ([Y] ++ X y^n x Y^n) ... wait: x Y doesn't cancel!
  --   Better: rotate y^n to (y^{n-1} ... y), OR just multiply (y^n X Y x y^{k-n} x) on RIGHT by r0_rot = Y^{n+1} X y^n x?
  --   No: rotate (y^n X Y x y^{k-n} x) -> (X Y x y^{k-n} x y^n) -> multiply by (Y^{n+1} X y^n x)!!
  --   LOOK HOW CLEAN THAT IS (works even for n = 0!!):
  --     (X Y x y^{k-n} x y^n) ++ (Y^{n+1} X y^n x)
  --     = X Y x y^{k-n} x Y X y^n x   (since y^n Y^{n+1} = Y!!)
  --     Now rotate (X Y x) to the RIGHT!!
  --     = y^{k-n} x Y X y^n x X Y x
  --     = y^{k-n} x Y X y^n Y x        (since x X = 1!!)
  --     = y^{k-n} x Y X y^{n-1} x      (using zpow y (n - 1) so it works for ALL n >= 0!!)
  --   Mult 3: multiply (y^{k-n} x Y X y^{n-1} x) by (X Y^n x y^{n+1}) = inv(r0 n)!
  --     = y^{k-n} x Y X y^{n-1} (x X) Y^n x y^{n+1}
  --     = y^{k-n} x Y X Y x y^{n+1}    (since y^{n-1} Y^n = Y!!)
  --     Rotate y^{n+1} to front: y^{n+1} y^{k-n} x Y X Y x = y^{k+1} x Y X Y x!
  --     Rotate [x, Y, X, Y] -> [Y, X, Y, x] ++ y^{k+1} ++ [x]?!
  --     WAIT: y^{k+1} x Y X Y x rotated = Y X Y x y^{k+1} x !! EXACT MATCH!!
  have hm2 : ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) ++
      (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ≈ᶠ
      ([X, Y, x]) ++ (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n ++ [x]) := by
    have hyn : pow y n ++ pow Y (n + 1) ≈ᶠ [Y] := by
      have hp : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
      calc pow y n ++ pow Y (n + 1)
        _ = (pow y n ++ pow Y n) ++ [Y] := by rw [hp, List.append_assoc]
        _ ≈ᶠ [] ++ [Y] := feq_app_right [Y] (feq_pow_cancel_eq y n)
        _ = [Y] := rfl
    calc ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) ++
          (pow Y (n + 1) ++ [X] ++ pow y n ++ [x])
      _ = ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) ++ (pow y n ++ pow Y (n + 1)) ++
          ([X] ++ pow y n ++ [x]) := by simp [List.append_assoc]
      _ ≈ᶠ ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) ++ [Y] ++ ([X] ++ pow y n ++ [x]) :=
        feq_app_right _ (feq_app_left _ hyn)
      _ = [X, Y, x] ++ (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n ++ [x]) := by
        simp [List.append_assoc]
  have hm2_red : (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n ++ [x]) ++ [X, Y, x] ≈ᶠ
      zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x] := by
    have h1 : [x] ++ [X] ≈ᶠ [] := FEq.cancel x
    have h2 : pow y n ++ [Y] ≈ᶠ zpow y ((n : Int) - 1) := by
      calc pow y n ++ [Y]
        _ = zpow y ((n : Int)) ++ zpow y (-1) := by rw [zpow_y_nat]; rfl
        _ ≈ᶠ zpow y ((n : Int) + -1) := feq_zpow_add y _ _
        _ = zpow y ((n : Int) - 1) := by rfl
    calc (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n ++ [x]) ++ [X, Y, x]
      _ = (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n) ++ ([x] ++ [X]) ++ [Y, x] := by
        simp [List.append_assoc]
      _ ≈ᶠ (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n) ++ [] ++ [Y, x] :=
        feq_app_right _ (feq_app_left _ h1)
      _ = (zpow y (k - (n : Int)) ++ [x, Y, X]) ++ (pow y n ++ [Y]) ++ [x] := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y (k - (n : Int)) ++ [x, Y, X]) ++ zpow y ((n : Int) - 1) ++ [x] :=
        feq_app_right _ (feq_app_left _ h2)
      _ = zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x] := by
        simp [List.append_assoc]
  have hm3 : (zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x]) ++
      ([X] ++ pow Y n ++ [x] ++ pow y (n + 1)) ≈ᶠ
      (zpow y (k - (n : Int)) ++ [x, Y, X, Y, x]) ++ pow y (n + 1) := by
    have h1 : [x] ++ [X] ≈ᶠ [] := FEq.cancel x
    have h2 : zpow y ((n : Int) - 1) ++ pow Y n ≈ᶠ [Y] := by
      calc zpow y ((n : Int) - 1) ++ pow Y n
        _ = zpow y ((n : Int) - 1) ++ zpow y (-((n : Int))) := by rw [zpow_y_neg_nat]
        _ ≈ᶠ zpow y ((n : Int) - 1 + -((n : Int))) := feq_zpow_add y _ _
        _ = zpow y (-1) := by congr 1; omega
        _ = [Y] := rfl
    calc (zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x]) ++
          ([X] ++ pow Y n ++ [x] ++ pow y (n + 1))
      _ = (zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1)) ++ ([x] ++ [X]) ++
          (pow Y n ++ [x] ++ pow y (n + 1)) := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1)) ++ [] ++
          (pow Y n ++ [x] ++ pow y (n + 1)) := feq_app_right _ (feq_app_left _ h1)
      _ = (zpow y (k - (n : Int)) ++ [x, Y, X]) ++ (zpow y ((n : Int) - 1) ++ pow Y n) ++
          ([x] ++ pow y (n + 1)) := by simp [List.append_assoc]
      _ ≈ᶠ (zpow y (k - (n : Int)) ++ [x, Y, X]) ++ [Y] ++ ([x] ++ pow y (n + 1)) :=
        feq_app_right _ (feq_app_left _ h2)
      _ = (zpow y (k - (n : Int)) ++ [x, Y, X, Y, x]) ++ pow y (n + 1) := by simp [List.append_assoc]
  have hm3_rot : pow y (n + 1) ++ zpow y (k - (n : Int)) ≈ᶠ zpow y (k + 1) := by
    calc pow y (n + 1) ++ zpow y (k - (n : Int))
      _ = zpow y (((n + 1 : Nat) : Int)) ++ zpow y (k - (n : Int)) := by rw [zpow_y_nat]
      _ ≈ᶠ zpow y (((n + 1 : Nat) : Int) + (k - (n : Int))) := feq_zpow_add y _ _
      _ = zpow y (k + 1) := by congr 1; omega
  have hr0_to_Y : (r0 n, [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) ∼
      (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) := by
    have heq : r0 n = ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1) := by simp [r0, List.append_assoc]
    rw [heq]
    simpa [List.append_assoc] using ac_rotL ([X] ++ pow y n ++ [x]) (pow Y (n + 1)) _
  have hr0_from_Y (w : Word) : (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], w) ∼ (r0 n, w) := by
    have heq : r0 n = ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1) := by simp [r0, List.append_assoc]
    rw [heq]
    simpa [List.append_assoc] using ac_rotL (pow Y (n + 1)) ([X] ++ pow y n ++ [x]) w
  calc (r0 n, [Y, X, Y, x] ++ zpow y k ++ [x])
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1), [Y, X, Y, x] ++ zpow y k ++ [x]) := hr0_inv_rot
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         ([Y, X, Y, x] ++ zpow y k ++ [x]) ++ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1))) := ac_mulRR _ _
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         ([Y, X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) ++ pow y (n + 1)) := ac_feqR _ hm1
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         pow y (n + 1) ++ ([Y, X, Y, x] ++ zpow y (k - (n : Int)) ++ [x])) := ac_rotR _ _ _
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         pow y n ++ [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) := ac_feqR _ hm1_rot
    _ = ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         pow y n ++ ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x])) := by simp [List.append_assoc]
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x]) ++ pow y n) := ac_rotR _ _ _
    _ = ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) := by simp [List.append_assoc]
    _ ∼ (r0 n, [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) := hr0_from_inv _
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         [X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) := hr0_to_Y
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         ([X, Y, x] ++ zpow y (k - (n : Int)) ++ [x] ++ pow y n) ++
         (pow Y (n + 1) ++ [X] ++ pow y n ++ [x])) := ac_mulRR _ _
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         [X, Y, x] ++ (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n ++ [x])) := ac_feqR _ hm2
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         (zpow y (k - (n : Int)) ++ [x, Y, X] ++ pow y n ++ [x]) ++ [X, Y, x]) := ac_rotR _ _ _
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x]) := ac_feqR _ hm2_red
    _ ∼ (r0 n, zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x]) := hr0_from_Y _
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x]) := by
      -- reuse inv rotation on r0 n
      have hinv : inv (r0 n) = pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]) := by
        simp [r0, inv_append, List.append_assoc]
      calc (r0 n, zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x])
        _ ∼ (inv (r0 n), _) := ACReach.invL _ _
        _ = (pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]), _) := by rw [hinv]
        _ ∼ (([X] ++ pow Y n ++ [x]) ++ pow y (n + 1), _) := ac_rotL _ _ _
        _ = ([X] ++ pow Y n ++ [x] ++ pow y (n + 1), _) := by simp [List.append_assoc]
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         (zpow y (k - (n : Int)) ++ [x, Y, X] ++ zpow y ((n : Int) - 1) ++ [x]) ++
         ([X] ++ pow Y n ++ [x] ++ pow y (n + 1))) := ac_mulRR _ _
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         (zpow y (k - (n : Int)) ++ [x, Y, X, Y, x]) ++ pow y (n + 1)) := ac_feqR _ hm3
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         pow y (n + 1) ++ (zpow y (k - (n : Int)) ++ [x, Y, X, Y, x])) := ac_rotR _ _ _
    _ = ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         (pow y (n + 1) ++ zpow y (k - (n : Int))) ++ [x, Y, X, Y, x]) := by simp [List.append_assoc]
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         zpow y (k + 1) ++ [x, Y, X, Y, x]) := ac_feqR _ (feq_app_right _ hm3_rot)
    _ = ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         (zpow y (k + 1) ++ [x]) ++ [Y, X, Y, x]) := by simp [List.append_assoc]
    _ ∼ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         [Y, X, Y, x] ++ (zpow y (k + 1) ++ [x])) := ac_rotR _ _ _
    _ = ([X] ++ pow Y n ++ [x] ++ pow y (n + 1),
         [Y, X, Y, x] ++ zpow y (k + 1) ++ [x]) := by simp [List.append_assoc]
    _ ∼ (r0 n, [Y, X, Y, x] ++ zpow y (k + 1) ++ [x]) := hr0_from_inv _

theorem fam24_shift_any (n : Nat) (k : Int) :
    (r0 n, [Y, X, Y, x] ++ zpow y k ++ [x]) ∼ (r0 n, [Y, X, Y, x, y, x]) := by
  have hup (d : Nat) : ∀ j : Int,
      (r0 n, [Y, X, Y, x] ++ zpow y j ++ [x]) ∼ (r0 n, [Y, X, Y, x] ++ zpow y (j + (d : Int)) ++ [x]) := by
    induction d with
    | zero => intro j; simp; exact ACReach.refl _
    | succ m ih =>
      intro j
      have h1 : j + ((m + 1 : Nat) : Int) = (j + 1) + (m : Int) := by omega
      rw [h1]
      exact ACReach.trans (fam24_shift_k n j) (ih (j + 1))
  by_cases hk : k ≤ 1
  · have hd : k + (((1 - k).toNat : Nat) : Int) = 1 := by omega
    have h1 := hup (1 - k).toNat k
    rw [hd] at h1
    simpa [zpow_one, List.append_assoc] using h1
  · have hd : 1 + (((k - 1).toNat : Nat) : Int) = k := by omega
    have h1 := hup (k - 1).toNat 1
    rw [hd] at h1
    exact ACReach.symm (by simpa [zpow_one, List.append_assoc] using h1)

def akRel : Word := [x, y, x, Y, X, Y]
def akRelRot : Word := [X, Y, x, y, x, Y]

theorem family_2_step (n k m : Nat) :
    (akRelRot, [y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m + 1) ++ [x]) ∼
    (akRelRot, [y] ++ pow x (k + 1) ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) := by
  have hf1 : ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m + 1) ++ [x]) ++ akRelRot ≈ᶠ
             ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) ++ [y, x, Y] :=
    calc ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m + 1) ++ [x]) ++ akRelRot
      _ = ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [y]) ++ [x, X] ++ [Y, x, y, x, Y] := by
        rw [pow_succ_right y m]; simp [akRelRot, List.append_assoc]
      _ ≈ᶠ ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [y]) ++ [Y, x, y, x, Y] :=
        feq_cancel_mid _ _ x
      _ = ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m) ++ [y, Y] ++ [x, y, x, Y] := by
        simp [List.append_assoc]
      _ ≈ᶠ ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m) ++ [x, y, x, Y] :=
        feq_cancel_mid _ _ y
      _ = ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) ++ [y, x, Y] := by
        simp [List.append_assoc]
  have hf2 : [y, x, Y] ++ ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) ≈ᶠ
             [y] ++ pow x (k + 1) ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x] :=
    calc [y, x, Y] ++ ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x])
      _ = [y, x] ++ [Y, y] ++ (pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [y, x] ++ (pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) :=
        feq_cancel_mid_bar _ _ y
      _ = [y] ++ pow x (k + 1) ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x] := by
        simp [pow, List.append_assoc]
  calc (akRelRot, [y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m + 1) ++ [x])
    _ ∼ (akRelRot, ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m + 1) ++ [x]) ++ akRelRot) := ac_mulRR _ _
    _ ∼ (akRelRot, ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) ++ [y, x, Y]) := ac_feqR _ hf1
    _ ∼ (akRelRot, [y, x, Y] ++ ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x])) := ac_rotR _ _ _
    _ ∼ (akRelRot, [y] ++ pow x (k + 1) ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) := ac_feqR _ hf2

theorem family_2_loop (n : Nat) : ∀ m k,
    (akRelRot, [y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) ∼
    (akRelRot, [y] ++ pow x (k + m) ++ pow Y (n + 2) ++ [X, x]) := by
  intro m
  induction m with
  | zero => intro k; simp; exact ACReach.refl _
  | succ m' ih =>
    intro k
    have h1 := family_2_step n k m'
    have h2 := ih (k + 1)
    have hadd : k + 1 + m' = k + (m' + 1) := by omega
    rw [hadd] at h2
    exact ACReach.trans h1 h2

theorem fam2_ak_bridge (n : Nat) (hn : n ≥ 1) : (r0 n, [x, y, x, Y, X, Y]) ∼ AK n := by
  have hnm1 : (n - 1) + 1 = n := by omega
  have hf1 : (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ akRelRot ≈ᶠ
             (pow Y (n + 1) ++ [X] ++ pow y (n - 1) ++ [x]) ++ [y, x, Y] :=
    calc (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ akRelRot
      _ = (pow Y (n + 1) ++ [X] ++ pow y ((n - 1) + 1) ++ [x]) ++ akRelRot := by rw [hnm1]
      _ = (pow Y (n + 1) ++ [X] ++ pow y (n - 1) ++ [y]) ++ [x, X] ++ [Y, x, y, x, Y] := by
        rw [pow_succ_right y (n - 1)]; simp [akRelRot, List.append_assoc]
      _ ≈ᶠ (pow Y (n + 1) ++ [X] ++ pow y (n - 1) ++ [y]) ++ [Y, x, y, x, Y] := feq_cancel_mid _ _ x
      _ = (pow Y (n + 1) ++ [X] ++ pow y (n - 1)) ++ [y, Y] ++ [x, y, x, Y] := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (n + 1) ++ [X] ++ pow y (n - 1)) ++ [x, y, x, Y] := feq_cancel_mid _ _ y
      _ = (pow Y (n + 1) ++ [X] ++ pow y (n - 1) ++ [x]) ++ [y, x, Y] := by simp [List.append_assoc]
  have hf2 : [y, x, Y] ++ (pow Y (n + 1) ++ [X] ++ pow y (n - 1) ++ [x]) =
             [y] ++ pow x 1 ++ pow Y (n + 2) ++ [X] ++ pow y (n - 1) ++ [x] := by
    simp [pow, List.append_assoc]
  have hloop := family_2_loop n (n - 1) 1
  have hadd : 1 + (n - 1) = n := by omega
  rw [hadd] at hloop
  have hf3 : [y] ++ pow x n ++ pow Y (n + 2) ++ [X, x] ≈ᶠ [y] ++ (pow x n ++ pow Y (n + 2)) :=
    calc [y] ++ pow x n ++ pow Y (n + 2) ++ [X, x]
      _ = ([y] ++ pow x n ++ pow Y (n + 2)) ++ [X, x] ++ [] := by simp [List.append_assoc]
      _ ≈ᶠ ([y] ++ pow x n ++ pow Y (n + 2)) ++ [] := feq_cancel_mid_bar _ [] x
      _ = [y] ++ (pow x n ++ pow Y (n + 2)) := by simp
  have hf4 : (pow x n ++ pow Y (n + 2)) ++ [y] ≈ᶠ pow x n ++ pow Y (n + 1) :=
    calc (pow x n ++ pow Y (n + 2)) ++ [y]
      _ = (pow x n ++ pow Y (n + 1)) ++ [Y, y] ++ [] := by
        rw [pow_succ_right Y (n + 1)]; simp [List.append_assoc]
      _ ≈ᶠ (pow x n ++ pow Y (n + 1)) ++ [] := feq_cancel_mid_bar _ [] y
      _ = pow x n ++ pow Y (n + 1) := by simp
  calc (r0 n, [x, y, x, Y, X, Y])
    _ ∼ (akRel, r0 n) := ACReach.swap _ _
    _ = ([x, y, x, Y] ++ [X, Y], r0 n) := rfl
    _ ∼ ([X, Y] ++ [x, y, x, Y], r0 n) := ac_rotL _ _ _
    _ = (akRelRot, ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := by simp [akRelRot, r0, List.append_assoc]
    _ ∼ (akRelRot, pow Y (n + 1) ++ ([X] ++ pow y n ++ [x])) := ac_rotR _ _ _
    _ = (akRelRot, pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by simp [List.append_assoc]
    _ ∼ (akRelRot, (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ akRelRot) := ac_mulRR _ _
    _ ∼ (akRelRot, (pow Y (n + 1) ++ [X] ++ pow y (n - 1) ++ [x]) ++ [y, x, Y]) := ac_feqR _ hf1
    _ ∼ (akRelRot, [y, x, Y] ++ (pow Y (n + 1) ++ [X] ++ pow y (n - 1) ++ [x])) := ac_rotR _ _ _
    _ = (akRelRot, [y] ++ pow x 1 ++ pow Y (n + 2) ++ [X] ++ pow y (n - 1) ++ [x]) := by rw [hf2]
    _ ∼ (akRelRot, [y] ++ pow x n ++ pow Y (n + 2) ++ [X, x]) := hloop
    _ ∼ (akRelRot, [y] ++ (pow x n ++ pow Y (n + 2))) := ac_feqR _ hf3
    _ ∼ (akRelRot, (pow x n ++ pow Y (n + 2)) ++ [y]) := ac_rotR _ _ _
    _ ∼ (akRelRot, pow x n ++ pow Y (n + 1)) := ac_feqR _ hf4
    _ = ([X, Y] ++ [x, y, x, Y], pow x n ++ pow Y (n + 1)) := rfl
    _ ∼ ([x, y, x, Y] ++ [X, Y], pow x n ++ pow Y (n + 1)) := ac_rotL _ _ _
    _ = AK n := rfl

-- Master Theorem 24A: MS(n, X Y^k X y x y) ~ AK(n) for ALL n >= 1, ALL k : Int!
theorem family_24A_all_nk (n : Nat) (hn : n ≥ 1) (k : Int) :
    MS n ([X] ++ zpow y (-k) ++ [X, y, x, y]) ∼ AK n := by
  have hinv1 : inv ([X] ++ zpow y (-k) ++ [X, y, x, y]) = [Y, X, Y, x] ++ zpow y k ++ [x] := by
    simp [inv_append, inv_zpow_eq]
  have hinv2 : inv ([Y, X, Y, x, y, x]) = [X, Y, X, y, x, y] := rfl
  calc MS n ([X] ++ zpow y (-k) ++ [X, y, x, y])
    _ ∼ (r0 n, inv ([X] ++ zpow y (-k) ++ [X, y, x, y])) := ac_invR _ _
    _ = (r0 n, [Y, X, Y, x] ++ zpow y k ++ [x]) := by rw [hinv1]
    _ ∼ (r0 n, [Y, X, Y, x, y, x]) := fam24_shift_any n k
    _ ∼ (r0 n, inv [Y, X, Y, x, y, x]) := ac_invR _ _
    _ = (r0 n, [X, Y, X] ++ [y, x, y]) := by rw [hinv2]; rfl
    _ ∼ (r0 n, [y, x, y] ++ [X, Y, X]) := ac_rotR _ _ _
    _ = (r0 n, [y, x, y, X, Y, X]) := rfl
    _ ∼ (r0 n, [x, y, x, Y, X, Y]) := by
      -- inv([y, x, y, X, Y, X]) = [x, y, x, Y, X, Y]!
      exact ac_invR _ _
    _ ∼ AK n := fam2_ak_bridge n hn

-- Master Theorem 24B: MS(n, X y^k X Y x Y) ~ AK(n)^sigma for ALL n >= 1, ALL k : Int!
theorem family_24B_all_nk (n : Nat) (hn : n ≥ 1) (k : Int) :
    MS n ([X] ++ zpow y k ++ [X, Y, x, Y]) ∼ AKsig n := by
  have h1 := sigma_preserves_ac (family_24A_all_nk n hn k)
  have h_r1 : sigmaW ([X] ++ zpow y (-k) ++ [X, y, x, y]) = [X] ++ zpow y k ++ [X, Y, x, Y] := by
    have hz : sigmaW (zpow y (-k)) = zpow y k := by
      rw [sigmaW_zpow]; simp only [sigmaL_y]
      unfold zpow
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk : k ≥ 0
        · have hnk : ¬ (-k ≥ 0) := by omega
          have htn : (-(-k)).toNat = k.toNat := by omega
          simp only [hk, hnk, ↓reduceIte, bar_Y, htn]
        · have hnk : -k ≥ 0 := by omega
          simp only [hk, hnk, ↓reduceIte, bar_y]
    simp [sigmaW_append, hz]
  have h_ak : (sigmaW (AK n).1, sigmaW (AK n).2) = AKsig n := by
    simp [AK, AKsig, sigmaW_append, sigmaW_pow]
  calc MS n ([X] ++ zpow y k ++ [X, Y, x, Y])
    _ = (r0 n, sigmaW ([X] ++ zpow y (-k) ++ [X, y, x, y])) := by rw [h_r1]; rfl
    _ ∼ (sigmaW (r0 n), sigmaW ([X] ++ zpow y (-k) ++ [X, y, x, y])) := ACReach.symm (sigmaW_r0_ac n _)
    _ ∼ (sigmaW (AK n).1, sigmaW (AK n).2) := h1
    _ = AKsig n := h_ak

#print axioms fam24_shift_k
#print axioms family_24A_all_nk
#print axioms family_24B_all_nk
#print axioms family_27A_all_4param
#print axioms family_27B_all_4param
#print axioms family_28A_all_4param
#print axioms family_28B_all_4param

end HyperFactoredACMultiParam
