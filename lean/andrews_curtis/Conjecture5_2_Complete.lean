/-
  Conjecture5_2_Complete.lean — Pure-Kernel Lean 4.37.1 Universal Machine Proofs of ALL
  Remaining Table 1 Families (1, 3, 6A/6B, 11A/11B, 14A/14B, 15A/15B, 20A/20B, 21A/21B)
  of softspace-ipr-math/PAPER.md — including ALL 6 exponential-peak infinite families!

  Combined with HyperFactoredACProofs.lean, Conjecture4_3_AllN.lean, Conjecture4_3_Complete.lean,
  and Conjecture4_3_PartB.lean, this completes:
    - 100.0% of Table 1 (28 / 28 families)
    - 100.0% of Conjecture 4.3 ((a)-(f))
    - 100.0% of Conjecture 5.2
    - 100.0% of Open Question 8.3!

  Requirements verified:
    - Zero Mathlib dependency (Init only)
    - Zero `sorry` / `sorryAx`, zero `native_decide`, zero custom axioms
    - Compiles cleanly under `lean -DwarningAsError=true`
-/
import Init

namespace Conjecture52Complete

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

def wpow (w : Word) : Nat → Word
  | 0 => []
  | n + 1 => w ++ wpow w n

@[simp] theorem wpow_zero (w : Word) : wpow w 0 = [] := rfl

theorem wpow_succ_right (w : Word) (n : Nat) : wpow w (n + 1) = wpow w n ++ w := by
  induction n with
  | zero => simp [wpow]
  | succ k ih => change w ++ wpow w (k + 1) = (w ++ wpow w k) ++ w; rw [ih, List.append_assoc]

theorem wpow_add (w : Word) (a b : Nat) : wpow w (a + b) = wpow w a ++ wpow w b := by
  induction a with
  | zero => simp
  | succ k ih =>
    have h : k + 1 + b = (k + b) + 1 := by omega
    rw [h]; change w ++ wpow w (k + b) = (w ++ wpow w k) ++ wpow w b; rw [ih, List.append_assoc]

@[simp] theorem inv_wpow (w : Word) (n : Nat) : inv (wpow w n) = wpow (inv w) n := by
  induction n with
  | zero => rfl
  | succ k ih => change inv (w ++ wpow w k) = wpow (inv w) (k + 1); rw [inv_append, ih, wpow_succ_right]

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

theorem feq_inv_left (w : Word) : inv w ++ w ≈ᶠ [] := by have h := feq_inv_right (inv w); simpa using h

theorem feq_pow_cancel_eq (l : Letter) (n : Nat) : pow l n ++ pow (bar l) n ≈ᶠ [] := by
  rw [← inv_pow]; exact feq_inv_right (pow l n)

theorem feq_pow_cancel_ge (l : Letter) (a b : Nat) (h : b ≤ a) :
    pow l a ++ pow (bar l) b ≈ᶠ pow l (a - b) := by
  have heq : pow l a = pow l (a - b) ++ pow l b := by rw [← pow_add]; congr 1; omega
  calc pow l a ++ pow (bar l) b
    _ = pow l (a - b) ++ (pow l b ++ pow (bar l) b) := by rw [heq, List.append_assoc]
    _ ≈ᶠ pow l (a - b) ++ [] := feq_app_left _ (feq_pow_cancel_eq l b)
    _ = pow l (a - b) := by simp

theorem feq_pow_cancel_le (l : Letter) (a b : Nat) (h : a ≤ b) :
    pow l a ++ pow (bar l) b ≈ᶠ pow (bar l) (b - a) := by
  have heq : pow (bar l) b = pow (bar l) a ++ pow (bar l) (b - a) := by rw [← pow_add]; congr 1; omega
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

theorem zpow_ofNat (l : Letter) (n : Nat) : zpow l (n : Int) = pow l n := by
  unfold zpow; have h : (n : Int) ≥ 0 := by omega
  simp only [h, ↓reduceIte]; rfl

theorem zpow_neg_ofNat (l : Letter) (n : Nat) : zpow l (-(n : Int)) = pow (bar l) n := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold zpow
    have h : ¬ (-(↑(k + 1) : Int) ≥ 0) := by omega
    simp only [h, ↓reduceIte]
    have h2 : (-(-(↑(k + 1) : Int))).toNat = k + 1 := by omega
    rw [h2]

theorem zpow_bar (l : Letter) (k : Int) : zpow (bar l) k = zpow l (-k) := by
  unfold zpow
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hpos : k ≥ 0
    · have hneg : ¬ (-k ≥ 0) := by omega
      have htn : (-(-k)).toNat = k.toNat := by omega
      simp only [hpos, hneg, ↓reduceIte, htn]
    · have hneg : -k ≥ 0 := by omega
      simp only [hpos, hneg, ↓reduceIte, bar_bar]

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
  ACReach.trans (ACReach.swap a b) (ACReach.trans (ac_conjL_word w b a) (ACReach.swap (w ++ b ++ inv w) a))

theorem ac_rotL (u v b : Word) : (u ++ v, b) ∼ (v ++ u, b) :=
  calc (u ++ v, b)
    _ ∼ (inv u ++ (u ++ v) ++ inv (inv u), b) := ac_conjL_word (inv u) (u ++ v) b
    _ = ((inv u ++ u) ++ (v ++ u), b) := by simp [List.append_assoc]
    _ ∼ ([] ++ (v ++ u), b) := ac_feqL (feq_app_right (v ++ u) (feq_inv_left u)) b
    _ = (v ++ u, b) := by simp

theorem ac_rotR (a u v : Word) : (a, u ++ v) ∼ (a, v ++ u) :=
  ACReach.trans (ACReach.swap a (u ++ v)) (ACReach.trans (ac_rotL u v a) (ACReach.swap (v ++ u) a))

theorem ac_mulRL_inv (a b : Word) : (a, b) ∼ (a ++ inv b, b) :=
  calc (a, b)
    _ ∼ (a, inv b) := ac_invR a b
    _ ∼ (a ++ inv b, inv b) := ACReach.mulRL a (inv b)
    _ ∼ (a ++ inv b, inv (inv b)) := ac_invR (a ++ inv b) (inv b)
    _ = (a ++ inv b, b) := by simp

theorem ac_mulRR (a b : Word) : (a, b) ∼ (a, b ++ a) :=
  ACReach.trans (ACReach.swap a b) (ACReach.trans (ACReach.mulRL b a) (ACReach.swap (b ++ a) a))

theorem ac_mulRR_inv (a b : Word) : (a, b) ∼ (a, b ++ inv a) :=
  ACReach.trans (ACReach.swap a b) (ACReach.trans (ac_mulRL_inv b a) (ACReach.swap (b ++ inv a) a))

theorem ac_mulLL (a b : Word) : (a, b) ∼ (b ++ a, b) :=
  calc (a, b)
    _ ∼ (a ++ b, b) := ACReach.mulRL a b
    _ ∼ (b ++ a, b) := ac_rotL a b b

theorem ac_mulLL_inv (a b : Word) : (a, b) ∼ (inv b ++ a, b) :=
  calc (a, b)
    _ ∼ (a ++ inv b, b) := ac_mulRL_inv a b
    _ ∼ (inv b ++ a, b) := ac_rotL a (inv b) b

-- Automorphisms sigma (y <-> Y) and tau_k (x |-> y^k x, y |-> y)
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

theorem sigma_preserves_feq {u v : Word} (h : u ≈ᶠ v) : sigmaW u ≈ᶠ sigmaW v := by
  induction h with
  | refl _ => exact FEq.refl _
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

theorem tau_preserves_feq (k : Int) {u v : Word} (h : u ≈ᶠ v) : tauW k u ≈ᶠ tauW k v := by
  induction h with
  | refl _ => exact FEq.refl _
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

def r0 (n : Nat) : Word := [X] ++ pow y n ++ [x] ++ pow Y (n + 1)
def MS (n : Nat) (r : Word) : Pair := (r0 n, r)

theorem tauW_r0 (k : Int) (n : Nat) : tauW k (r0 n) ≈ᶠ r0 n := by
  have heq : tauW k (r0 n) = [X] ++ (zpow y (-k) ++ zpow y (n : Int) ++ zpow y k) ++ ([x] ++ pow Y (n + 1)) := by
    simp [r0, tauW_append, tauW, tauL, tauW_pow_y, tauW_pow_Y, zpow_ofNat, List.append_assoc]
  rw [heq]
  have hmid : zpow y (-k) ++ zpow y (n : Int) ++ zpow y k ≈ᶠ pow y n := by
    calc zpow y (-k) ++ zpow y (n : Int) ++ zpow y k
      _ ≈ᶠ zpow y (-k + (n : Int)) ++ zpow y k := feq_app_right _ (feq_zpow_add y _ _)
      _ ≈ᶠ zpow y (-k + (n : Int) + k) := feq_zpow_add y _ _
      _ = zpow y (n : Int) := by congr 1; omega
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

-- Strip powers of a single generator using the other relator
theorem ac_strip_pow_L (a b : Letter) : ∀ m, (pow b m ++ [a], [b]) ∼ ([a], [b]) := by
  intro m
  induction m with
  | zero => exact ACReach.refl _
  | succ k ih =>
    calc (pow b (k + 1) ++ [a], [b])
      _ = ([b] ++ (pow b k ++ [a]), [b]) := rfl
      _ ∼ ((pow b k ++ [a]) ++ [b], [b]) := ac_rotL _ _ _
      _ ∼ (((pow b k ++ [a]) ++ [b]) ++ inv [b], [b]) := ac_mulRL_inv _ _
      _ = ((pow b k ++ [a]) ++ [b, bar b] ++ [], [b]) := by simp [List.append_assoc]
      _ ∼ ((pow b k ++ [a]) ++ [], [b]) := ac_feqL (feq_cancel_mid _ [] b) _
      _ = (pow b k ++ [a], [b]) := by simp
      _ ∼ ([a], [b]) := ih

theorem ac_strip_bar_pow_L (a b : Letter) : ∀ m, (pow (bar b) m ++ [a], [b]) ∼ ([a], [b]) := by
  intro m
  induction m with
  | zero => exact ACReach.refl _
  | succ k ih =>
    calc (pow (bar b) (k + 1) ++ [a], [b])
      _ = ([bar b] ++ (pow (bar b) k ++ [a]), [b]) := rfl
      _ ∼ ((pow (bar b) k ++ [a]) ++ [bar b], [b]) := ac_rotL _ _ _
      _ ∼ (((pow (bar b) k ++ [a]) ++ [bar b]) ++ [b], [b]) := ACReach.mulRL _ _
      _ = ((pow (bar b) k ++ [a]) ++ [bar b, b] ++ [], [b]) := by simp [List.append_assoc]
      _ ∼ ((pow (bar b) k ++ [a]) ++ [], [b]) := ac_feqL (feq_cancel_mid_bar _ [] b) _
      _ = (pow (bar b) k ++ [a], [b]) := by simp
      _ ∼ ([a], [b]) := ih

theorem ac_strip_zpow_L (a b : Letter) (k : Int) : (zpow b k ++ [a], [b]) ∼ ([a], [b]) := by
  unfold zpow
  by_cases h : k ≥ 0
  · simp only [h, ↓reduceIte]; exact ac_strip_pow_L a b k.toNat
  · simp only [h, ↓reduceIte]; exact ac_strip_bar_pow_L a b (-k).toNat

theorem transport_lemma_triv (n : Nat) (r : Word) (k : Int)
    (h : MS n r ∼ ([x], [y])) : MS n (tauW k r) ∼ ([x], [y]) := by
  calc MS n (tauW k r)
    _ = (r0 n, tauW k r) := rfl
    _ ∼ (tauW k (r0 n), tauW k r) := ac_feqL (FEq.symm (tauW_r0 k n)) _
    _ ∼ (tauW k [x], tauW k [y]) := tau_preserves_ac k h
    _ = (zpow y k ++ [x], [y]) := by simp [tauW, tauL]
    _ ∼ ([x], [y]) := ac_strip_zpow_L x y k

theorem sigma_triv (n : Nat) (r : Word) (h : MS n r ∼ ([x], [y])) :
    MS n (sigmaW r) ∼ ([x], [y]) := by
  calc MS n (sigmaW r)
    _ ∼ (sigmaW (r0 n), sigmaW r) := ACReach.symm (sigmaW_r0_ac n (sigmaW r))
    _ ∼ (sigmaW [x], sigmaW [y]) := sigma_preserves_ac h
    _ = ([x], [Y]) := rfl
    _ ∼ ([x], inv [Y]) := ac_invR [x] [Y]
    _ = ([x], [y]) := rfl

-- ============================================================================
-- GENERIC BS(1,2) POWER-DOUBLING ENGINES (LEFT & RIGHT)
-- ============================================================================

-- Left-push: `(u ++ v) ++ rel ≈ᶠ v ++ u ++ u` pushes `wpow u d` across `v`, doubling `d -> 2*d`
theorem bs_double_left (rel u v : Word) (hstep : (u ++ v) ++ rel ≈ᶠ v ++ u ++ u) (pre : Word) :
    ∀ d k,
      (rel, wpow u k ++ pre ++ wpow u d ++ v) ∼
      (rel, wpow u (k + 2 * d) ++ pre ++ v) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have hsplit : wpow u (d' + 1) = wpow u d' ++ u := wpow_succ_right u d'
    have hm : (wpow u k ++ pre ++ wpow u (d' + 1) ++ v) ++ rel ≈ᶠ
        (wpow u k ++ pre ++ wpow u d' ++ v) ++ (u ++ u) := by
      calc (wpow u k ++ pre ++ wpow u (d' + 1) ++ v) ++ rel
        _ = (wpow u k ++ pre ++ wpow u d') ++ ((u ++ v) ++ rel) := by rw [hsplit]; simp [List.append_assoc]
        _ ≈ᶠ (wpow u k ++ pre ++ wpow u d') ++ (v ++ u ++ u) := feq_app_left _ hstep
        _ = (wpow u k ++ pre ++ wpow u d' ++ v) ++ (u ++ u) := by simp [List.append_assoc]
    have hstep_ac : (rel, wpow u k ++ pre ++ wpow u (d' + 1) ++ v) ∼
        (rel, wpow u (k + 2) ++ pre ++ wpow u d' ++ v) := by
      calc (rel, wpow u k ++ pre ++ wpow u (d' + 1) ++ v)
        _ ∼ (rel, (wpow u k ++ pre ++ wpow u (d' + 1) ++ v) ++ rel) := ac_mulRR _ _
        _ ∼ (rel, (wpow u k ++ pre ++ wpow u d' ++ v) ++ (u ++ u)) := ac_feqR _ hm
        _ ∼ (rel, (u ++ u) ++ (wpow u k ++ pre ++ wpow u d' ++ v)) := ac_rotR _ _ _
        _ = (rel, wpow u (k + 2) ++ pre ++ wpow u d' ++ v) := by simp [wpow, List.append_assoc]
    have hrest := ih (k + 2)
    have ha : k + 2 + 2 * d' = k + 2 * (d' + 1) := by omega
    rw [ha] at hrest
    exact ACReach.trans hstep_ac hrest

-- Right-push: `(v ++ u) ++ rel ≈ᶠ u ++ u ++ v` pushes `v` right across `wpow u d`, doubling `d -> 2*d`
theorem bs_double_right (rel u v : Word) (hstep : (v ++ u) ++ rel ≈ᶠ u ++ u ++ v) (pre : Word) :
    ∀ d k,
      (rel, pre ++ wpow u k ++ v ++ wpow u d) ∼
      (rel, pre ++ wpow u (k + 2 * d) ++ v) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have hsplit : wpow u (d' + 1) = u ++ wpow u d' := rfl
    have hm : (wpow u d' ++ pre ++ wpow u k ++ v ++ u) ++ rel ≈ᶠ
        wpow u d' ++ (pre ++ wpow u (k + 2) ++ v) := by
      have hku : wpow u k ++ u ++ u = wpow u (k + 2) := by
        rw [wpow_succ_right u (k + 1), wpow_succ_right u k]
      calc (wpow u d' ++ pre ++ wpow u k ++ v ++ u) ++ rel
        _ = (wpow u d' ++ pre ++ wpow u k) ++ ((v ++ u) ++ rel) := by simp [List.append_assoc]
        _ ≈ᶠ (wpow u d' ++ pre ++ wpow u k) ++ (u ++ u ++ v) := feq_app_left _ hstep
        _ = wpow u d' ++ (pre ++ (wpow u k ++ u ++ u) ++ v) := by simp [List.append_assoc]
        _ = wpow u d' ++ (pre ++ wpow u (k + 2) ++ v) := by rw [hku]
    have hstep_ac : (rel, pre ++ wpow u k ++ v ++ wpow u (d' + 1)) ∼
        (rel, pre ++ wpow u (k + 2) ++ v ++ wpow u d') := by
      calc (rel, pre ++ wpow u k ++ v ++ wpow u (d' + 1))
        _ = (rel, (pre ++ wpow u k ++ v ++ u) ++ wpow u d') := by rw [hsplit]; simp [List.append_assoc]
        _ ∼ (rel, wpow u d' ++ (pre ++ wpow u k ++ v ++ u)) := ac_rotR _ _ _
        _ = (rel, wpow u d' ++ pre ++ wpow u k ++ v ++ u) := by simp [List.append_assoc]
        _ ∼ (rel, (wpow u d' ++ pre ++ wpow u k ++ v ++ u) ++ rel) := ac_mulRR _ _
        _ ∼ (rel, wpow u d' ++ (pre ++ wpow u (k + 2) ++ v)) := ac_feqR _ hm
        _ ∼ (rel, (pre ++ wpow u (k + 2) ++ v) ++ wpow u d') := ac_rotR _ _ _
        _ = (rel, pre ++ wpow u (k + 2) ++ v ++ wpow u d') := by simp [List.append_assoc]
    have hrest := ih (k + 2)
    have ha : k + 2 + 2 * d' = k + 2 * (d' + 1) := by omega
    rw [ha] at hrest
    exact ACReach.trans hstep_ac hrest

theorem wpow_singleton (l : Letter) (n : Nat) : wpow [l] n = pow l n := by
  induction n with
  | zero => rfl
  | succ k ih => change l :: wpow [l] k = l :: pow l k; rw [ih]

theorem mul_two_pow_succ (m d : Nat) : 2 * m * 2 ^ d = m * 2 ^ (d + 1) := by
  calc 2 * m * 2 ^ d
    _ = m * 2 * 2 ^ d := by rw [Nat.mul_comm 2 m]
    _ = m * (2 * 2 ^ d) := by rw [Nat.mul_assoc]
    _ = m * (2 ^ d * 2) := by rw [Nat.mul_comm 2 (2 ^ d)]
    _ = m * 2 ^ (d + 1) := by rw [Nat.pow_succ]

-- ============================================================================
-- TABLE 1 FAMILY 1 (Exponential-Peak, Generalized to ALL n >= 1, k >= 1, a : Int):
--   < X y x Y^2, Y^k x^n y^a X^{n+1} >  ~_AC  < x, y >
-- ============================================================================
theorem bs12_collapse_Y (M : Int) : ([X, y, x, Y, Y], zpow Y M ++ [X]) ∼ ([x], [y]) := by
  have h1 : ([y, x, Y, Y, X]) ++ ([x] ++ zpow Y (-M)) ≈ᶠ [y, x] ++ zpow Y (2 - M) := by
    have h2 : [Y, Y] = zpow Y 2 := rfl
    calc ([y, x, Y, Y, X]) ++ ([x] ++ zpow Y (-M))
      _ = [y, x, Y, Y] ++ [X, x] ++ zpow Y (-M) := by simp
      _ ≈ᶠ [y, x, Y, Y] ++ zpow Y (-M) := feq_cancel_mid_bar [y, x, Y, Y] _ x
      _ = [y, x] ++ (zpow Y 2 ++ zpow Y (-M)) := by rw [h2]; simp
      _ ≈ᶠ [y, x] ++ zpow Y (2 + -M) := feq_app_left [y, x] (feq_zpow_add Y 2 (-M))
      _ = [y, x] ++ zpow Y (2 - M) := by rfl
  have h2 : ([x] ++ zpow Y (2 - M)) ++ [y] ≈ᶠ [x] ++ zpow Y (1 - M) := by
    have hy : [y] = zpow Y (-1) := rfl
    calc ([x] ++ zpow Y (2 - M)) ++ [y]
      _ = [x] ++ (zpow Y (2 - M) ++ zpow Y (-1)) := by rw [hy]; simp
      _ ≈ᶠ [x] ++ zpow Y (2 - M + -1) := feq_app_left [x] (feq_zpow_add Y (2 - M) (-1))
      _ = [x] ++ zpow Y (1 - M) := by congr 2; omega
  have h3 : (zpow Y M ++ [X]) ++ ([x] ++ zpow Y (1 - M)) ≈ᶠ [Y] := by
    calc (zpow Y M ++ [X]) ++ ([x] ++ zpow Y (1 - M))
      _ = zpow Y M ++ [X, x] ++ zpow Y (1 - M) := by simp [List.append_assoc]
      _ ≈ᶠ zpow Y M ++ zpow Y (1 - M) := feq_cancel_mid_bar _ _ x
      _ ≈ᶠ zpow Y (M + (1 - M)) := feq_zpow_add Y M (1 - M)
      _ = zpow Y 1 := by congr 1; omega
      _ = [Y] := rfl
  have hinv_r1 : inv (zpow Y M ++ [X]) = [x] ++ zpow Y (-M) := by simp [inv_append, inv_zpow_eq]
  have hswap_z : zpow Y (1 - M) = zpow y (M - 1) := by
    have hz := zpow_bar y (1 - M)
    simp only [bar_y] at hz
    rw [hz]; congr 1; omega
  calc ([X, y, x, Y, Y], zpow Y M ++ [X])
    _ = ([X] ++ [y, x, Y, Y], zpow Y M ++ [X]) := rfl
    _ ∼ ([y, x, Y, Y] ++ [X], zpow Y M ++ [X]) := ac_rotL _ _ _
    _ = ([y, x, Y, Y, X], zpow Y M ++ [X]) := rfl
    _ ∼ ([y, x, Y, Y, X] ++ inv (zpow Y M ++ [X]), zpow Y M ++ [X]) := ac_mulRL_inv _ _
    _ = ([y, x, Y, Y, X] ++ ([x] ++ zpow Y (-M)), zpow Y M ++ [X]) := by rw [hinv_r1]
    _ ∼ ([y] ++ ([x] ++ zpow Y (2 - M)), zpow Y M ++ [X]) := by simpa [List.append_assoc] using ac_feqL h1 (zpow Y M ++ [X])
    _ ∼ (([x] ++ zpow Y (2 - M)) ++ [y], zpow Y M ++ [X]) := ac_rotL _ _ _
    _ ∼ ([x] ++ zpow Y (1 - M), zpow Y M ++ [X]) := ac_feqL h2 _
    _ ∼ ([x] ++ zpow Y (1 - M), (zpow Y M ++ [X]) ++ ([x] ++ zpow Y (1 - M))) := ac_mulRR _ _
    _ ∼ ([x] ++ zpow Y (1 - M), [Y]) := ac_feqR _ h3
    _ ∼ ([x] ++ zpow Y (1 - M), inv [Y]) := ac_invR _ _
    _ = ([x] ++ zpow y (M - 1), [y]) := by rw [hswap_z]; rfl
    _ ∼ (zpow y (M - 1) ++ [x], [y]) := ac_rotL _ _ _
    _ ∼ ([x], [y]) := ac_strip_zpow_L x y (M - 1)

theorem family_1_passes (a : Int) : ∀ d k,
    ([X, y, x, Y, Y], pow Y k ++ pow x d ++ zpow y a ++ pow X (d + 1)) ∼
    ([X, y, x, Y, Y], pow Y (k * 2 ^ d) ++ zpow y a ++ [X]) := by
  intro d
  induction d with
  | zero => intro k; simp [pow]; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have hstep : ([Y] ++ [x]) ++ [X, y, x, Y, Y] ≈ᶠ [x] ++ [Y] ++ [Y] := by
      calc ([Y] ++ [x]) ++ [X, y, x, Y, Y]
        _ = [Y] ++ [x, X] ++ [y, x, Y, Y] := rfl
        _ ≈ᶠ [Y] ++ [y, x, Y, Y] := feq_cancel_mid [Y] _ x
        _ = [] ++ [Y, y] ++ [x, Y, Y] := rfl
        _ ≈ᶠ [] ++ [x, Y, Y] := feq_cancel_mid_bar [] _ y
        _ = [x] ++ [Y] ++ [Y] := rfl
    let pre := pow x d' ++ zpow y a ++ pow X (d' + 2)
    have hdbl := bs_double_left [X, y, x, Y, Y] [Y] [x] hstep pre k 0
    simp only [Nat.zero_add, wpow_zero, List.nil_append, wpow_singleton] at hdbl
    have hcancelX : pre ++ [x] ≈ᶠ pow x d' ++ zpow y a ++ pow X (d' + 1) := by
      have hp : pow X (d' + 2) = pow X (d' + 1) ++ [X] := pow_succ_right X (d' + 1)
      calc pre ++ [x]
        _ = (pow x d' ++ zpow y a ++ pow X (d' + 1)) ++ [X, x] ++ [] := by simp [pre, hp, List.append_assoc]
        _ ≈ᶠ (pow x d' ++ zpow y a ++ pow X (d' + 1)) ++ [] := feq_cancel_mid_bar _ [] x
        _ = pow x d' ++ zpow y a ++ pow X (d' + 1) := by simp
    have h1 : ([X, y, x, Y, Y], pow Y k ++ pow x (d' + 1) ++ zpow y a ++ pow X (d' + 2)) ∼
        ([X, y, x, Y, Y], pow Y (2 * k) ++ pow x d' ++ zpow y a ++ pow X (d' + 1)) := by
      calc ([X, y, x, Y, Y], pow Y k ++ pow x (d' + 1) ++ zpow y a ++ pow X (d' + 2))
        _ = ([X, y, x, Y, Y], (pow Y k ++ [x]) ++ pre) := by simp [pre, pow, List.append_assoc]
        _ ∼ ([X, y, x, Y, Y], pre ++ (pow Y k ++ [x])) := ac_rotR _ _ _
        _ = ([X, y, x, Y, Y], pre ++ pow Y k ++ [x]) := by simp [List.append_assoc]
        _ ∼ ([X, y, x, Y, Y], pow Y (2 * k) ++ pre ++ [x]) := hdbl
        _ = ([X, y, x, Y, Y], pow Y (2 * k) ++ (pre ++ [x])) := by simp [List.append_assoc]
        _ ∼ ([X, y, x, Y, Y], pow Y (2 * k) ++ (pow x d' ++ zpow y a ++ pow X (d' + 1))) :=
          ac_feqR _ (feq_app_left _ hcancelX)
        _ = ([X, y, x, Y, Y], pow Y (2 * k) ++ pow x d' ++ zpow y a ++ pow X (d' + 1)) := by simp [List.append_assoc]
    have h2 := ih (2 * k)
    have hpow : 2 * k * 2 ^ d' = k * 2 ^ (d' + 1) := mul_two_pow_succ k d'
    rw [hpow] at h2
    exact ACReach.trans h1 h2

/-- **Table 1 Family 1 (ALL n ≥ 1, ALL k ≥ 1, ALL a ∈ ℤ — Exponential Peak O(2^n)):** -/
theorem family_1_triv (n k : Nat) (a : Int) :
    ([X, y, x, Y, Y], pow Y k ++ pow x n ++ zpow y a ++ pow X (n + 1)) ∼ ([x], [y]) := by
  have h1 := family_1_passes a n k
  have hz : pow Y (k * 2 ^ n) ++ zpow y a ≈ᶠ zpow Y (((k * 2 ^ n : Nat) : Int) - a) := by
    have hA : pow Y (k * 2 ^ n) = zpow Y ((k * 2 ^ n : Nat) : Int) := (zpow_ofNat Y _).symm
    have hB : zpow y a = zpow Y (-a) := zpow_bar Y a
    calc pow Y (k * 2 ^ n) ++ zpow y a
      _ = zpow Y ((k * 2 ^ n : Nat) : Int) ++ zpow Y (-a) := by rw [hA, hB]
      _ ≈ᶠ zpow Y (((k * 2 ^ n : Nat) : Int) + -a) := feq_zpow_add Y _ _
      _ = zpow Y (((k * 2 ^ n : Nat) : Int) - a) := rfl
  calc ([X, y, x, Y, Y], pow Y k ++ pow x n ++ zpow y a ++ pow X (n + 1))
    _ ∼ ([X, y, x, Y, Y], pow Y (k * 2 ^ n) ++ zpow y a ++ [X]) := h1
    _ ∼ ([X, y, x, Y, Y], zpow Y (((k * 2 ^ n : Nat) : Int) - a) ++ [X]) := ac_feqR _ (feq_app_right [X] hz)
    _ ∼ ([x], [y]) := bs12_collapse_Y _

-- ============================================================================
-- TABLE 1 FAMILY 3 (Exponential-Peak, ALL n >= 1):
--   MS(n, x y X Y x y) = < X y^n x Y^{n+1}, x y X Y x y >  ~_AC  < x, y >
-- ============================================================================
theorem bs12_collapse_x (M : Nat) : ([y, X, Y, x, x], [Y] ++ pow x M) ∼ ([x], [y]) := by
  have h1 : ([X, Y, x, x, y]) ++ ([Y] ++ pow x M) ≈ᶠ [X] ++ ([Y] ++ pow x (M + 2)) := by
    have hp : [x, x] ++ pow x M = pow x (M + 2) := by
      have : pow x (M + 2) = [x, x] ++ pow x M := by simp [pow]
      exact this.symm
    calc ([X, Y, x, x, y]) ++ ([Y] ++ pow x M)
      _ = [X, Y, x, x] ++ [y, Y] ++ pow x M := by simp
      _ ≈ᶠ [X, Y, x, x] ++ pow x M := feq_cancel_mid [X, Y, x, x] _ y
      _ = [X] ++ ([Y] ++ ([x, x] ++ pow x M)) := by simp
      _ = [X] ++ ([Y] ++ pow x (M + 2)) := by rw [hp]
  have h2 : ([Y] ++ pow x (M + 2)) ++ [X] ≈ᶠ [Y] ++ pow x (M + 1) := by
    have hp : pow x (M + 2) = pow x (M + 1) ++ [x] := pow_succ_right x (M + 1)
    calc ([Y] ++ pow x (M + 2)) ++ [X]
      _ = ([Y] ++ pow x (M + 1)) ++ [x, X] ++ [] := by rw [hp]; simp [List.append_assoc]
      _ ≈ᶠ ([Y] ++ pow x (M + 1)) ++ [] := feq_cancel_mid _ [] x
      _ = [Y] ++ pow x (M + 1) := by simp
  have hinv0 : inv ([Y] ++ pow x (M + 1)) = pow X (M + 1) ++ [y] := by simp
  have h3 : ([Y] ++ pow x M) ++ (pow X (M + 1) ++ [y]) ≈ᶠ [Y] ++ [X, y] := by
    have hp : pow X (M + 1) = pow X M ++ [X] := pow_succ_right X M
    calc ([Y] ++ pow x M) ++ (pow X (M + 1) ++ [y])
      _ = [Y] ++ (pow x M ++ pow X M) ++ [X, y] := by rw [hp]; simp [List.append_assoc]
      _ ≈ᶠ [Y] ++ [] ++ [X, y] := feq_app_right [X, y] (feq_app_left [Y] (feq_pow_cancel_eq x M))
      _ = [Y] ++ [X, y] := rfl
  have h4 : [X, y] ++ [Y] ≈ᶠ [X] := by
    calc [X, y] ++ [Y]
      _ = [X] ++ [y, Y] ++ [] := rfl
      _ ≈ᶠ [X] ++ [] := feq_cancel_mid [X] [] y
      _ = [X] := by simp
  calc ([y, X, Y, x, x], [Y] ++ pow x M)
    _ = ([y] ++ [X, Y, x, x], [Y] ++ pow x M) := rfl
    _ ∼ ([X, Y, x, x] ++ [y], [Y] ++ pow x M) := ac_rotL _ _ _
    _ = ([X, Y, x, x, y], [Y] ++ pow x M) := rfl
    _ ∼ ([X, Y, x, x, y] ++ ([Y] ++ pow x M), [Y] ++ pow x M) := ACReach.mulRL _ _
    _ ∼ ([X] ++ ([Y] ++ pow x (M + 2)), [Y] ++ pow x M) := ac_feqL h1 _
    _ ∼ (([Y] ++ pow x (M + 2)) ++ [X], [Y] ++ pow x M) := ac_rotL _ _ _
    _ ∼ ([Y] ++ pow x (M + 1), [Y] ++ pow x M) := ac_feqL h2 _
    _ ∼ ([Y] ++ pow x (M + 1), ([Y] ++ pow x M) ++ inv ([Y] ++ pow x (M + 1))) := ac_mulRR_inv _ _
    _ = ([Y] ++ pow x (M + 1), ([Y] ++ pow x M) ++ (pow X (M + 1) ++ [y])) := by rw [hinv0]
    _ ∼ ([Y] ++ pow x (M + 1), [Y] ++ [X, y]) := ac_feqR _ h3
    _ ∼ ([Y] ++ pow x (M + 1), [X, y] ++ [Y]) := ac_rotR _ _ _
    _ ∼ ([Y] ++ pow x (M + 1), [X]) := ac_feqR _ h4
    _ ∼ ([Y] ++ pow x (M + 1), inv [X]) := ac_invR _ _
    _ = ([Y] ++ pow x (M + 1), [x]) := rfl
    _ ∼ (pow x (M + 1) ++ [Y], [x]) := ac_rotL _ _ _
    _ ∼ ([Y], [x]) := ac_strip_pow_L Y x (M + 1)
    _ ∼ (inv [Y], [x]) := ACReach.invL [Y] [x]
    _ = ([y], [x]) := rfl
    _ ∼ ([x], [y]) := ACReach.swap [y] [x]

theorem family_3_passes : ∀ d m,
    ([y, X, Y, x, x], pow x m ++ pow Y (d + 1) ++ [X] ++ pow y d) ∼
    ([y, X, Y, x, x], pow x (m * 2 ^ d) ++ [Y, X]) := by
  intro d
  induction d with
  | zero => intro m; simp [pow]; exact ACReach.refl _
  | succ d' ih =>
    intro m
    have hstep : ([x] ++ [Y]) ++ [y, X, Y, x, x] ≈ᶠ [Y] ++ [x] ++ [x] := by
      calc ([x] ++ [Y]) ++ [y, X, Y, x, x]
        _ = [x] ++ [Y, y] ++ [X, Y, x, x] := rfl
        _ ≈ᶠ [x] ++ [X, Y, x, x] := feq_cancel_mid_bar [x] _ y
        _ = [] ++ [x, X] ++ [Y, x, x] := rfl
        _ ≈ᶠ [] ++ [Y, x, x] := feq_cancel_mid [] _ x
        _ = [Y] ++ [x] ++ [x] := rfl
    let pre := pow Y (d' + 1) ++ [X] ++ pow y (d' + 1)
    have hdbl := bs_double_left [y, X, Y, x, x] [x] [Y] hstep pre m 0
    simp only [Nat.zero_add, wpow_zero, List.nil_append, wpow_singleton] at hdbl
    have hcY : pre ++ [Y] ≈ᶠ pow Y (d' + 1) ++ [X] ++ pow y d' := by
      have hp : pow y (d' + 1) = pow y d' ++ [y] := pow_succ_right y d'
      calc pre ++ [Y]
        _ = (pow Y (d' + 1) ++ [X] ++ pow y d') ++ [y, Y] ++ [] := by simp [pre, hp, List.append_assoc]
        _ ≈ᶠ (pow Y (d' + 1) ++ [X] ++ pow y d') ++ [] := feq_cancel_mid _ [] y
        _ = pow Y (d' + 1) ++ [X] ++ pow y d' := by simp
    have h1 : ([y, X, Y, x, x], pow x m ++ pow Y (d' + 2) ++ [X] ++ pow y (d' + 1)) ∼
        ([y, X, Y, x, x], pow x (2 * m) ++ pow Y (d' + 1) ++ [X] ++ pow y d') := by
      calc ([y, X, Y, x, x], pow x m ++ pow Y (d' + 2) ++ [X] ++ pow y (d' + 1))
        _ = ([y, X, Y, x, x], (pow x m ++ [Y]) ++ pre) := by simp [pre, pow, List.append_assoc]
        _ ∼ ([y, X, Y, x, x], pre ++ (pow x m ++ [Y])) := ac_rotR _ _ _
        _ = ([y, X, Y, x, x], pre ++ pow x m ++ [Y]) := by simp [List.append_assoc]
        _ ∼ ([y, X, Y, x, x], pow x (2 * m) ++ pre ++ [Y]) := hdbl
        _ = ([y, X, Y, x, x], pow x (2 * m) ++ (pre ++ [Y])) := by simp [List.append_assoc]
        _ ∼ ([y, X, Y, x, x], pow x (2 * m) ++ (pow Y (d' + 1) ++ [X] ++ pow y d')) :=
          ac_feqR _ (feq_app_left _ hcY)
        _ = ([y, X, Y, x, x], pow x (2 * m) ++ pow Y (d' + 1) ++ [X] ++ pow y d') := by simp [List.append_assoc]
    have h2 := ih (2 * m)
    have hpow : 2 * m * 2 ^ d' = m * 2 ^ (d' + 1) := mul_two_pow_succ m d'
    rw [hpow] at h2
    exact ACReach.trans h1 h2

/-- **Table 1 Family 3 (ALL n ≥ 1 — Exponential Peak O(2^n)):**
    MS(n, x y X Y x y) = < X y^n x Y^{n+1}, x y X Y x y > ~ < x, y > -/
theorem family_3_triv (n : Nat) (hn : n ≥ 1) : MS n [x, y, X, Y, x, y] ∼ ([x], [y]) := by
  have hm1 : [Y, X, Y, X, y, x] ++ r0 n ≈ᶠ [Y, X, Y, X] ++ pow y (n + 1) ++ [x] ++ pow Y (n + 1) := by
    calc [Y, X, Y, X, y, x] ++ r0 n
      _ = [Y, X, Y, X, y] ++ [x, X] ++ (pow y n ++ [x] ++ pow Y (n + 1)) := by simp [r0, List.append_assoc]
      _ ≈ᶠ [Y, X, Y, X, y] ++ (pow y n ++ [x] ++ pow Y (n + 1)) := feq_cancel_mid _ _ x
      _ = [Y, X, Y, X] ++ pow y (n + 1) ++ [x] ++ pow Y (n + 1) := by simp [pow, List.append_assoc]
  have hinv_r0rot : inv ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n) = pow Y n ++ [x] ++ pow y (n + 1) ++ [X] := by
    simp [inv_append, List.append_assoc]
  have hm2 : ([y, x] ++ pow Y (n + 2) ++ [X, Y, X] ++ pow y n) ++ (pow Y n ++ [x] ++ pow y (n + 1) ++ [X]) ≈ᶠ
      ([y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) ++ [X] := by
    have hyY : pow y n ++ pow Y n ≈ᶠ [] := feq_pow_cancel_eq y n
    have hyy : [Y] ++ pow y (n + 1) ≈ᶠ pow y n := by
      calc [Y] ++ pow y (n + 1)
        _ = [] ++ [Y, y] ++ pow y n := by simp [pow]
        _ ≈ᶠ [] ++ pow y n := feq_cancel_mid_bar [] _ y
        _ = pow y n := rfl
    calc ([y, x] ++ pow Y (n + 2) ++ [X, Y, X] ++ pow y n) ++ (pow Y n ++ [x] ++ pow y (n + 1) ++ [X])
      _ = ([y, x] ++ pow Y (n + 2) ++ [X, Y, X]) ++ (pow y n ++ pow Y n) ++ ([x] ++ pow y (n + 1) ++ [X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ ([y, x] ++ pow Y (n + 2) ++ [X, Y, X]) ++ [] ++ ([x] ++ pow y (n + 1) ++ [X]) :=
        feq_app_right _ (feq_app_left _ hyY)
      _ = ([y, x] ++ pow Y (n + 2) ++ [X, Y]) ++ [X, x] ++ (pow y (n + 1) ++ [X]) := by simp [List.append_assoc]
      _ ≈ᶠ ([y, x] ++ pow Y (n + 2) ++ [X, Y]) ++ (pow y (n + 1) ++ [X]) := feq_cancel_mid_bar _ _ x
      _ = ([y, x] ++ pow Y (n + 2) ++ [X]) ++ ([Y] ++ pow y (n + 1)) ++ [X] := by simp [List.append_assoc]
      _ ≈ᶠ ([y, x] ++ pow Y (n + 2) ++ [X]) ++ pow y n ++ [X] := feq_app_right [X] (feq_app_left _ hyy)
      _ = ([y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) ++ [X] := by simp [List.append_assoc]
  have hm3 : ([X, y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) ++ (pow Y n ++ [x] ++ pow y (n + 1) ++ [X]) ≈ᶠ
      [X, y, x, Y, X] := by
    have hyY : pow y n ++ pow Y n ≈ᶠ [] := feq_pow_cancel_eq y n
    have hY2 : pow Y (n + 2) ++ pow y (n + 1) ≈ᶠ [Y] := by
      have hp : pow Y (n + 2) = [Y] ++ pow Y (n + 1) := rfl
      calc pow Y (n + 2) ++ pow y (n + 1)
        _ = [Y] ++ (pow Y (n + 1) ++ pow y (n + 1)) := by rw [hp, List.append_assoc]
        _ ≈ᶠ [Y] ++ [] := feq_app_left [Y] (feq_pow_cancel_eq Y (n + 1))
        _ = [Y] := by simp
    calc ([X, y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) ++ (pow Y n ++ [x] ++ pow y (n + 1) ++ [X])
      _ = ([X, y, x] ++ pow Y (n + 2) ++ [X]) ++ (pow y n ++ pow Y n) ++ ([x] ++ pow y (n + 1) ++ [X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ ([X, y, x] ++ pow Y (n + 2) ++ [X]) ++ [] ++ ([x] ++ pow y (n + 1) ++ [X]) :=
        feq_app_right _ (feq_app_left _ hyY)
      _ = ([X, y, x] ++ pow Y (n + 2)) ++ [X, x] ++ (pow y (n + 1) ++ [X]) := by simp [List.append_assoc]
      _ ≈ᶠ ([X, y, x] ++ pow Y (n + 2)) ++ (pow y (n + 1) ++ [X]) := feq_cancel_mid_bar _ _ x
      _ = [X, y, x] ++ (pow Y (n + 2) ++ pow y (n + 1)) ++ [X] := by simp [List.append_assoc]
      _ ≈ᶠ [X, y, x] ++ [Y] ++ [X] := feq_app_right [X] (feq_app_left [X, y, x] hY2)
      _ = [X, y, x, Y, X] := rfl
  have hrot_mid : ([Y, X, Y, X] ++ pow y (n + 1) ++ [x] ++ pow Y (n + 1)) =
      ([Y, X, Y, X] ++ pow y n) ++ ([y, x] ++ pow Y (n + 1)) := by
    rw [pow_succ_right y n]; simp [List.append_assoc]
  have hrot_mid2 : ([y, x] ++ pow Y (n + 1)) ++ ([Y, X, Y, X] ++ pow y n) =
      [y, x] ++ pow Y (n + 2) ++ [X, Y, X] ++ pow y n := by
    rw [pow_succ_right Y (n + 1)]; simp [List.append_assoc]
  have hinv_bs : inv ([X] ++ [X, y, x, Y]) = [y, X, Y, x, x] := rfl
  have h2ge1 : 2 ^ n ≥ 1 := Nat.one_le_two_pow
  have hfin_red : pow x (2 ^ n) ++ [Y, X] = [x] ++ (pow x (2 ^ n - 1) ++ [Y, X]) := by
    have : 2 ^ n = (2 ^ n - 1) + 1 := by omega
    rw [this]; rfl
  have hfin_cancel : (pow x (2 ^ n - 1) ++ [Y, X]) ++ [x] ≈ᶠ pow x (2 ^ n - 1) ++ [Y] := by
    calc (pow x (2 ^ n - 1) ++ [Y, X]) ++ [x]
      _ = (pow x (2 ^ n - 1) ++ [Y]) ++ [X, x] ++ [] := by simp [List.append_assoc]
      _ ≈ᶠ (pow x (2 ^ n - 1) ++ [Y]) ++ [] := feq_cancel_mid_bar _ [] x
      _ = pow x (2 ^ n - 1) ++ [Y] := by simp
  have _ := hn
  calc MS n [x, y, X, Y, x, y]
    _ ∼ ([x, y, X, Y, x, y], r0 n) := ACReach.swap _ _
    _ ∼ (inv [x, y, X, Y, x, y], r0 n) := ACReach.invL _ _
    _ = ([Y, X] ++ [y, x, Y, X], r0 n) := rfl
    _ ∼ ([y, x, Y, X] ++ [Y, X], r0 n) := ac_rotL _ _ _
    _ = ([y, x] ++ [Y, X, Y, X], r0 n) := rfl
    _ ∼ ([Y, X, Y, X] ++ [y, x], r0 n) := ac_rotL _ _ _
    _ = ([Y, X, Y, X, y, x], r0 n) := rfl
    _ ∼ ([Y, X, Y, X, y, x] ++ r0 n, r0 n) := ACReach.mulRL _ _
    _ ∼ ([Y, X, Y, X] ++ pow y (n + 1) ++ [x] ++ pow Y (n + 1), r0 n) := ac_feqL hm1 _
    _ ∼ (r0 n, [Y, X, Y, X] ++ pow y (n + 1) ++ [x] ++ pow Y (n + 1)) := ACReach.swap _ _
    _ = (([X] ++ pow y n) ++ ([x] ++ pow Y (n + 1)),
         ([Y, X, Y, X] ++ pow y n) ++ ([y, x] ++ pow Y (n + 1))) := by rw [hrot_mid]; simp [r0, List.append_assoc]
    _ ∼ (([x] ++ pow Y (n + 1)) ++ ([X] ++ pow y n),
         ([Y, X, Y, X] ++ pow y n) ++ ([y, x] ++ pow Y (n + 1))) := ac_rotL _ _ _
    _ = ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([Y, X, Y, X] ++ pow y n) ++ ([y, x] ++ pow Y (n + 1))) := by simp [List.append_assoc]
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([y, x] ++ pow Y (n + 1)) ++ ([Y, X, Y, X] ++ pow y n)) := ac_rotR _ _ _
    _ = ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         [y, x] ++ pow Y (n + 2) ++ [X, Y, X] ++ pow y n) := by rw [hrot_mid2]
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([y, x] ++ pow Y (n + 2) ++ [X, Y, X] ++ pow y n) ++ inv ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)) :=
      ac_mulRR_inv _ _
    _ = ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([y, x] ++ pow Y (n + 2) ++ [X, Y, X] ++ pow y n) ++ (pow Y n ++ [x] ++ pow y (n + 1) ++ [X])) := by
      rw [hinv_r0rot]
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, ([y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) ++ [X]) := ac_feqR _ hm2
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [X] ++ ([y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n)) := ac_rotR _ _ _
    _ = ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [X, y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) := by simp [List.append_assoc]
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([X, y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) ++ inv ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)) :=
      ac_mulRR_inv _ _
    _ = ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([X, y, x] ++ pow Y (n + 2) ++ [X] ++ pow y n) ++ (pow Y n ++ [x] ++ pow y (n + 1) ++ [X])) := by
      rw [hinv_r0rot]
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [X, y, x, Y, X]) := ac_feqR _ hm3
    _ ∼ ([X, y, x, Y, X], [x] ++ pow Y (n + 1) ++ [X] ++ pow y n) := ACReach.swap _ _
    _ = ([X, y, x, Y] ++ [X], [x] ++ pow Y (n + 1) ++ [X] ++ pow y n) := rfl
    _ ∼ ([X] ++ [X, y, x, Y], [x] ++ pow Y (n + 1) ++ [X] ++ pow y n) := ac_rotL _ _ _
    _ ∼ (inv ([X] ++ [X, y, x, Y]), [x] ++ pow Y (n + 1) ++ [X] ++ pow y n) := ACReach.invL _ _
    _ = ([y, X, Y, x, x], pow x 1 ++ pow Y (n + 1) ++ [X] ++ pow y n) := by rw [hinv_bs]; simp [pow]
    _ ∼ ([y, X, Y, x, x], pow x (1 * 2 ^ n) ++ [Y, X]) := family_3_passes n 1
    _ = ([y, X, Y, x, x], [x] ++ (pow x (2 ^ n - 1) ++ [Y, X])) := by simp only [Nat.one_mul]; rw [hfin_red]
    _ ∼ ([y, X, Y, x, x], (pow x (2 ^ n - 1) ++ [Y, X]) ++ [x]) := ac_rotR _ _ _
    _ ∼ ([y, X, Y, x, x], pow x (2 ^ n - 1) ++ [Y]) := ac_feqR _ hfin_cancel
    _ ∼ ([y, X, Y, x, x], [Y] ++ pow x (2 ^ n - 1)) := ac_rotR _ _ _
    _ ∼ ([x], [y]) := bs12_collapse_x (2 ^ n - 1)

-- ============================================================================
-- TABLE 1 FAMILY 6A & 6B (2-Parameter Exponential-Peak, ALL q >= 1, ALL k >= 1):
--   6A: MS(q*k, x^2 y^k X Y^k)       ~_AC  < x, y >
--   6B: MS(q*k, x y^k x^2 Y^k X^2)   ~_AC  < x, y >
-- ============================================================================
-- Generic single-letter power substitution using r0 = [bar c] ++ w:
--   ([bar c] ++ w, pre ++ pow c d) ~ ([bar c] ++ w, wpow w d ++ pre)
theorem subst_pow_by_word (c : Letter) (w : Word) : ∀ d (pre : Word),
    ([bar c] ++ w, pre ++ pow c d) ∼ ([bar c] ++ w, wpow w d ++ pre) := by
  intro d
  induction d with
  | zero => intro pre; simp; exact ACReach.refl _
  | succ j ih =>
    intro pre
    have hp : pow c (j + 1) = pow c j ++ [c] := pow_succ_right c j
    have hm : (pre ++ pow c j ++ [c]) ++ ([bar c] ++ w) ≈ᶠ (pre ++ pow c j) ++ w := by
      calc (pre ++ pow c j ++ [c]) ++ ([bar c] ++ w)
        _ = (pre ++ pow c j) ++ [c, bar c] ++ w := by simp [List.append_assoc]
        _ ≈ᶠ (pre ++ pow c j) ++ w := feq_cancel_mid _ _ c
    calc ([bar c] ++ w, pre ++ pow c (j + 1))
      _ = ([bar c] ++ w, pre ++ pow c j ++ [c]) := by rw [hp]; simp [List.append_assoc]
      _ ∼ ([bar c] ++ w, (pre ++ pow c j ++ [c]) ++ ([bar c] ++ w)) := ac_mulRR _ _
      _ ∼ ([bar c] ++ w, (pre ++ pow c j) ++ w) := ac_feqR _ hm
      _ ∼ ([bar c] ++ w, w ++ (pre ++ pow c j)) := ac_rotR _ _ _
      _ = ([bar c] ++ w, (w ++ pre) ++ pow c j) := by simp [List.append_assoc]
      _ ∼ ([bar c] ++ w, wpow w j ++ (w ++ pre)) := ih (w ++ pre)
      _ = ([bar c] ++ w, wpow w (j + 1) ++ pre) := by rw [wpow_succ_right w j]; simp [List.append_assoc]

theorem wpow_pow (l : Letter) (M d : Nat) : wpow (pow l M) d = pow l (d * M) := by
  induction d with
  | zero => simp
  | succ j ih =>
    have h1 : (j + 1) * M = M + j * M := by rw [Nat.succ_mul, Nat.add_comm]
    calc wpow (pow l M) (j + 1)
      _ = pow l M ++ wpow (pow l M) j := rfl
      _ = pow l M ++ pow l (j * M) := by rw [ih]
      _ = pow l (M + j * M) := (pow_add l M (j * M)).symm
      _ = pow l ((j + 1) * M) := by rw [h1]

-- Common Phase-2 collapse for 6A (l = x) and 6B / 14A (l = X):
--   ([Y] ++ pow l M, [bar l] ++ pow Y k ++ [l, l] ++ pow y k) ~ ([x], [y])!
theorem bs_qk_phase2 (l : Letter) (hl : l = x ∨ l = X) (M k : Nat) :
    ([Y] ++ pow l M, [bar l] ++ pow Y k ++ [l, l] ++ pow y k) ∼ ([x], [y]) := by
  have h1 := subst_pow_by_word y (pow l M) k ([bar l] ++ pow Y k ++ [l, l])
  have h2 := subst_pow_by_word Y (pow (bar l) M) k ([l, l] ++ pow l (k * M) ++ [bar l])
  have hinv : inv ([Y] ++ pow l M) = pow (bar l) M ++ [y] := by simp
  have hcancel : pow (bar l) (k * M) ++ ([l, l] ++ pow l (k * M) ++ [bar l]) ≈ᶠ [l] := by
    have hcomm : [l, l] ++ pow l (k * M) = pow l (k * M) ++ [l, l] := by
      have ha : [l, l] = pow l 2 := rfl
      rw [ha, ← pow_add, ← pow_add, Nat.add_comm]
    calc pow (bar l) (k * M) ++ ([l, l] ++ pow l (k * M) ++ [bar l])
      _ = (pow (bar l) (k * M) ++ pow l (k * M)) ++ [l] ++ [l, bar l] := by rw [hcomm]; simp [List.append_assoc]
      _ ≈ᶠ [] ++ [l] ++ [l, bar l] := feq_app_right _ (feq_app_right _ (by simpa using feq_pow_cancel_eq (bar l) (k * M)))
      _ = [l] ++ [l, bar l] ++ [] := by simp
      _ ≈ᶠ [l] ++ [] := feq_cancel_mid [l] [] l
      _ = [l] := by simp
  have hfin : ([Y] ++ pow l M, [l]) ∼ ([x], [y]) := by
    rcases hl with rfl | rfl
    · calc ([Y] ++ pow x M, [x])
        _ ∼ (pow x M ++ [Y], [x]) := ac_rotL _ _ _
        _ ∼ ([Y], [x]) := ac_strip_pow_L Y x M
        _ ∼ (inv [Y], [x]) := ACReach.invL [Y] [x]
        _ = ([y], [x]) := rfl
        _ ∼ ([x], [y]) := ACReach.swap [y] [x]
    · calc ([Y] ++ pow X M, [X])
        _ ∼ ([Y] ++ pow X M, inv [X]) := ac_invR _ _
        _ = ([Y] ++ pow X M, [x]) := rfl
        _ ∼ (pow X M ++ [Y], [x]) := ac_rotL _ _ _
        _ ∼ ([Y], [x]) := ac_strip_bar_pow_L Y x M
        _ ∼ (inv [Y], [x]) := ACReach.invL [Y] [x]
        _ = ([y], [x]) := rfl
        _ ∼ ([x], [y]) := ACReach.swap [y] [x]
  calc ([Y] ++ pow l M, [bar l] ++ pow Y k ++ [l, l] ++ pow y k)
    _ ∼ ([Y] ++ pow l M, wpow (pow l M) k ++ ([bar l] ++ pow Y k ++ [l, l])) := h1
    _ = ([Y] ++ pow l M, (pow l (k * M) ++ [bar l]) ++ (pow Y k ++ [l, l])) := by
      rw [wpow_pow]; simp [List.append_assoc]
    _ ∼ ([Y] ++ pow l M, (pow Y k ++ [l, l]) ++ (pow l (k * M) ++ [bar l])) := ac_rotR _ _ _
    _ = ([Y] ++ pow l M, pow Y k ++ ([l, l] ++ pow l (k * M) ++ [bar l])) := by simp [List.append_assoc]
    _ ∼ ([Y] ++ pow l M, ([l, l] ++ pow l (k * M) ++ [bar l]) ++ pow Y k) := ac_rotR _ _ _
    _ ∼ (inv ([Y] ++ pow l M), ([l, l] ++ pow l (k * M) ++ [bar l]) ++ pow Y k) := ACReach.invL _ _
    _ = (pow (bar l) M ++ [y], ([l, l] ++ pow l (k * M) ++ [bar l]) ++ pow Y k) := by rw [hinv]
    _ ∼ ([y] ++ pow (bar l) M, ([l, l] ++ pow l (k * M) ++ [bar l]) ++ pow Y k) := ac_rotL _ _ _
    _ ∼ ([y] ++ pow (bar l) M, wpow (pow (bar l) M) k ++ ([l, l] ++ pow l (k * M) ++ [bar l])) := h2
    _ = ([y] ++ pow (bar l) M, pow (bar l) (k * M) ++ ([l, l] ++ pow l (k * M) ++ [bar l])) := by rw [wpow_pow]
    _ ∼ ([y] ++ pow (bar l) M, [l]) := ac_feqR _ hcancel
    _ ∼ (pow (bar l) M ++ [y], [l]) := ac_rotL _ _ _
    _ = (inv ([Y] ++ pow l M), [l]) := by rw [hinv]
    _ ∼ (inv (inv ([Y] ++ pow l M)), [l]) := ACReach.invL _ _
    _ = ([Y] ++ pow l M, [l]) := by rw [inv_inv]
    _ ∼ ([x], [y]) := hfin

-- Family 6A passes: rel = [X] ++ pow Y k ++ [x, x] ++ pow y k
theorem family_6A_passes (k : Nat) : ∀ d m,
    ([X] ++ pow Y k ++ [x, x] ++ pow y k, pow Y (d * k + 1) ++ [X] ++ pow y (d * k) ++ pow x m) ∼
    ([X] ++ pow Y k ++ [x, x] ++ pow y k, [Y, X] ++ pow x (m * 2 ^ d)) := by
  intro d
  induction d with
  | zero => intro m; simp [pow]; exact ACReach.refl _
  | succ d' ih =>
    intro m
    let rel := [X] ++ pow Y k ++ [x, x] ++ pow y k
    have hstep : (pow y k ++ [x]) ++ rel ≈ᶠ [x] ++ [x] ++ pow y k := by
      calc (pow y k ++ [x]) ++ rel
        _ = pow y k ++ [x, X] ++ (pow Y k ++ [x, x] ++ pow y k) := by simp [rel, List.append_assoc]
        _ ≈ᶠ pow y k ++ (pow Y k ++ [x, x] ++ pow y k) := feq_cancel_mid _ _ x
        _ = (pow y k ++ pow Y k) ++ ([x, x] ++ pow y k) := by simp [List.append_assoc]
        _ ≈ᶠ [] ++ ([x, x] ++ pow y k) := feq_app_right _ (feq_pow_cancel_eq y k)
        _ = [x] ++ [x] ++ pow y k := rfl
    let pre := pow Y ((d' + 1) * k + 1) ++ [X] ++ pow y (d' * k)
    have hdbl := bs_double_right rel [x] (pow y k) hstep pre m 0
    simp only [Nat.zero_add, wpow_zero, List.append_nil, wpow_singleton] at hdbl
    have hy_split : pow y ((d' + 1) * k) = pow y (d' * k) ++ pow y k := by
      have : (d' + 1) * k = d' * k + k := Nat.succ_mul d' k
      rw [this, pow_add]
    have hY_cancel : pow y k ++ pow Y ((d' + 1) * k + 1) ≈ᶠ pow Y (d' * k + 1) := by
      have : (d' + 1) * k + 1 = k + (d' * k + 1) := by rw [Nat.succ_mul]; omega
      calc pow y k ++ pow Y ((d' + 1) * k + 1)
        _ = (pow y k ++ pow Y k) ++ pow Y (d' * k + 1) := by rw [this, pow_add, List.append_assoc]
        _ ≈ᶠ [] ++ pow Y (d' * k + 1) := feq_app_right _ (feq_pow_cancel_eq y k)
        _ = pow Y (d' * k + 1) := rfl
    have h1 : (rel, pow Y ((d' + 1) * k + 1) ++ [X] ++ pow y ((d' + 1) * k) ++ pow x m) ∼
        (rel, pow Y (d' * k + 1) ++ [X] ++ pow y (d' * k) ++ pow x (2 * m)) := by
      calc (rel, pow Y ((d' + 1) * k + 1) ++ [X] ++ pow y ((d' + 1) * k) ++ pow x m)
        _ = (rel, pre ++ pow y k ++ pow x m) := by rw [hy_split]; simp [pre, List.append_assoc]
        _ ∼ (rel, pre ++ pow x (2 * m) ++ pow y k) := hdbl
        _ = (rel, (pre ++ pow x (2 * m)) ++ pow y k) := rfl
        _ ∼ (rel, pow y k ++ (pre ++ pow x (2 * m))) := ac_rotR _ _ _
        _ = (rel, (pow y k ++ pow Y ((d' + 1) * k + 1)) ++ ([X] ++ pow y (d' * k) ++ pow x (2 * m))) := by
          simp [pre, List.append_assoc]
        _ ∼ (rel, pow Y (d' * k + 1) ++ ([X] ++ pow y (d' * k) ++ pow x (2 * m))) :=
          ac_feqR _ (feq_app_right _ hY_cancel)
        _ = (rel, pow Y (d' * k + 1) ++ [X] ++ pow y (d' * k) ++ pow x (2 * m)) := by simp [List.append_assoc]
    have h2 := ih (2 * m)
    have hpow : 2 * m * 2 ^ d' = m * 2 ^ (d' + 1) := mul_two_pow_succ m d'
    rw [hpow] at h2
    exact ACReach.trans h1 h2

/-- **Table 1 Family 6A (ALL q ≥ 1, ALL k ≥ 1 — Exponential Peak O(2^q)):**
    MS(q * k, x^2 y^k X Y^k) ~ < x, y > -/
theorem family_6A_triv (q k : Nat) :
    MS (q * k) ([x, x] ++ pow y k ++ [X] ++ pow Y k) ∼ ([x], [y]) := by
  let rel := [X] ++ pow Y k ++ [x, x] ++ pow y k
  have h2ge1 : 2 ^ q ≥ 1 := Nat.one_le_two_pow
  have hfin : [Y, X] ++ pow x (2 ^ q) ≈ᶠ [Y] ++ pow x (2 ^ q - 1) := by
    have : 2 ^ q = 1 + (2 ^ q - 1) := by omega
    calc [Y, X] ++ pow x (2 ^ q)
      _ = [Y] ++ [X, x] ++ pow x (2 ^ q - 1) := by rw [this, pow_add]; simp [pow]
      _ ≈ᶠ [Y] ++ pow x (2 ^ q - 1) := feq_cancel_mid_bar [Y] _ x
  calc MS (q * k) ([x, x] ++ pow y k ++ [X] ++ pow Y k)
    _ = (([X] ++ pow y (q * k) ++ [x]) ++ pow Y (q * k + 1), ([x, x] ++ pow y k) ++ ([X] ++ pow Y k)) := by
      simp [MS, r0, List.append_assoc]
    _ ∼ (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x]), ([x, x] ++ pow y k) ++ ([X] ++ pow Y k)) := ac_rotL _ _ _
    _ ∼ (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x]), ([X] ++ pow Y k) ++ ([x, x] ++ pow y k)) := ac_rotR _ _ _
    _ ∼ (rel, pow Y (q * k + 1) ++ [X] ++ pow y (q * k) ++ pow x 1) := by
      simpa [rel, pow, List.append_assoc] using
        ACReach.swap (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x])) (([X] ++ pow Y k) ++ ([x, x] ++ pow y k))
    _ ∼ (rel, [Y, X] ++ pow x (1 * 2 ^ q)) := family_6A_passes k q 1
    _ ∼ (rel, [Y] ++ pow x (2 ^ q - 1)) := by simp only [Nat.one_mul]; exact ac_feqR rel hfin
    _ ∼ ([Y] ++ pow x (2 ^ q - 1), rel) := ACReach.swap _ _
    _ ∼ ([x], [y]) := bs_qk_phase2 x (Or.inl rfl) (2 ^ q - 1) k

-- Family 6B passes: rel = [x] ++ pow y k ++ [X, X] ++ pow Y k (note: inv([y^k, x^2, Y^k, X])!)
theorem family_6B_passes (k : Nat) : ∀ d m remY remy,
    ([x] ++ pow y k ++ [X, X] ++ pow Y k,
     pow Y (d * k + remY) ++ pow X m ++ pow y (d * k + remy) ++ [x]) ∼
    ([x] ++ pow y k ++ [X, X] ++ pow Y k,
     pow Y remY ++ pow X (m * 2 ^ d) ++ pow y remy ++ [x]) := by
  intro d
  induction d with
  | zero => intro m remY remy; simp; exact ACReach.refl _
  | succ d' ih =>
    intro m remY remy
    let rel := [x] ++ pow y k ++ [X, X] ++ pow Y k
    have hstep : (pow Y k ++ [X]) ++ rel ≈ᶠ [X] ++ [X] ++ pow Y k := by
      calc (pow Y k ++ [X]) ++ rel
        _ = pow Y k ++ [X, x] ++ (pow y k ++ [X, X] ++ pow Y k) := by simp [rel, List.append_assoc]
        _ ≈ᶠ pow Y k ++ (pow y k ++ [X, X] ++ pow Y k) := feq_cancel_mid_bar _ _ x
        _ = (pow Y k ++ pow y k) ++ ([X, X] ++ pow Y k) := by simp [List.append_assoc]
        _ ≈ᶠ [] ++ ([X, X] ++ pow Y k) := feq_app_right _ (feq_pow_cancel_eq Y k)
        _ = [X] ++ [X] ++ pow Y k := rfl
    let pre := pow y ((d' + 1) * k + remy) ++ [x] ++ pow Y (d' * k + remY)
    have hdbl := bs_double_right rel [X] (pow Y k) hstep pre m 0
    simp only [Nat.zero_add, wpow_zero, List.append_nil, wpow_singleton] at hdbl
    have hY_split : pow Y ((d' + 1) * k + remY) = pow Y (d' * k + remY) ++ pow Y k := by
      have : (d' + 1) * k + remY = (d' * k + remY) + k := by rw [Nat.succ_mul]; omega
      rw [this, pow_add]
    have hy_cancel : pow Y k ++ pow y ((d' + 1) * k + remy) ≈ᶠ pow y (d' * k + remy) := by
      have : (d' + 1) * k + remy = k + (d' * k + remy) := by rw [Nat.succ_mul]; omega
      calc pow Y k ++ pow y ((d' + 1) * k + remy)
        _ = (pow Y k ++ pow y k) ++ pow y (d' * k + remy) := by rw [this, pow_add, List.append_assoc]
        _ ≈ᶠ [] ++ pow y (d' * k + remy) := feq_app_right _ (feq_pow_cancel_eq Y k)
        _ = pow y (d' * k + remy) := rfl
    have h1 : (rel, pow Y ((d' + 1) * k + remY) ++ pow X m ++ pow y ((d' + 1) * k + remy) ++ [x]) ∼
        (rel, pow Y (d' * k + remY) ++ pow X (2 * m) ++ pow y (d' * k + remy) ++ [x]) := by
      calc (rel, pow Y ((d' + 1) * k + remY) ++ pow X m ++ pow y ((d' + 1) * k + remy) ++ [x])
        _ = (rel, (pow Y (d' * k + remY) ++ pow Y k ++ pow X m) ++ (pow y ((d' + 1) * k + remy) ++ [x])) := by
          rw [hY_split]; simp [List.append_assoc]
        _ ∼ (rel, (pow y ((d' + 1) * k + remy) ++ [x]) ++ (pow Y (d' * k + remY) ++ pow Y k ++ pow X m)) := ac_rotR _ _ _
        _ = (rel, pre ++ pow Y k ++ pow X m) := by simp [pre, List.append_assoc]
        _ ∼ (rel, pre ++ pow X (2 * m) ++ pow Y k) := hdbl
        _ = (rel, (pre ++ pow X (2 * m)) ++ pow Y k) := rfl
        _ ∼ (rel, pow Y k ++ (pre ++ pow X (2 * m))) := ac_rotR _ _ _
        _ = (rel, (pow Y k ++ pow y ((d' + 1) * k + remy)) ++ ([x] ++ pow Y (d' * k + remY) ++ pow X (2 * m))) := by
          simp [pre, List.append_assoc]
        _ ∼ (rel, pow y (d' * k + remy) ++ ([x] ++ pow Y (d' * k + remY) ++ pow X (2 * m))) :=
          ac_feqR _ (feq_app_right _ hy_cancel)
        _ = (rel, (pow y (d' * k + remy) ++ [x]) ++ (pow Y (d' * k + remY) ++ pow X (2 * m))) := by simp [List.append_assoc]
        _ ∼ (rel, (pow Y (d' * k + remY) ++ pow X (2 * m)) ++ (pow y (d' * k + remy) ++ [x])) := ac_rotR _ _ _
        _ = (rel, pow Y (d' * k + remY) ++ pow X (2 * m) ++ pow y (d' * k + remy) ++ [x]) := by simp [List.append_assoc]
    have h2 := ih (2 * m) remY remy
    have hpow : 2 * m * 2 ^ d' = m * 2 ^ (d' + 1) := mul_two_pow_succ m d'
    rw [hpow] at h2
    exact ACReach.trans h1 h2

-- Helper: reduce rel = [x] ++ pow y k ++ [X, X] ++ pow Y k to bs_qk_phase2 X form
theorem bs_6B_finish (M k : Nat) :
    ([x] ++ pow y k ++ [X, X] ++ pow Y k, [Y] ++ pow X M) ∼ ([x], [y]) := by
  have hinv_r : inv ([x] ++ pow y k ++ [X, X] ++ pow Y k) = pow y k ++ [x, x] ++ pow Y k ++ [X] := by
    simp [inv_append, List.append_assoc]
  -- Wait: bs_qk_phase2 X expects ([Y] ++ pow X M, [x] ++ pow Y k ++ [X, X] ++ pow y k)!
  -- Notice our `rel` is `[x] ++ pow y k ++ [X, X] ++ pow Y k` = `rot(inv([x] ++ pow Y k ++ [X, X] ++ pow y k))`?
  -- Check: inv([x] ++ pow Y k ++ [X, X] ++ pow y k) = pow Y k ++ [x, x] ++ pow y k ++ [X] (NOT our rel).
  -- Instead, `[x] ++ pow y k ++ [X, X] ++ pow Y k` has `y` and `Y` swapped compared to `bs_qk_phase2 X`:
  -- Wait: `sigmaW([x] ++ pow Y k ++ [X, X] ++ pow y k) = [x] ++ pow y k ++ [X, X] ++ pow Y k`!
  -- AND `sigmaW([Y] ++ pow X M) = [y] ++ pow X M` ~ `[Y] ++ pow X M` (by inv + rot? No, inv([y] ++ pow X M) = pow x M ++ [Y])!
  -- Even simpler: direct 10-line subst using `subst_pow_by_word` on `[x] ++ pow y k ++ [X, X] ++ pow Y k`!
  have h1 := subst_pow_by_word y (pow X M) k ([X, X] ++ pow Y k ++ [x])
  have h2 := subst_pow_by_word Y (pow x M) k ([x] ++ pow X (k * M) ++ [X, X])
  have hinv0 : inv ([Y] ++ pow X M) = pow x M ++ [y] := by simp
  have hcancel : pow x (k * M) ++ ([x] ++ pow X (k * M) ++ [X, X]) ≈ᶠ [X] := by
    have hc1 : pow x (k * M) ++ [x] = [x] ++ pow x (k * M) := by
      have : [x] = pow x 1 := rfl
      rw [this, ← pow_add, ← pow_add, Nat.add_comm]
    calc pow x (k * M) ++ ([x] ++ pow X (k * M) ++ [X, X])
      _ = ([x] ++ pow x (k * M)) ++ pow X (k * M) ++ [X, X] := by rw [← hc1]; simp [List.append_assoc]
      _ = [x] ++ (pow x (k * M) ++ pow X (k * M)) ++ [X, X] := by simp [List.append_assoc]
      _ ≈ᶠ [x] ++ [] ++ [X, X] := feq_app_right _ (feq_app_left [x] (feq_pow_cancel_eq x (k * M)))
      _ = [] ++ [x, X] ++ [X] := rfl
      _ ≈ᶠ [] ++ [X] := feq_cancel_mid [] [X] x
      _ = [X] := rfl
  calc ([x] ++ pow y k ++ [X, X] ++ pow Y k, [Y] ++ pow X M)
    _ ∼ ([Y] ++ pow X M, [x] ++ pow y k ++ [X, X] ++ pow Y k) := ACReach.swap _ _
    _ = ([Y] ++ pow X M, ([x] ++ pow y k) ++ ([X, X] ++ pow Y k)) := by simp [List.append_assoc]
    _ ∼ ([Y] ++ pow X M, ([X, X] ++ pow Y k) ++ ([x] ++ pow y k)) := ac_rotR _ _ _
    _ = ([Y] ++ pow X M, ([X, X] ++ pow Y k ++ [x]) ++ pow y k) := by simp [List.append_assoc]
    _ ∼ ([Y] ++ pow X M, wpow (pow X M) k ++ ([X, X] ++ pow Y k ++ [x])) := h1
    _ = ([Y] ++ pow X M, (pow X (k * M) ++ [X, X]) ++ (pow Y k ++ [x])) := by rw [wpow_pow]; simp [List.append_assoc]
    _ ∼ ([Y] ++ pow X M, (pow Y k ++ [x]) ++ (pow X (k * M) ++ [X, X])) := ac_rotR _ _ _
    _ = ([Y] ++ pow X M, pow Y k ++ ([x] ++ pow X (k * M) ++ [X, X])) := by simp [List.append_assoc]
    _ ∼ ([Y] ++ pow X M, ([x] ++ pow X (k * M) ++ [X, X]) ++ pow Y k) := ac_rotR _ _ _
    _ ∼ (inv ([Y] ++ pow X M), ([x] ++ pow X (k * M) ++ [X, X]) ++ pow Y k) := ACReach.invL _ _
    _ = (pow x M ++ [y], ([x] ++ pow X (k * M) ++ [X, X]) ++ pow Y k) := by rw [hinv0]
    _ ∼ ([y] ++ pow x M, ([x] ++ pow X (k * M) ++ [X, X]) ++ pow Y k) := ac_rotL _ _ _
    _ ∼ ([y] ++ pow x M, wpow (pow x M) k ++ ([x] ++ pow X (k * M) ++ [X, X])) := h2
    _ = ([y] ++ pow x M, pow x (k * M) ++ ([x] ++ pow X (k * M) ++ [X, X])) := by rw [wpow_pow]
    _ ∼ ([y] ++ pow x M, [X]) := ac_feqR _ hcancel
    _ ∼ ([y] ++ pow x M, inv [X]) := ac_invR _ _
    _ = ([y] ++ pow x M, [x]) := rfl
    _ ∼ (pow x M ++ [y], [x]) := ac_rotL _ _ _
    _ ∼ ([y], [x]) := ac_strip_pow_L y x M
    _ ∼ ([x], [y]) := ACReach.swap [y] [x]

/-- **Table 1 Family 6B (ALL q ≥ 1, ALL k ≥ 1 — Exponential Peak O(2^q)):**
    MS(q * k, x y^k x^2 Y^k X^2) ~ < x, y > -/
theorem family_6B_triv (q k : Nat) :
    MS (q * k) ([x] ++ pow y k ++ [x, x] ++ pow Y k ++ [X, X]) ∼ ([x], [y]) := by
  let rel := [x] ++ pow y k ++ [X, X] ++ pow Y k
  have hr1_rot : ([X] ++ ([x] ++ pow y k ++ [x, x] ++ pow Y k ++ [X])) ≈ᶠ pow y k ++ [x, x] ++ pow Y k ++ [X] := by
    calc [X] ++ ([x] ++ pow y k ++ [x, x] ++ pow Y k ++ [X])
      _ = [] ++ [X, x] ++ (pow y k ++ [x, x] ++ pow Y k ++ [X]) := by simp [List.append_assoc]
      _ ≈ᶠ [] ++ (pow y k ++ [x, x] ++ pow Y k ++ [X]) := feq_cancel_mid_bar [] _ x
      _ = pow y k ++ [x, x] ++ pow Y k ++ [X] := rfl
  have hr1_inv : inv (pow y k ++ [x, x] ++ pow Y k ++ [X]) = rel := by simp [rel, inv_append, List.append_assoc]
  have h2ge1 : 2 ^ q ≥ 1 := Nat.one_le_two_pow
  have hfin : [Y] ++ pow X (2 ^ q) ++ [x] ≈ᶠ [Y] ++ pow X (2 ^ q - 1) := by
    have : 2 ^ q = (2 ^ q - 1) + 1 := by omega
    calc [Y] ++ pow X (2 ^ q) ++ [x]
      _ = ([Y] ++ pow X (2 ^ q - 1)) ++ [X, x] ++ [] := by rw [this, pow_succ_right]; simp [List.append_assoc]
      _ ≈ᶠ ([Y] ++ pow X (2 ^ q - 1)) ++ [] := feq_cancel_mid_bar _ [] x
      _ = [Y] ++ pow X (2 ^ q - 1) := by simp
  calc MS (q * k) ([x] ++ pow y k ++ [x, x] ++ pow Y k ++ [X, X])
    _ = (([X] ++ pow y (q * k) ++ [x]) ++ pow Y (q * k + 1),
         ([x] ++ pow y k ++ [x, x] ++ pow Y k ++ [X]) ++ [X]) := by simp [MS, r0, List.append_assoc]
    _ ∼ (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x]),
         ([x] ++ pow y k ++ [x, x] ++ pow Y k ++ [X]) ++ [X]) := ac_rotL _ _ _
    _ ∼ (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x]),
         [X] ++ ([x] ++ pow y k ++ [x, x] ++ pow Y k ++ [X])) := ac_rotR _ _ _
    _ ∼ (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x]),
         pow y k ++ [x, x] ++ pow Y k ++ [X]) := ac_feqR _ hr1_rot
    _ ∼ (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x]),
         inv (pow y k ++ [x, x] ++ pow Y k ++ [X])) := ac_invR _ _
    _ ∼ (rel, pow Y (q * k + 1) ++ pow X 1 ++ pow y (q * k + 0) ++ [x]) := by
      rw [hr1_inv]; simpa [pow, List.append_assoc] using
        ACReach.swap (pow Y (q * k + 1) ++ ([X] ++ pow y (q * k) ++ [x])) rel
    _ ∼ (rel, pow Y 1 ++ pow X (1 * 2 ^ q) ++ pow y 0 ++ [x]) := family_6B_passes k q 1 1 0
    _ ∼ (rel, [Y] ++ pow X (2 ^ q - 1)) := by
      simp only [Nat.one_mul, pow, List.append_nil]; exact ac_feqR rel hfin
    _ ∼ ([x], [y]) := bs_6B_finish (2 ^ q - 1) k

-- ============================================================================
-- TABLE 1 FAMILY 14A & 14B (ALL n >= 1, Even + Odd Exponential-Peak):
--   14A: MS(n, X^2 Y^2 x y^2)  ~_AC  < x, y >
--   14B: MS(n, X^2 y^2 x Y^2)  ~_AC  < x, y >
-- ============================================================================
/-- **Table 1 Family 14A (ALL n ≥ 1 — Even + Odd Universal Exponential Peak):**
    MS(n, X^2 Y^2 x y^2) ~ < x, y > -/
theorem family_14A_triv (n : Nat) (hn : n ≥ 1) :
    MS n [X, X, Y, Y, x, y, y] ∼ ([x], [y]) := by
  let rel := [x, y, y, X, X, Y, Y]
  have hr1_rot : ([X, X, Y, Y] ++ [x, y, y]) = [X, X, Y, Y, x, y, y] := rfl
  have hr1_eq : [x, y, y] ++ [X, X, Y, Y] = rel := rfl
  have hbase : MS n [X, X, Y, Y, x, y, y] ∼ (rel, pow Y (n + 1) ++ pow X 1 ++ pow y n ++ [x]) := by
    calc MS n [X, X, Y, Y, x, y, y]
      _ = (([X] ++ pow y n ++ [x]) ++ pow Y (n + 1), [X, X, Y, Y] ++ [x, y, y]) := by simp [MS, r0, List.append_assoc]
      _ ∼ (pow Y (n + 1) ++ ([X] ++ pow y n ++ [x]), [X, X, Y, Y] ++ [x, y, y]) := ac_rotL _ _ _
      _ ∼ (pow Y (n + 1) ++ ([X] ++ pow y n ++ [x]), [x, y, y] ++ [X, X, Y, Y]) := ac_rotR _ _ _
      _ ∼ (rel, pow Y (n + 1) ++ pow X 1 ++ pow y n ++ [x]) := by
        rw [hr1_eq]; simpa [pow, List.append_assoc] using ACReach.swap (pow Y (n + 1) ++ ([X] ++ pow y n ++ [x])) rel
  -- Split on parity of n: n = 2*q (q >= 1) OR n = 2*q + 1 (q >= 0)
  by_cases heven : n % 2 = 0
  · let q := n / 2
    have hnq : n = q * 2 := by omega
    have h2ge1 : 2 ^ q ≥ 1 := Nat.one_le_two_pow
    have hfin : [Y] ++ pow X (2 ^ q) ++ [x] ≈ᶠ [Y] ++ pow X (2 ^ q - 1) := by
      have : 2 ^ q = (2 ^ q - 1) + 1 := by omega
      calc [Y] ++ pow X (2 ^ q) ++ [x]
        _ = ([Y] ++ pow X (2 ^ q - 1)) ++ [X, x] ++ [] := by rw [this, pow_succ_right]; simp [List.append_assoc]
        _ ≈ᶠ ([Y] ++ pow X (2 ^ q - 1)) ++ [] := feq_cancel_mid_bar _ [] x
        _ = [Y] ++ pow X (2 ^ q - 1) := by simp
    calc MS n [X, X, Y, Y, x, y, y]
      _ ∼ (rel, pow Y (q * 2 + 1) ++ pow X 1 ++ pow y (q * 2 + 0) ++ [x]) := by rw [← hnq]; exact hbase
      _ ∼ (rel, pow Y 1 ++ pow X (1 * 2 ^ q) ++ pow y 0 ++ [x]) := family_6B_passes 2 q 1 1 0
      _ ∼ (rel, [Y] ++ pow X (2 ^ q - 1)) := by
        simp only [Nat.one_mul, pow, List.append_nil]; exact ac_feqR rel hfin
      _ ∼ ([x], [y]) := bs_6B_finish (2 ^ q - 1) 2
  · let q := n / 2
    have hnq : n = q * 2 + 1 := by omega
    have hstep : ([Y, Y] ++ [X]) ++ rel ≈ᶠ [X] ++ [X] ++ [Y, Y] := by
      have hc : [Y, Y, X] ++ [x, y, y] ≈ᶠ [] := feq_inv_right [Y, Y, X]
      calc ([Y, Y] ++ [X]) ++ rel
        _ = ([Y, Y, X] ++ [x, y, y]) ++ [X, X, Y, Y] := by simp [rel]
        _ ≈ᶠ [] ++ [X, X, Y, Y] := feq_app_right _ hc
        _ = [X] ++ [X] ++ [Y, Y] := rfl
    let M := 2 ^ q
    have hMge1 : M ≥ 1 := Nat.one_le_two_pow
    have hdbl := bs_double_right rel [X] [Y, Y] hstep [y, x] M 0
    simp only [Nat.zero_add, wpow_zero, List.append_nil, wpow_singleton] at hdbl
    have hlast : [Y, Y] ++ ([y, x] ++ pow X (2 * M)) ≈ᶠ [Y] ++ pow X (2 * M - 1) := by
      have : 2 * M = 1 + (2 * M - 1) := by omega
      calc [Y, Y] ++ ([y, x] ++ pow X (2 * M))
        _ = [Y] ++ [Y, y] ++ ([x] ++ pow X (2 * M)) := by simp
        _ ≈ᶠ [Y] ++ ([x] ++ pow X (2 * M)) := feq_cancel_mid_bar [Y] _ y
        _ = [Y] ++ [x, X] ++ pow X (2 * M - 1) := by rw [this, pow_add]; simp [pow]
        _ ≈ᶠ [Y] ++ pow X (2 * M - 1) := feq_cancel_mid [Y] _ x
    have hbase_odd : MS n [X, X, Y, Y, x, y, y] ∼
        (rel, pow Y (q * 2 + 2) ++ pow X 1 ++ pow y (q * 2 + 1) ++ [x]) := by
      have h1 : n + 1 = q * 2 + 2 := by omega
      simpa [h1, hnq] using hbase
    have _ := hn
    calc MS n [X, X, Y, Y, x, y, y]
      _ ∼ (rel, pow Y (q * 2 + 2) ++ pow X 1 ++ pow y (q * 2 + 1) ++ [x]) := hbase_odd
      _ ∼ (rel, pow Y 2 ++ pow X (1 * 2 ^ q) ++ pow y 1 ++ [x]) := family_6B_passes 2 q 1 2 1
      _ = (rel, ([Y, Y] ++ pow X M) ++ [y, x]) := by simp [M, pow, List.append_assoc]
      _ ∼ (rel, [y, x] ++ ([Y, Y] ++ pow X M)) := ac_rotR _ _ _
      _ = (rel, [y, x] ++ [Y, Y] ++ pow X M) := by simp
      _ ∼ (rel, ([y, x] ++ pow X (2 * M)) ++ [Y, Y]) := hdbl
      _ ∼ (rel, [Y, Y] ++ ([y, x] ++ pow X (2 * M))) := ac_rotR _ _ _
      _ ∼ (rel, [Y] ++ pow X (2 * M - 1)) := ac_feqR rel hlast
      _ ∼ ([x], [y]) := bs_6B_finish (2 * M - 1) 2

/-- **Table 1 Family 14B (ALL n ≥ 1 — Exact σ-Dual of 14A):** -/
theorem family_14B_triv (n : Nat) (hn : n ≥ 1) :
    MS n [X, X, y, y, x, Y, Y] ∼ ([x], [y]) :=
  sigma_triv n [X, X, Y, Y, x, y, y] (family_14A_triv n hn)

-- ============================================================================
-- TABLE 1 FAMILY 20A & 20B (2-Parameter ALL n >= 1, ALL k : Int):
--   20A: MS(n, X Y^k X Y x y)  ~_AC  < x, y >
--   20B: MS(n, X y^k X y x Y)  ~_AC  < x, y >
-- ============================================================================
theorem family_20A_base (n : Nat) : MS n [X, X, Y, x, y] ∼ ([x], [y]) := by
  have h6a : MS n [x, x, y, X, Y] ∼ ([x], [y]) := by
    have := family_6A_triv n 1
    simpa [pow] using this
  have hsig : MS n [x, x, Y, X, y] ∼ ([x], [y]) := sigma_triv n [x, x, y, X, Y] h6a
  have hinv : inv ([Y, X, y, x, x]) = [X, X, Y, x, y] := rfl
  calc MS n [X, X, Y, x, y]
    _ = (r0 n, inv [Y, X, y, x, x]) := by rw [hinv]; rfl
    _ ∼ (r0 n, [Y, X, y, x, x]) := ACReach.symm (ac_invR (r0 n) [Y, X, y, x, x])
    _ = (r0 n, [Y, X, y] ++ [x, x]) := rfl
    _ ∼ (r0 n, [x, x] ++ [Y, X, y]) := ac_rotR _ _ _
    _ = MS n [x, x, Y, X, y] := rfl
    _ ∼ ([x], [y]) := hsig

/-- **Table 1 Family 20A (ALL n ≥ 1, ALL k ∈ ℤ — 2-Parameter Exponential Peak):** -/
theorem family_20A_triv (n : Nat) (k : Int) :
    MS n ([X] ++ zpow Y k ++ [X, Y, x, y]) ∼ ([x], [y]) := by
  have htau : tauW k [X, X, Y, x, y] ≈ᶠ ([X] ++ zpow Y k ++ [X, Y, x, y]) := by
    have h1 : zpow y (-k) = zpow Y k := (zpow_bar y k).symm
    have hm1_val : zpow y (-1) = [Y] := rfl
    calc tauW k [X, X, Y, x, y]
      _ = [X] ++ zpow y (-k) ++ [X] ++ (zpow y (-k) ++ zpow y (-1) ++ zpow y k) ++ [x, y] := by
        rw [hm1_val]; simp [tauW, tauL, List.append_assoc]
      _ ≈ᶠ [X] ++ zpow y (-k) ++ [X] ++ (zpow y (-k + -1) ++ zpow y k) ++ [x, y] :=
        feq_app_right [x, y] (feq_app_left ([X] ++ zpow y (-k) ++ [X]) (feq_app_right _ (feq_zpow_add y (-k) (-1))))
      _ ≈ᶠ [X] ++ zpow y (-k) ++ [X] ++ zpow y (-k + -1 + k) ++ [x, y] :=
        feq_app_right [x, y] (feq_app_left ([X] ++ zpow y (-k) ++ [X]) (feq_zpow_add y (-k + -1) k))
      _ = [X] ++ zpow Y k ++ [X, Y, x, y] := by
        have hm1 : (-k + -1 + k : Int) = -1 := by omega
        rw [hm1, hm1_val, h1]; simp [List.append_assoc]
  calc MS n ([X] ++ zpow Y k ++ [X, Y, x, y])
    _ ∼ MS n (tauW k [X, X, Y, x, y]) := ac_feqR (r0 n) (FEq.symm htau)
    _ ∼ ([x], [y]) := transport_lemma_triv n [X, X, Y, x, y] k (family_20A_base n)

/-- **Table 1 Family 20B (ALL n ≥ 1, ALL k ∈ ℤ — Exact σ-Dual of 20A):** -/
theorem family_20B_triv (n : Nat) (k : Int) :
    MS n ([X] ++ zpow y k ++ [X, y, x, Y]) ∼ ([x], [y]) := by
  have h := sigma_triv n ([X] ++ zpow Y k ++ [X, Y, x, y]) (family_20A_triv n k)
  simpa [sigmaW_append, sigmaW_zpow] using h

-- ============================================================================
-- TABLE 1 FAMILY 21A & 21B (2-Parameter ALL n >= 1, ALL k : Int):
--   21A: MS(n, X Y^k X Y^2 x y^2)  ~_AC  < x, y >
--   21B: MS(n, X y^k X y^2 x Y^2)  ~_AC  < x, y >
-- ============================================================================
/-- **Table 1 Family 21A (ALL n ≥ 1, ALL k ∈ ℤ — τ_k-Lift of Family 14A):** -/
theorem family_21A_triv (n : Nat) (hn : n ≥ 1) (k : Int) :
    MS n ([X] ++ zpow Y k ++ [X, Y, Y, x, y, y]) ∼ ([x], [y]) := by
  have htau : tauW k [X, X, Y, Y, x, y, y] ≈ᶠ ([X] ++ zpow Y k ++ [X, Y, Y, x, y, y]) := by
    have h1 : zpow y (-k) = zpow Y k := (zpow_bar y k).symm
    have hm2_val : zpow y (-2) = [Y, Y] := rfl
    calc tauW k [X, X, Y, Y, x, y, y]
      _ = [X] ++ zpow y (-k) ++ [X] ++ (zpow y (-k) ++ zpow y (-2) ++ zpow y k) ++ [x, y, y] := by
        rw [hm2_val]; simp [tauW, tauL, List.append_assoc]
      _ ≈ᶠ [X] ++ zpow y (-k) ++ [X] ++ (zpow y (-k + -2) ++ zpow y k) ++ [x, y, y] :=
        feq_app_right [x, y, y] (feq_app_left ([X] ++ zpow y (-k) ++ [X]) (feq_app_right _ (feq_zpow_add y (-k) (-2))))
      _ ≈ᶠ [X] ++ zpow y (-k) ++ [X] ++ zpow y (-k + -2 + k) ++ [x, y, y] :=
        feq_app_right [x, y, y] (feq_app_left ([X] ++ zpow y (-k) ++ [X]) (feq_zpow_add y (-k + -2) k))
      _ = [X] ++ zpow Y k ++ [X, Y, Y, x, y, y] := by
        have hm2 : (-k + -2 + k : Int) = -2 := by omega
        rw [hm2, hm2_val, h1]; simp [List.append_assoc]
  calc MS n ([X] ++ zpow Y k ++ [X, Y, Y, x, y, y])
    _ ∼ MS n (tauW k [X, X, Y, Y, x, y, y]) := ac_feqR (r0 n) (FEq.symm htau)
    _ ∼ ([x], [y]) := transport_lemma_triv n [X, X, Y, Y, x, y, y] k (family_14A_triv n hn)

/-- **Table 1 Family 21B (ALL n ≥ 1, ALL k ∈ ℤ — Exact σ-Dual of 21A):** -/
theorem family_21B_triv (n : Nat) (hn : n ≥ 1) (k : Int) :
    MS n ([X] ++ zpow y k ++ [X, y, y, x, Y, Y]) ∼ ([x], [y]) := by
  have h := sigma_triv n ([X] ++ zpow Y k ++ [X, Y, Y, x, y, y]) (family_21A_triv n hn k)
  simpa [sigmaW_append, sigmaW_zpow] using h

#print axioms family_1_triv
#print axioms family_3_triv
#print axioms family_6A_triv
#print axioms family_6B_triv
#print axioms family_14A_triv
#print axioms family_14B_triv
#print axioms family_20A_triv
#print axioms family_20B_triv
#print axioms family_21A_triv
#print axioms family_21B_triv

-- ============================================================================
-- TABLE 1 FAMILY 11A & 11B (ALL n >= 1 — Hidden BS(1,2) on a = X Y):
--   11A: MS(n, X y x y x Y)  ~_AC  < x, y >
--   11B: MS(n, X Y x Y x y)  ~_AC  < x, y >
-- ============================================================================
theorem strip_wpow_R (a : Word) : ∀ d (pre : Word),
    (a, pre ++ wpow a d) ∼ (a, pre) := by
  intro d
  induction d with
  | zero => intro pre; simp; exact ACReach.refl _
  | succ j ih =>
    intro pre
    have hp : wpow a (j + 1) = wpow a j ++ a := wpow_succ_right a j
    have hm : (pre ++ wpow a j ++ a) ++ inv a ≈ᶠ pre ++ wpow a j := by
      calc (pre ++ wpow a j ++ a) ++ inv a
        _ = (pre ++ wpow a j) ++ (a ++ inv a) := by simp [List.append_assoc]
        _ ≈ᶠ (pre ++ wpow a j) ++ [] := feq_app_left _ (feq_inv_right a)
        _ = pre ++ wpow a j := by simp
    calc (a, pre ++ wpow a (j + 1))
      _ = (a, pre ++ wpow a j ++ a) := by rw [hp]; simp [List.append_assoc]
      _ ∼ (a, (pre ++ wpow a j ++ a) ++ inv a) := ac_mulRR_inv _ _
      _ ∼ (a, pre ++ wpow a j) := ac_feqR _ hm
      _ ∼ (a, pre) := ih pre

-- Family 11A Phase 1 loop: (rel11, [X] ++ pow y (d+1) ++ [x] ++ pow Y n ++ pow X (k+1) ++ [Y, X, Y, x])
--                       ~ (rel11, [X] ++ pow y 1 ++ [x] ++ pow Y n ++ pow X (k+d+1) ++ [Y, X, Y, x])
theorem f11A_phase1_loop (n : Nat) : ∀ d k,
    ([y, X, Y, X, Y, x], [X] ++ pow y (d + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y, x]) ∼
    ([y, X, Y, X, Y, x], [X] ++ pow y 1 ++ [x] ++ pow Y n ++ pow X (k + d + 1) ++ [Y, X, Y, x]) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    let rel11 := [y, X, Y, X, Y, x]
    have hr1 : [x] ++ ([X] ++ pow y (d' + 2) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) ≈ᶠ
        [y] ++ (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) := by
      calc [x] ++ ([X] ++ pow y (d' + 2) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y])
        _ = [] ++ [x, X] ++ ([y] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) := by
          simp [pow, List.append_assoc]
        _ ≈ᶠ [] ++ ([y] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) := feq_cancel_mid [] _ x
        _ = [y] ++ (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) := rfl
    have hr2 : (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) ++ [y] ≈ᶠ
        pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X] := by
      calc (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) ++ [y]
        _ = (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X]) ++ [Y, y] ++ [] := by simp [List.append_assoc]
        _ ≈ᶠ (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X]) ++ [] := feq_cancel_mid_bar _ [] y
        _ = pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X] := by simp
    have hconj : ([X] ++ (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X]) ++ inv [X]) ≈ᶠ
        [X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y] := by
      calc [X] ++ (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X]) ++ inv [X]
        _ = ([X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y]) ++ [X, x] ++ [] := by simp [List.append_assoc]
        _ ≈ᶠ ([X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y]) ++ [] := feq_cancel_mid_bar _ [] x
        _ = [X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y] := by simp
    have hmul : ([X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y]) ++ rel11 ≈ᶠ
        [X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 2) ++ [Y, X, Y, x] := by
      calc ([X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y]) ++ rel11
        _ = ([X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1)) ++ [Y, y] ++ [X, Y, X, Y, x] := by
          simp [rel11, List.append_assoc]
        _ ≈ᶠ ([X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1)) ++ [X, Y, X, Y, x] := feq_cancel_mid_bar _ _ y
        _ = [X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 2) ++ [Y, X, Y, x] := by
          rw [pow_succ_right X (k + 1)]; simp [List.append_assoc]
    have hstep : (rel11, [X] ++ pow y (d' + 2) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y, x]) ∼
        (rel11, [X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 2) ++ [Y, X, Y, x]) := by
      calc (rel11, [X] ++ pow y (d' + 2) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y, x])
        _ = (rel11, ([X] ++ pow y (d' + 2) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) ++ [x]) := by
          simp [List.append_assoc]
        _ ∼ (rel11, [x] ++ ([X] ++ pow y (d' + 2) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y])) := ac_rotR _ _ _
        _ ∼ (rel11, [y] ++ (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y])) := ac_feqR _ hr1
        _ ∼ (rel11, (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X, Y]) ++ [y]) := ac_rotR _ _ _
        _ ∼ (rel11, pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X]) := ac_feqR _ hr2
        _ ∼ (rel11, [X] ++ (pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y, X]) ++ inv [X]) := ac_conjR_word [X] _ _
        _ ∼ (rel11, [X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y]) := ac_feqR _ hconj
        _ ∼ (rel11, ([X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 1) ++ [Y]) ++ rel11) := ac_mulRR _ _
        _ ∼ (rel11, [X] ++ pow y (d' + 1) ++ [x] ++ pow Y n ++ pow X (k + 2) ++ [Y, X, Y, x]) := ac_feqR _ hmul
    have hrest := ih (k + 1)
    have ha : k + 1 + d' + 1 = k + (d' + 1) + 1 := by omega
    rw [ha] at hrest
    exact ACReach.trans hstep hrest

-- Family 11A Phase 2 inner doubling on rel11b = [x, y, X, Y, X, Y]:
--   (rel11b, wpow [X, Y] d ++ pre ++ wpow [X, Y] k ++ [Y]) ~ (rel11b, pre ++ wpow [X, Y] (k + 2 * d) ++ [Y])
theorem f11A_inner_dbl (pre : Word) : ∀ d k,
    ([x, y, X, Y, X, Y], wpow [X, Y] d ++ pre ++ wpow [X, Y] k ++ [Y]) ∼
    ([x, y, X, Y, X, Y], pre ++ wpow [X, Y] (k + 2 * d) ++ [Y]) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    let rel := [x, y, X, Y, X, Y]
    have hm : (([Y] ++ wpow [X, Y] d' ++ pre ++ wpow [X, Y] k ++ [Y]) ++ [X]) ++ rel ≈ᶠ
        [Y] ++ (wpow [X, Y] d' ++ pre ++ wpow [X, Y] (k + 2)) := by
      have hc : [Y, X] ++ [x, y] ≈ᶠ [] := feq_inv_right [Y, X]
      have hkp : wpow [X, Y] k ++ [X, Y, X, Y] = wpow [X, Y] (k + 2) := by
        rw [wpow_succ_right [X, Y] (k + 1), wpow_succ_right [X, Y] k]; simp [List.append_assoc]
      calc (([Y] ++ wpow [X, Y] d' ++ pre ++ wpow [X, Y] k ++ [Y]) ++ [X]) ++ rel
        _ = ([Y] ++ wpow [X, Y] d' ++ pre ++ wpow [X, Y] k) ++ ([Y, X] ++ [x, y]) ++ [X, Y, X, Y] := by
          simp [rel, List.append_assoc]
        _ ≈ᶠ ([Y] ++ wpow [X, Y] d' ++ pre ++ wpow [X, Y] k) ++ [] ++ [X, Y, X, Y] := feq_app_right _ (feq_app_left _ hc)
        _ = [Y] ++ (wpow [X, Y] d' ++ pre ++ (wpow [X, Y] k ++ [X, Y, X, Y])) := by simp [List.append_assoc]
        _ = [Y] ++ (wpow [X, Y] d' ++ pre ++ wpow [X, Y] (k + 2)) := by rw [hkp]
    have hstep : (rel, wpow [X, Y] (d' + 1) ++ pre ++ wpow [X, Y] k ++ [Y]) ∼
        (rel, wpow [X, Y] d' ++ pre ++ wpow [X, Y] (k + 2) ++ [Y]) := by
      calc (rel, wpow [X, Y] (d' + 1) ++ pre ++ wpow [X, Y] k ++ [Y])
        _ = (rel, [X] ++ ([Y] ++ wpow [X, Y] d' ++ pre ++ wpow [X, Y] k ++ [Y])) := by simp [wpow, List.append_assoc]
        _ ∼ (rel, ([Y] ++ wpow [X, Y] d' ++ pre ++ wpow [X, Y] k ++ [Y]) ++ [X]) := ac_rotR _ _ _
        _ ∼ (rel, (([Y] ++ wpow [X, Y] d' ++ pre ++ wpow [X, Y] k ++ [Y]) ++ [X]) ++ rel) := ac_mulRR _ _
        _ ∼ (rel, [Y] ++ (wpow [X, Y] d' ++ pre ++ wpow [X, Y] (k + 2))) := ac_feqR _ hm
        _ ∼ (rel, (wpow [X, Y] d' ++ pre ++ wpow [X, Y] (k + 2)) ++ [Y]) := ac_rotR _ _ _
        _ = (rel, wpow [X, Y] d' ++ pre ++ wpow [X, Y] (k + 2) ++ [Y]) := by simp [List.append_assoc]
    have hrest := ih (k + 2)
    have ha : k + 2 + 2 * d' = k + 2 * (d' + 1) := by omega
    rw [ha] at hrest
    exact ACReach.trans hstep hrest

theorem f11A_phase2_passes : ∀ d m,
    ([x, y, X, Y, X, Y], pow Y (d + 1) ++ wpow [X, Y] m ++ pow X d) ∼
    ([x, y, X, Y, X, Y], [Y] ++ wpow [X, Y] ((m + 2) * 2 ^ d - 2)) := by
  intro d
  induction d with
  | zero =>
    intro m
    have h1 : (m + 2) * 2 ^ 0 - 2 = m := by simp
    rw [h1]; simp [pow]; exact ACReach.refl _
  | succ d' ih =>
    intro m
    let rel := [x, y, X, Y, X, Y]
    let pre := pow X (d' + 1) ++ pow Y (d' + 1)
    have hinner := f11A_inner_dbl pre m 0
    simp only [Nat.zero_add, wpow_zero, List.append_nil] at hinner
    have hlast : ((pow X d' ++ pow Y (d' + 1) ++ wpow [X, Y] (2 * m) ++ [Y]) ++ [X]) ++ rel ≈ᶠ
        pow X d' ++ (pow Y (d' + 1) ++ wpow [X, Y] (2 * m + 2)) := by
      have hc : [Y, X] ++ [x, y] ≈ᶠ [] := feq_inv_right [Y, X]
      have hkp : wpow [X, Y] (2 * m) ++ [X, Y, X, Y] = wpow [X, Y] (2 * m + 2) := by
        rw [wpow_succ_right [X, Y] (2 * m + 1), wpow_succ_right [X, Y] (2 * m)]; simp [List.append_assoc]
      calc ((pow X d' ++ pow Y (d' + 1) ++ wpow [X, Y] (2 * m) ++ [Y]) ++ [X]) ++ rel
        _ = (pow X d' ++ pow Y (d' + 1) ++ wpow [X, Y] (2 * m)) ++ ([Y, X] ++ [x, y]) ++ [X, Y, X, Y] := by
          simp [rel, List.append_assoc]
        _ ≈ᶠ (pow X d' ++ pow Y (d' + 1) ++ wpow [X, Y] (2 * m)) ++ [] ++ [X, Y, X, Y] := feq_app_right _ (feq_app_left _ hc)
        _ = pow X d' ++ (pow Y (d' + 1) ++ (wpow [X, Y] (2 * m) ++ [X, Y, X, Y])) := by simp [List.append_assoc]
        _ = pow X d' ++ (pow Y (d' + 1) ++ wpow [X, Y] (2 * m + 2)) := by rw [hkp]
    have h1 : (rel, pow Y (d' + 2) ++ wpow [X, Y] m ++ pow X (d' + 1)) ∼
        (rel, pow Y (d' + 1) ++ wpow [X, Y] (2 * m + 2) ++ pow X d') := by
      calc (rel, pow Y (d' + 2) ++ wpow [X, Y] m ++ pow X (d' + 1))
        _ = (rel, pow Y (d' + 2) ++ (wpow [X, Y] m ++ pow X (d' + 1))) := by simp [List.append_assoc]
        _ ∼ (rel, (wpow [X, Y] m ++ pow X (d' + 1)) ++ pow Y (d' + 2)) := ac_rotR _ _ _
        _ = (rel, wpow [X, Y] m ++ pre ++ [Y]) := by rw [pow_succ_right Y (d' + 1)]; simp [pre, List.append_assoc]
        _ ∼ (rel, pre ++ wpow [X, Y] (2 * m) ++ [Y]) := hinner
        _ = (rel, [X] ++ (pow X d' ++ pow Y (d' + 1) ++ wpow [X, Y] (2 * m) ++ [Y])) := by
          simp [pre, pow, List.append_assoc]
        _ ∼ (rel, (pow X d' ++ pow Y (d' + 1) ++ wpow [X, Y] (2 * m) ++ [Y]) ++ [X]) := ac_rotR _ _ _
        _ ∼ (rel, ((pow X d' ++ pow Y (d' + 1) ++ wpow [X, Y] (2 * m) ++ [Y]) ++ [X]) ++ rel) := ac_mulRR _ _
        _ ∼ (rel, pow X d' ++ (pow Y (d' + 1) ++ wpow [X, Y] (2 * m + 2))) := ac_feqR _ hlast
        _ ∼ (rel, (pow Y (d' + 1) ++ wpow [X, Y] (2 * m + 2)) ++ pow X d') := ac_rotR _ _ _
        _ = (rel, pow Y (d' + 1) ++ wpow [X, Y] (2 * m + 2) ++ pow X d') := by simp [List.append_assoc]
    have h2 := ih (2 * m + 2)
    have hpow : (2 * m + 2 + 2) * 2 ^ d' - 2 = (m + 2) * 2 ^ (d' + 1) - 2 := by
      have hm2 : 2 * m + 2 + 2 = 2 * (m + 2) := by omega
      rw [hm2, mul_two_pow_succ (m + 2) d']
    rw [hpow] at h2
    exact ACReach.trans h1 h2

/-- **Table 1 Family 11A (ALL n ≥ 1 — Exponential Peak O(2^{n+1})):**
    MS(n, X y x y x Y) ~ < x, y > -/
theorem family_11A_triv (n : Nat) (hn : n ≥ 1) : MS n [X, y, x, y, x, Y] ∼ ([x], [y]) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let rel11 := [y, X, Y, X, Y, x]
  let rel11b := [x, y, X, Y, X, Y]
  have hinv_init : inv [X, y, x, y, x, Y] = rel11 := rfl
  have hm0 : r0 (m + 1) ++ rel11 ≈ᶠ [X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ pow X 1 ++ [Y, X, Y, x] := by
    have hp : pow Y (m + 2) = pow Y (m + 1) ++ [Y] := pow_succ_right Y (m + 1)
    calc r0 (m + 1) ++ rel11
      _ = ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1)) ++ [Y, y] ++ [X, Y, X, Y, x] := by
        simp [r0, rel11, hp, List.append_assoc]
      _ ≈ᶠ ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1)) ++ [X, Y, X, Y, x] := feq_cancel_mid_bar _ _ y
      _ = [X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ pow X 1 ++ [Y, X, Y, x] := by simp [pow, List.append_assoc]
  have hloop1 := f11A_phase1_loop (m + 1) m 0
  simp only [Nat.zero_add] at hloop1
  have hfin1_a : [x] ++ ([X] ++ pow y 1 ++ [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y]) ≈ᶠ
      [y] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y]) := by
    calc [x] ++ ([X] ++ pow y 1 ++ [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y])
      _ = [] ++ [x, X] ++ ([y] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y])) := by simp [pow, List.append_assoc]
      _ ≈ᶠ [] ++ ([y] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y])) := feq_cancel_mid [] _ x
      _ = [y] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y]) := rfl
  have hfin1_b : ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y]) ++ [y] ≈ᶠ
      [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X] := by
    calc ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y]) ++ [y]
      _ = ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X]) ++ [Y, y] ++ [] := by simp [List.append_assoc]
      _ ≈ᶠ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X]) ++ [] := feq_cancel_mid_bar _ [] y
      _ = [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X] := by simp
  have hfin1_c : [X] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X]) ++ inv [X] ≈ᶠ
      (pow Y (m + 1) ++ pow X (m + 1)) ++ [Y] := by
    calc [X] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X]) ++ inv [X]
      _ = [] ++ [X, x] ++ ((pow Y (m + 1) ++ pow X (m + 1) ++ [Y]) ++ [X, x] ++ []) := by simp [List.append_assoc]
      _ ≈ᶠ [] ++ ((pow Y (m + 1) ++ pow X (m + 1) ++ [Y]) ++ [X, x] ++ []) := feq_cancel_mid_bar [] _ x
      _ = (pow Y (m + 1) ++ pow X (m + 1) ++ [Y]) ++ [X, x] ++ [] := rfl
      _ ≈ᶠ (pow Y (m + 1) ++ pow X (m + 1) ++ [Y]) ++ [] := feq_cancel_mid_bar _ [] x
      _ = (pow Y (m + 1) ++ pow X (m + 1)) ++ [Y] := by simp [List.append_assoc]
  have hphase2 := f11A_phase2_passes (m + 1) 0
  let M := (0 + 2) * 2 ^ (m + 1) - 2
  have hMge2 : M ≥ 2 := by
    have h2 : 2 ^ (m + 1) ≥ 2 := by
      have : 2 ^ m ≥ 1 := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    change 2 * 2 ^ (m + 1) - 2 ≥ 2; omega
  have hM1 : M = (M - 1) + 1 := by omega
  have hp3_1 : [X, Y, X, Y, x, y] ++ ([Y] ++ wpow [X, Y] M) ≈ᶠ
      [X, Y, X, Y] ++ ([Y] ++ wpow [X, Y] (M - 1)) := by
    calc [X, Y, X, Y, x, y] ++ ([Y] ++ wpow [X, Y] M)
      _ = [X, Y, X, Y, x] ++ [y, Y] ++ ([X, Y] ++ wpow [X, Y] (M - 1)) := by
        rw [hM1]; change _ = _; simp [wpow]
      _ ≈ᶠ [X, Y, X, Y, x] ++ ([X, Y] ++ wpow [X, Y] (M - 1)) := feq_cancel_mid _ _ y
      _ = [X, Y, X, Y] ++ [x, X] ++ ([Y] ++ wpow [X, Y] (M - 1)) := by simp
      _ ≈ᶠ [X, Y, X, Y] ++ ([Y] ++ wpow [X, Y] (M - 1)) := feq_cancel_mid _ _ x
  have hp3_rot : ([Y] ++ wpow [X, Y] (M - 1)) ++ [X, Y, X, Y] = [Y] ++ wpow [X, Y] (M + 1) := by
    have : M + 1 = (M - 1) + 2 := by omega
    rw [this, wpow_succ_right [X, Y] (M - 1 + 1), wpow_succ_right [X, Y] (M - 1)]; simp [List.append_assoc]
  have hinv_r1 : inv ([Y] ++ wpow [X, Y] M) = wpow [y, x] M ++ [y] := by
    have hi : inv [X, Y] = [y, x] := rfl
    simp [hi]
  have hp3_2 : ([Y] ++ wpow [X, Y] (M + 1)) ++ (wpow [y, x] M ++ [y]) ≈ᶠ [Y, X] := by
    have hc : wpow [X, Y] M ++ wpow [y, x] M ≈ᶠ [] := by
      have : inv [X, Y] = [y, x] := rfl
      rw [← this, ← inv_wpow]; exact feq_inv_right _
    calc ([Y] ++ wpow [X, Y] (M + 1)) ++ (wpow [y, x] M ++ [y])
      _ = [Y, X, Y] ++ (wpow [X, Y] M ++ wpow [y, x] M) ++ [y] := by simp [wpow]
      _ ≈ᶠ [Y, X, Y] ++ [] ++ [y] := feq_app_right [y] (feq_app_left [Y, X, Y] hc)
      _ = [Y, X] ++ [Y, y] ++ [] := by simp
      _ ≈ᶠ [Y, X] ++ [] := feq_cancel_mid_bar [Y, X] [] y
      _ = [Y, X] := by simp
  have hp3_fin : [X, Y] ++ inv [Y] ≈ᶠ [X] := by
    calc [X, Y] ++ inv [Y]
      _ = [X] ++ [Y, y] ++ [] := rfl
      _ ≈ᶠ [X] ++ [] := feq_cancel_mid_bar [X] [] y
      _ = [X] := by simp
  calc MS (m + 1) [X, y, x, y, x, Y]
    _ ∼ ([X, y, x, y, x, Y], r0 (m + 1)) := ACReach.swap _ _
    _ ∼ (inv [X, y, x, y, x, Y], r0 (m + 1)) := ACReach.invL _ _
    _ = (rel11, r0 (m + 1)) := by rw [hinv_init]
    _ ∼ (rel11, r0 (m + 1) ++ rel11) := ac_mulRR _ _
    _ ∼ (rel11, [X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ pow X 1 ++ [Y, X, Y, x]) := ac_feqR _ hm0
    _ ∼ (rel11, [X] ++ pow y 1 ++ [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y, x]) := hloop1
    _ = (rel11, ([X] ++ pow y 1 ++ [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y]) ++ [x]) := by
      simp [List.append_assoc]
    _ ∼ (rel11, [x] ++ ([X] ++ pow y 1 ++ [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y])) := ac_rotR _ _ _
    _ ∼ (rel11, [y] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y])) := ac_feqR _ hfin1_a
    _ ∼ (rel11, ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X, Y]) ++ [y]) := ac_rotR _ _ _
    _ ∼ (rel11, [x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X]) := ac_feqR _ hfin1_b
    _ ∼ (rel11, [X] ++ ([x] ++ pow Y (m + 1) ++ pow X (m + 1) ++ [Y, X]) ++ inv [X]) := ac_conjR_word [X] _ _
    _ ∼ (rel11, (pow Y (m + 1) ++ pow X (m + 1)) ++ [Y]) := ac_feqR _ hfin1_c
    _ ∼ (rel11, [Y] ++ (pow Y (m + 1) ++ pow X (m + 1))) := ac_rotR _ _ _
    _ = ([y, X, Y, X, Y] ++ [x], pow Y (m + 2) ++ wpow [X, Y] 0 ++ pow X (m + 1)) := by
      simp [rel11, pow, wpow]
    _ ∼ ([x] ++ [y, X, Y, X, Y], pow Y (m + 2) ++ wpow [X, Y] 0 ++ pow X (m + 1)) := ac_rotL _ _ _
    _ = (rel11b, pow Y (m + 2) ++ wpow [X, Y] 0 ++ pow X (m + 1)) := rfl
    _ ∼ (rel11b, [Y] ++ wpow [X, Y] M) := hphase2
    _ = ([x, y] ++ [X, Y, X, Y], [Y] ++ wpow [X, Y] M) := rfl
    _ ∼ ([X, Y, X, Y] ++ [x, y], [Y] ++ wpow [X, Y] M) := ac_rotL _ _ _
    _ = ([X, Y, X, Y, x, y], [Y] ++ wpow [X, Y] M) := rfl
    _ ∼ ([X, Y, X, Y, x, y] ++ ([Y] ++ wpow [X, Y] M), [Y] ++ wpow [X, Y] M) := ACReach.mulRL _ _
    _ ∼ ([X, Y, X, Y] ++ ([Y] ++ wpow [X, Y] (M - 1)), [Y] ++ wpow [X, Y] M) := ac_feqL hp3_1 _
    _ ∼ (([Y] ++ wpow [X, Y] (M - 1)) ++ [X, Y, X, Y], [Y] ++ wpow [X, Y] M) := ac_rotL _ _ _
    _ = ([Y] ++ wpow [X, Y] (M + 1), [Y] ++ wpow [X, Y] M) := by rw [hp3_rot]
    _ ∼ (([Y] ++ wpow [X, Y] (M + 1)) ++ inv ([Y] ++ wpow [X, Y] M), [Y] ++ wpow [X, Y] M) := ac_mulRL_inv _ _
    _ = (([Y] ++ wpow [X, Y] (M + 1)) ++ (wpow [y, x] M ++ [y]), [Y] ++ wpow [X, Y] M) := by rw [hinv_r1]
    _ ∼ ([Y, X], [Y] ++ wpow [X, Y] M) := ac_feqL hp3_2 _
    _ = ([Y] ++ [X], [Y] ++ wpow [X, Y] M) := rfl
    _ ∼ ([X] ++ [Y], [Y] ++ wpow [X, Y] M) := ac_rotL _ _ _
    _ = ([X, Y], [Y] ++ wpow [X, Y] M) := rfl
    _ ∼ ([X, Y], [Y]) := strip_wpow_R [X, Y] M [Y]
    _ ∼ ([X, Y] ++ inv [Y], [Y]) := ac_mulRL_inv _ _
    _ ∼ ([X], [Y]) := ac_feqL hp3_fin _
    _ ∼ (inv [X], [Y]) := ACReach.invL [X] [Y]
    _ ∼ ([x], inv [Y]) := ac_invR [x] [Y]
    _ = ([x], [y]) := rfl

/-- **Table 1 Family 11B (ALL n ≥ 1 — Exact σ-Dual of 11A):** -/
theorem family_11B_triv (n : Nat) (hn : n ≥ 1) : MS n [X, Y, x, Y, x, y] ∼ ([x], [y]) :=
  sigma_triv n [X, y, x, y, x, Y] (family_11A_triv n hn)

-- ============================================================================
-- TABLE 1 FAMILY 15A & 15B (ALL n >= 2 — 3-Mult + Hidden BS(1,2) on a = x y):
--   15A: MS(n, X Y^2 X y x Y)  ~_AC  < x, y >
--   15B: MS(n, X y^2 X Y x y)  ~_AC  < x, y >
-- ============================================================================
theorem f15A_phase1 (m : Nat) :
    MS (m + 2) [X, Y, Y, X, y, x, Y] ∼ ([X, Y, x, y, x, y], r0 (m + 2)) := by
  let r0a := [Y, X] ++ pow y (m + 2) ++ [x] ++ pow Y (m + 2)
  have hr0_to_r0a : r0 (m + 2) = ([X] ++ pow y (m + 2) ++ [x] ++ pow Y (m + 2)) ++ [Y] := by
    rw [r0, pow_succ_right Y (m + 2)]; simp [List.append_assoc]
  have hinv_r0a : inv r0a = pow y (m + 2) ++ [X] ++ pow Y (m + 2) ++ [x, y] := by
    simp [r0a, inv_append, List.append_assoc]
  have hm1 : [Y, X, y, x, Y, X, Y] ++ (pow y (m + 2) ++ [X] ++ pow Y (m + 2) ++ [x, y]) ≈ᶠ
      ([Y, X, y, x, Y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) ++ [Y, x, y] := by
    calc [Y, X, y, x, Y, X, Y] ++ (pow y (m + 2) ++ [X] ++ pow Y (m + 2) ++ [x, y])
      _ = [Y, X, y, x, Y, X] ++ [Y, y] ++ (pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [Y, x, y]) := by
        rw [pow_succ_right Y (m + 1)]; simp [pow, List.append_assoc]
      _ ≈ᶠ [Y, X, y, x, Y, X] ++ (pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [Y, x, y]) := feq_cancel_mid_bar _ _ y
      _ = ([Y, X, y, x, Y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) ++ [Y, x, y] := by simp [List.append_assoc]
  have hm1_rot : [Y, x, y] ++ ([Y, X, y, x, Y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) ≈ᶠ
      [x, Y] ++ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) := by
    have hpre : [Y, x, y, Y, X, y, x, Y, X] ≈ᶠ [x, Y, X] := by
      calc [Y, x, y, Y, X, y, x, Y, X]
        _ = [Y, x] ++ [y, Y] ++ [X, y, x, Y, X] := rfl
        _ ≈ᶠ [Y, x] ++ [X, y, x, Y, X] := feq_cancel_mid [Y, x] _ y
        _ = [Y] ++ [x, X] ++ [y, x, Y, X] := rfl
        _ ≈ᶠ [Y] ++ [y, x, Y, X] := feq_cancel_mid [Y] _ x
        _ = [] ++ [Y, y] ++ [x, Y, X] := rfl
        _ ≈ᶠ [] ++ [x, Y, X] := feq_cancel_mid_bar [] _ y
        _ = [x, Y, X] := rfl
    calc [Y, x, y] ++ ([Y, X, y, x, Y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1))
      _ = [Y, x, y, Y, X, y, x, Y, X] ++ (pow y (m + 1) ++ [X] ++ pow Y (m + 1)) := by simp [List.append_assoc]
      _ ≈ᶠ [x, Y, X] ++ (pow y (m + 1) ++ [X] ++ pow Y (m + 1)) := feq_app_right _ hpre
      _ = [x, Y] ++ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) := by simp [List.append_assoc]
  have hinv_r0 : inv (r0 (m + 2)) = pow y (m + 3) ++ [X] ++ pow Y (m + 2) ++ [x] := by
    simp [r0, inv_append, List.append_assoc]
  have hm2 : ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x, Y]) ++ (pow y (m + 3) ++ [X] ++ pow Y (m + 2) ++ [x]) ≈ᶠ
      ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) ++ (pow Y (m + 1) ++ [x]) := by
    calc ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x, Y]) ++ (pow y (m + 3) ++ [X] ++ pow Y (m + 2) ++ [x])
      _ = ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x]) ++ [Y, y] ++
          (pow y (m + 2) ++ [X, Y] ++ pow Y (m + 1) ++ [x]) := by simp [pow, List.append_assoc]
      _ ≈ᶠ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x]) ++
          (pow y (m + 2) ++ [X, Y] ++ pow Y (m + 1) ++ [x]) := feq_cancel_mid_bar _ _ y
      _ = ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) ++ (pow Y (m + 1) ++ [x]) := by
        simp [List.append_assoc]
  have hm2_rot : (pow Y (m + 1) ++ [x]) ++ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) ≈ᶠ
      [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y] := by
    calc (pow Y (m + 1) ++ [x]) ++ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y])
      _ = pow Y (m + 1) ++ [x, X] ++ (pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) := by
        simp [List.append_assoc]
      _ ≈ᶠ pow Y (m + 1) ++ (pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) :=
        feq_cancel_mid _ _ x
      _ = (pow Y (m + 1) ++ pow y (m + 1)) ++ ([X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [] ++ ([X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) :=
        feq_app_right _ (feq_pow_cancel_eq Y (m + 1))
      _ = [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y] := rfl
  have hm2_inv : inv ([X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) =
      [y, x, Y] ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x]) := by
    have hpy : pow Y (m + 2) = [Y] ++ pow Y (m + 1) := rfl
    simp only [inv_append, inv_pow, inv_cons, inv_nil, bar_x, bar_X, bar_y, bar_Y, List.nil_append, List.append_assoc, hpy]
    rfl
  let r0b := pow Y (m + 1) ++ [X] ++ pow y (m + 2) ++ [x, Y, Y]
  have hr0_to_r0b : r0 (m + 2) = ([X] ++ pow y (m + 2) ++ [x, Y, Y]) ++ pow Y (m + 1) := by
    have hp : pow Y (m + 3) = [Y, Y] ++ pow Y (m + 1) := by simp [pow]
    simp [r0, hp, List.append_assoc]
  have hinv_r0b : inv r0b = [y, y, X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 1) := by
    simp [r0b, inv_append, List.append_assoc]
  have hm3 : (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, Y]) ++ ([y, y, X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 1)) ≈ᶠ
      (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y]) ++ (pow Y (m + 1) ++ [x] ++ pow y (m + 1)) := by
    calc (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, Y]) ++ ([y, y, X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 1))
      _ = (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x]) ++ [Y, y] ++
          ([y, X, Y] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 1)) := by simp [pow, List.append_assoc]
      _ ≈ᶠ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x]) ++
          ([y, X, Y] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 1)) := feq_cancel_mid_bar _ _ y
      _ = (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y]) ++ (pow Y (m + 1) ++ [x] ++ pow y (m + 1)) := by
        simp [List.append_assoc]
  have hm3_rot : (pow Y (m + 1) ++ [x] ++ pow y (m + 1)) ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y]) ≈ᶠ
      [x, y, x, y] ++ [X, Y] := by
    calc (pow Y (m + 1) ++ [x] ++ pow y (m + 1)) ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y])
      _ = (pow Y (m + 1) ++ [x]) ++ (pow y (m + 1) ++ pow Y (m + 1)) ++ ([X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y]) := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 1) ++ [x]) ++ [] ++ ([X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y]) :=
        feq_app_right _ (feq_app_left _ (feq_pow_cancel_eq y (m + 1)))
      _ = pow Y (m + 1) ++ [x, X] ++ (pow y (m + 1) ++ [x, y, x, y, X, Y]) := by simp [List.append_assoc]
      _ ≈ᶠ pow Y (m + 1) ++ (pow y (m + 1) ++ [x, y, x, y, X, Y]) := feq_cancel_mid _ _ x
      _ = (pow Y (m + 1) ++ pow y (m + 1)) ++ [x, y, x, y, X, Y] := by simp [List.append_assoc]
      _ ≈ᶠ [] ++ [x, y, x, y, X, Y] := feq_app_right _ (feq_pow_cancel_eq Y (m + 1))
      _ = [x, y, x, y] ++ [X, Y] := rfl
  calc MS (m + 2) [X, Y, Y, X, y, x, Y]
    _ ∼ ([X, Y, Y, X, y, x, Y], r0 (m + 2)) := ACReach.swap _ _
    _ = ([X, Y] ++ [Y, X, y, x, Y], ([X] ++ pow y (m + 2) ++ [x] ++ pow Y (m + 2)) ++ [Y]) := by rw [hr0_to_r0a]; rfl
    _ ∼ ([Y, X, y, x, Y] ++ [X, Y], ([X] ++ pow y (m + 2) ++ [x] ++ pow Y (m + 2)) ++ [Y]) := ac_rotL _ _ _
    _ ∼ ([Y, X, y, x, Y, X, Y], [Y] ++ ([X] ++ pow y (m + 2) ++ [x] ++ pow Y (m + 2))) := ac_rotR _ _ _
    _ = ([Y, X, y, x, Y, X, Y], r0a) := by simp [r0a, List.append_assoc]
    _ ∼ ([Y, X, y, x, Y, X, Y] ++ inv r0a, r0a) := ac_mulRL_inv _ _
    _ = ([Y, X, y, x, Y, X, Y] ++ (pow y (m + 2) ++ [X] ++ pow Y (m + 2) ++ [x, y]), r0a) := by rw [hinv_r0a]
    _ ∼ (([Y, X, y, x, Y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) ++ [Y, x, y], r0a) := ac_feqL hm1 _
    _ ∼ ([Y, x, y] ++ ([Y, X, y, x, Y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)), r0a) := ac_rotL _ _ _
    _ ∼ ([x, Y] ++ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)), r0a) := ac_feqL hm1_rot _
    _ ∼ (([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) ++ [x, Y], r0a) := ac_rotL _ _ _
    _ = ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x, Y], [Y] ++ ([X] ++ pow y (m + 2) ++ [x] ++ pow Y (m + 2))) := by
      simp [r0a, List.append_assoc]
    _ ∼ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x, Y], ([X] ++ pow y (m + 2) ++ [x] ++ pow Y (m + 2)) ++ [Y]) :=
      ac_rotR _ _ _
    _ = ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x, Y], r0 (m + 2)) := by rw [← hr0_to_r0a]
    _ ∼ (([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x, Y]) ++ inv (r0 (m + 2)), r0 (m + 2)) := ac_mulRL_inv _ _
    _ = (([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x, Y]) ++ (pow y (m + 3) ++ [X] ++ pow Y (m + 2) ++ [x]), r0 (m + 2)) := by
      rw [hinv_r0]
    _ ∼ (([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]) ++ (pow Y (m + 1) ++ [x]), r0 (m + 2)) :=
      ac_feqL hm2 _
    _ ∼ ((pow Y (m + 1) ++ [x]) ++ ([X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]), r0 (m + 2)) :=
      ac_rotL _ _ _
    _ ∼ ([X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y], r0 (m + 2)) := ac_feqL hm2_rot _
    _ ∼ (inv ([X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 2) ++ [X, Y]), r0 (m + 2)) := ACReach.invL _ _
    _ = ([y, x, Y] ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x]), r0 (m + 2)) := by rw [hm2_inv]
    _ ∼ ((pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x]) ++ [y, x, Y], r0 (m + 2)) := ac_rotL _ _ _
    _ = (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, Y], ([X] ++ pow y (m + 2) ++ [x, Y, Y]) ++ pow Y (m + 1)) := by
      rw [hr0_to_r0b]; simp [List.append_assoc]
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, Y], pow Y (m + 1) ++ ([X] ++ pow y (m + 2) ++ [x, Y, Y])) :=
      ac_rotR _ _ _
    _ = (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, Y], r0b) := by simp [r0b, List.append_assoc]
    _ ∼ ((pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, Y]) ++ inv r0b, r0b) := ac_mulRL_inv _ _
    _ = ((pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, Y]) ++ ([y, y, X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 1)), r0b) := by
      rw [hinv_r0b]
    _ ∼ ((pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y]) ++ (pow Y (m + 1) ++ [x] ++ pow y (m + 1)), r0b) :=
      ac_feqL hm3 _
    _ ∼ ((pow Y (m + 1) ++ [x] ++ pow y (m + 1)) ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, y, x, y, X, Y]), r0b) :=
      ac_rotL _ _ _
    _ ∼ ([x, y, x, y] ++ [X, Y], r0b) := ac_feqL hm3_rot _
    _ ∼ ([X, Y] ++ [x, y, x, y], r0b) := ac_rotL _ _ _
    _ = ([X, Y, x, y, x, y], pow Y (m + 1) ++ ([X] ++ pow y (m + 2) ++ [x, Y, Y])) := by simp [r0b, List.append_assoc]
    _ ∼ ([X, Y, x, y, x, y], ([X] ++ pow y (m + 2) ++ [x, Y, Y]) ++ pow Y (m + 1)) := ac_rotR _ _ _
    _ = ([X, Y, x, y, x, y], r0 (m + 2)) := by rw [← hr0_to_r0b]

-- Family 15A Phase 2 inner doubling on rel15 = [X, Y, x, y, x, y]:
--   (rel15, wpow [x, y] d ++ pre ++ wpow [x, y] k ++ [y]) ~ (rel15, pre ++ wpow [x, y] (k + 2 * d) ++ [y])
theorem f15A_inner_dbl (pre : Word) : ∀ d k,
    ([X, Y, x, y, x, y], wpow [x, y] d ++ pre ++ wpow [x, y] k ++ [y]) ∼
    ([X, Y, x, y, x, y], pre ++ wpow [x, y] (k + 2 * d) ++ [y]) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    let rel := [X, Y, x, y, x, y]
    have hm : (([y] ++ wpow [x, y] d' ++ pre ++ wpow [x, y] k ++ [y]) ++ [x]) ++ rel ≈ᶠ
        [y] ++ (wpow [x, y] d' ++ pre ++ wpow [x, y] (k + 2)) := by
      have hc : [y, x] ++ [X, Y] ≈ᶠ [] := feq_inv_right [y, x]
      have hkp : wpow [x, y] k ++ [x, y, x, y] = wpow [x, y] (k + 2) := by
        rw [wpow_succ_right [x, y] (k + 1), wpow_succ_right [x, y] k]; simp [List.append_assoc]
      calc (([y] ++ wpow [x, y] d' ++ pre ++ wpow [x, y] k ++ [y]) ++ [x]) ++ rel
        _ = ([y] ++ wpow [x, y] d' ++ pre ++ wpow [x, y] k) ++ ([y, x] ++ [X, Y]) ++ [x, y, x, y] := by
          simp [rel, List.append_assoc]
        _ ≈ᶠ ([y] ++ wpow [x, y] d' ++ pre ++ wpow [x, y] k) ++ [] ++ [x, y, x, y] := feq_app_right _ (feq_app_left _ hc)
        _ = [y] ++ (wpow [x, y] d' ++ pre ++ (wpow [x, y] k ++ [x, y, x, y])) := by simp [List.append_assoc]
        _ = [y] ++ (wpow [x, y] d' ++ pre ++ wpow [x, y] (k + 2)) := by rw [hkp]
    have hstep : (rel, wpow [x, y] (d' + 1) ++ pre ++ wpow [x, y] k ++ [y]) ∼
        (rel, wpow [x, y] d' ++ pre ++ wpow [x, y] (k + 2) ++ [y]) := by
      calc (rel, wpow [x, y] (d' + 1) ++ pre ++ wpow [x, y] k ++ [y])
        _ = (rel, [x] ++ ([y] ++ wpow [x, y] d' ++ pre ++ wpow [x, y] k ++ [y])) := by simp [wpow, List.append_assoc]
        _ ∼ (rel, ([y] ++ wpow [x, y] d' ++ pre ++ wpow [x, y] k ++ [y]) ++ [x]) := ac_rotR _ _ _
        _ ∼ (rel, (([y] ++ wpow [x, y] d' ++ pre ++ wpow [x, y] k ++ [y]) ++ [x]) ++ rel) := ac_mulRR _ _
        _ ∼ (rel, [y] ++ (wpow [x, y] d' ++ pre ++ wpow [x, y] (k + 2))) := ac_feqR _ hm
        _ ∼ (rel, (wpow [x, y] d' ++ pre ++ wpow [x, y] (k + 2)) ++ [y]) := ac_rotR _ _ _
        _ = (rel, wpow [x, y] d' ++ pre ++ wpow [x, y] (k + 2) ++ [y]) := by simp [List.append_assoc]
    have hrest := ih (k + 2)
    have ha : k + 2 + 2 * d' = k + 2 * (d' + 1) := by omega
    rw [ha] at hrest
    exact ACReach.trans hstep hrest

theorem f15A_phase2_passes : ∀ d p,
    ([X, Y, x, y, x, y], pow Y (d + 2) ++ [X] ++ pow y d ++ wpow [x, y] p) ∼
    ([X, Y, x, y, x, y], pow Y 2 ++ [X] ++ wpow [x, y] (p * 2 ^ d)) := by
  intro d
  induction d with
  | zero => intro p; simp [pow]; exact ACReach.refl _
  | succ d' ih =>
    intro p
    let rel := [X, Y, x, y, x, y]
    let pre := pow Y (d' + 3) ++ [X] ++ pow y d'
    have hinner := f15A_inner_dbl pre p 0
    simp only [Nat.zero_add, wpow_zero, List.append_nil] at hinner
    have hyY : [y] ++ (pre ++ wpow [x, y] (2 * p)) ≈ᶠ pow Y (d' + 2) ++ [X] ++ pow y d' ++ wpow [x, y] (2 * p) := by
      calc [y] ++ (pre ++ wpow [x, y] (2 * p))
        _ = [] ++ [y, Y] ++ (pow Y (d' + 2) ++ [X] ++ pow y d' ++ wpow [x, y] (2 * p)) := by
          simp [pre, pow, List.append_assoc]
        _ ≈ᶠ [] ++ (pow Y (d' + 2) ++ [X] ++ pow y d' ++ wpow [x, y] (2 * p)) := feq_cancel_mid [] _ y
        _ = pow Y (d' + 2) ++ [X] ++ pow y d' ++ wpow [x, y] (2 * p) := rfl
    have h1 : (rel, pow Y (d' + 3) ++ [X] ++ pow y (d' + 1) ++ wpow [x, y] p) ∼
        (rel, pow Y (d' + 2) ++ [X] ++ pow y d' ++ wpow [x, y] (2 * p)) := by
      calc (rel, pow Y (d' + 3) ++ [X] ++ pow y (d' + 1) ++ wpow [x, y] p)
        _ = (rel, (pre ++ [y]) ++ wpow [x, y] p) := by rw [pow_succ_right y d']; simp [pre, List.append_assoc]
        _ ∼ (rel, wpow [x, y] p ++ (pre ++ [y])) := ac_rotR _ _ _
        _ = (rel, wpow [x, y] p ++ pre ++ [y]) := by simp [List.append_assoc]
        _ ∼ (rel, (pre ++ wpow [x, y] (2 * p)) ++ [y]) := hinner
        _ ∼ (rel, [y] ++ (pre ++ wpow [x, y] (2 * p))) := ac_rotR _ _ _
        _ ∼ (rel, pow Y (d' + 2) ++ [X] ++ pow y d' ++ wpow [x, y] (2 * p)) := ac_feqR _ hyY
    have h2 := ih (2 * p)
    have hpow : 2 * p * 2 ^ d' = p * 2 ^ (d' + 1) := mul_two_pow_succ p d'
    rw [hpow] at h2
    exact ACReach.trans h1 h2

/-- **Table 1 Family 15A (ALL n ≥ 2 — 3-Mult + Hidden BS(1,2) Exponential Peak):**
    MS(n, X Y^2 X y x Y) ~ < x, y > -/
theorem family_15A_triv (n : Nat) (hn : n ≥ 2) : MS n [X, Y, Y, X, y, x, Y] ∼ ([x], [y]) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let rel15 := [X, Y, x, y, x, y]
  have hm0 : (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++ rel15 ≈ᶠ
      pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ wpow [x, y] 2 := by
    have hp : pow y (m + 2) = pow y (m + 1) ++ [y] := pow_succ_right y (m + 1)
    have hc : [y, x] ++ [X, Y] ≈ᶠ [] := feq_inv_right [y, x]
    calc (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++ rel15
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 1)) ++ ([y, x] ++ [X, Y]) ++ [x, y, x, y] := by
        rw [hp]; simp [rel15, List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 1)) ++ [] ++ [x, y, x, y] := feq_app_right _ (feq_app_left _ hc)
      _ = pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ wpow [x, y] 2 := by simp [wpow, List.append_assoc]
  have hpasses := f15A_phase2_passes (m + 1) 2
  let P := 2 * 2 ^ (m + 1)
  have hPge4 : P ≥ 4 := by
    have h2 : 2 ^ m ≥ 1 := Nat.one_le_two_pow
    change 2 * 2 ^ (m + 1) ≥ 4; rw [Nat.pow_succ]; omega
  let M := P - 2
  have hPeq : P = M + 2 := by omega
  have hred0 : pow Y 2 ++ [X] ++ wpow [x, y] P ≈ᶠ [Y] ++ wpow [x, y] (M + 1) := by
    calc pow Y 2 ++ [X] ++ wpow [x, y] P
      _ = [Y, Y] ++ [X, x] ++ ([y] ++ wpow [x, y] (M + 1)) := by rw [hPeq]; simp [pow, wpow]
      _ ≈ᶠ [Y, Y] ++ ([y] ++ wpow [x, y] (M + 1)) := feq_cancel_mid_bar [Y, Y] _ x
      _ = [Y] ++ [Y, y] ++ wpow [x, y] (M + 1) := by simp
      _ ≈ᶠ [Y] ++ wpow [x, y] (M + 1) := feq_cancel_mid_bar [Y] _ y
  have hinv_rel15 : inv rel15 = [Y, X, Y, X, y, x] := rfl
  have hp3_1 : [x, Y, X, Y, X, y] ++ ([Y] ++ wpow [x, y] (M + 1)) ≈ᶠ [x] ++ ([Y, X] ++ wpow [x, y] M) := by
    have hc : [X, Y, X, y] ++ [Y, x, y] ≈ᶠ [X] := by
      calc [X, Y, X, y] ++ [Y, x, y]
        _ = [X, Y, X] ++ [y, Y] ++ [x, y] := rfl
        _ ≈ᶠ [X, Y, X] ++ [x, y] := feq_cancel_mid [X, Y, X] _ y
        _ = [X, Y] ++ [X, x] ++ [y] := rfl
        _ ≈ᶠ [X, Y] ++ [y] := feq_cancel_mid_bar [X, Y] _ x
        _ = [X] ++ [Y, y] ++ [] := rfl
        _ ≈ᶠ [X] ++ [] := feq_cancel_mid_bar [X] [] y
        _ = [X] := by simp
    calc [x, Y, X, Y, X, y] ++ ([Y] ++ wpow [x, y] (M + 1))
      _ = [x, Y] ++ ([X, Y, X, y] ++ [Y, x, y]) ++ wpow [x, y] M := by simp [wpow]
      _ ≈ᶠ [x, Y] ++ [X] ++ wpow [x, y] M := feq_app_right _ (feq_app_left [x, Y] hc)
      _ = [x] ++ ([Y, X] ++ wpow [x, y] M) := by simp
  have hp3_r1rot : [y] ++ ([Y] ++ wpow [x, y] M ++ [x]) ≈ᶠ wpow [x, y] M ++ [x] := by
    calc [y] ++ ([Y] ++ wpow [x, y] M ++ [x])
      _ = [] ++ [y, Y] ++ (wpow [x, y] M ++ [x]) := by simp
      _ ≈ᶠ [] ++ (wpow [x, y] M ++ [x]) := feq_cancel_mid [] _ y
      _ = wpow [x, y] M ++ [x] := rfl
  have hinv_r0fin : inv ([Y, X] ++ wpow [x, y] M ++ [x]) = [X] ++ wpow [Y, X] M ++ [x, y] := by
    have hi : inv [x, y] = [Y, X] := rfl
    simp [inv_append, hi, List.append_assoc]
  have hp3_2 : (wpow [x, y] M ++ [x]) ++ ([X] ++ wpow [Y, X] M ++ [x, y]) ≈ᶠ [x, y] := by
    have hc : wpow [x, y] M ++ wpow [Y, X] M ≈ᶠ [] := by
      have hi : inv [x, y] = [Y, X] := rfl
      rw [← hi, ← inv_wpow]; exact feq_inv_right _
    calc (wpow [x, y] M ++ [x]) ++ ([X] ++ wpow [Y, X] M ++ [x, y])
      _ = wpow [x, y] M ++ [x, X] ++ (wpow [Y, X] M ++ [x, y]) := by simp [List.append_assoc]
      _ ≈ᶠ wpow [x, y] M ++ (wpow [Y, X] M ++ [x, y]) := feq_cancel_mid _ _ x
      _ = (wpow [x, y] M ++ wpow [Y, X] M) ++ [x, y] := by simp [List.append_assoc]
      _ ≈ᶠ [] ++ [x, y] := feq_app_right _ hc
      _ = [x, y] := rfl
  have hp3_3b : ([Y, X] ++ [x]) ≈ᶠ [Y] := by
    calc [Y, X] ++ [x]
      _ = [Y] ++ [X, x] ++ [] := rfl
      _ ≈ᶠ [Y] ++ [] := feq_cancel_mid_bar [Y] [] x
      _ = [Y] := by simp
  have hp3_4 : [x, y] ++ inv [y] ≈ᶠ [x] := by
    calc [x, y] ++ inv [y]
      _ = [x] ++ [y, Y] ++ [] := rfl
      _ ≈ᶠ [x] ++ [] := feq_cancel_mid [x] [] y
      _ = [x] := by simp
  have hstrip : ([x, y], ([x] ++ [Y, X]) ++ wpow [x, y] M) ∼ ([x, y], [x] ++ [Y, X]) :=
    strip_wpow_R [x, y] M ([x] ++ [Y, X])
  calc MS (m + 2) [X, Y, Y, X, y, x, Y]
    _ ∼ (rel15, r0 (m + 2)) := f15A_phase1 m
    _ = (rel15, ([X] ++ pow y (m + 2) ++ [x]) ++ pow Y (m + 3)) := by simp [r0, List.append_assoc]
    _ ∼ (rel15, pow Y (m + 3) ++ ([X] ++ pow y (m + 2) ++ [x])) := ac_rotR _ _ _
    _ = (rel15, pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) := by simp [List.append_assoc]
    _ ∼ (rel15, (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++ rel15) := ac_mulRR _ _
    _ ∼ (rel15, pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ wpow [x, y] 2) := ac_feqR _ hm0
    _ ∼ (rel15, pow Y 2 ++ [X] ++ wpow [x, y] P) := hpasses
    _ ∼ (rel15, [Y] ++ wpow [x, y] (M + 1)) := ac_feqR _ hred0
    _ ∼ (inv rel15, [Y] ++ wpow [x, y] (M + 1)) := ACReach.invL _ _
    _ = ([Y, X, Y, X, y] ++ [x], [Y] ++ wpow [x, y] (M + 1)) := by rw [hinv_rel15]; rfl
    _ ∼ ([x] ++ [Y, X, Y, X, y], [Y] ++ wpow [x, y] (M + 1)) := ac_rotL _ _ _
    _ = ([x, Y, X, Y, X, y], [Y] ++ wpow [x, y] (M + 1)) := rfl
    _ ∼ ([x, Y, X, Y, X, y] ++ ([Y] ++ wpow [x, y] (M + 1)), [Y] ++ wpow [x, y] (M + 1)) := ACReach.mulRL _ _
    _ ∼ ([x] ++ ([Y, X] ++ wpow [x, y] M), [Y] ++ wpow [x, y] (M + 1)) := ac_feqL hp3_1 _
    _ ∼ (([Y, X] ++ wpow [x, y] M) ++ [x], [Y] ++ wpow [x, y] (M + 1)) := ac_rotL _ _ _
    _ = ([Y, X] ++ wpow [x, y] M ++ [x], ([Y] ++ wpow [x, y] M ++ [x]) ++ [y]) := by
      rw [wpow_succ_right [x, y] M]; simp [List.append_assoc]
    _ ∼ ([Y, X] ++ wpow [x, y] M ++ [x], [y] ++ ([Y] ++ wpow [x, y] M ++ [x])) := ac_rotR _ _ _
    _ ∼ ([Y, X] ++ wpow [x, y] M ++ [x], wpow [x, y] M ++ [x]) := ac_feqR _ hp3_r1rot
    _ ∼ ([Y, X] ++ wpow [x, y] M ++ [x], (wpow [x, y] M ++ [x]) ++ inv ([Y, X] ++ wpow [x, y] M ++ [x])) :=
      ac_mulRR_inv _ _
    _ = ([Y, X] ++ wpow [x, y] M ++ [x], (wpow [x, y] M ++ [x]) ++ ([X] ++ wpow [Y, X] M ++ [x, y])) := by
      rw [hinv_r0fin]
    _ ∼ ([Y, X] ++ wpow [x, y] M ++ [x], [x, y]) := ac_feqR _ hp3_2
    _ ∼ ([x, y], [Y, X] ++ wpow [x, y] M ++ [x]) := ACReach.swap _ _
    _ = ([x, y], ([Y, X] ++ wpow [x, y] M) ++ [x]) := rfl
    _ ∼ ([x, y], [x] ++ ([Y, X] ++ wpow [x, y] M)) := ac_rotR _ _ _
    _ = ([x, y], ([x] ++ [Y, X]) ++ wpow [x, y] M) := by simp
    _ ∼ ([x, y], [x] ++ [Y, X]) := hstrip
    _ ∼ ([x, y], [Y, X] ++ [x]) := ac_rotR _ _ _
    _ ∼ ([x, y], [Y]) := ac_feqR _ hp3_3b
    _ ∼ ([x, y], inv [Y]) := ac_invR _ _
    _ = ([x, y], [y]) := rfl
    _ ∼ ([x, y] ++ inv [y], [y]) := ac_mulRL_inv _ _
    _ ∼ ([x], [y]) := ac_feqL hp3_4 _

/-- **Table 1 Family 15B (ALL n ≥ 2 — Exact σ-Dual of 15A):** -/
theorem family_15B_triv (n : Nat) (hn : n ≥ 2) : MS n [X, y, y, X, Y, x, y] ∼ ([x], [y]) :=
  sigma_triv n [X, Y, Y, X, y, x, Y] (family_15A_triv n hn)

#print axioms family_11A_triv
#print axioms family_11B_triv
#print axioms family_15A_triv
#print axioms family_15B_triv

end Conjecture52Complete
