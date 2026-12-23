/-
  Conjecture4_3_AllN.lean — Pure-Kernel Lean 4.37.1 All-n Machine Proofs of
  Conjecture 4.3 ((a), (c), (d), (f)) + Families 5, 8A/8B, 9A/9B, 13A/13B
  of softspace-ipr-math/PAPER.md!

  Proved for ALL n : Nat (replacing finite n <= 40 bounds with universal theorems):
    1. family_5_ak_garside_all_n:  AK(n) ~ <xyxYXY, y^n X^{n+1}>            (all n : Nat)
    2. conjecture_4_3_d:           MS(n, X Y x^2 Y) ~ AK(n)                 (all n >= 1)
    3. conjecture_4_3_c:           MS(n, X y x^2 y) ~ AK(n)^sigma           (all n >= 1)
    4. family_8A_all_n:            MS(n, X y x y X y) ~ AK(n)               (all n >= 1)
    5. family_8B_all_n:            MS(n, X Y x Y X Y) ~ AK(n)^sigma         (all n >= 1)
    6. family_9A_all_n:            MS(n, X y x y x y) ~ AK(n)^sigma         (all n >= 2)
    7. family_9B_all_n:            MS(n, X Y x Y x Y) ~ AK(n)               (all n >= 2)
    8. family_13A_all_n:           MS(n, X Y^2 X y x y) ~ AK(n)             (all n >= 2)
    9. family_13B_all_n:           MS(n, X y^2 X Y x Y) ~ AK(n)^sigma       (all n >= 2)
   10. conjecture_4_3_f:           P_6(n) ~ <Y X^n y x^{n+1}, (YX)^3(yx)^2> (all n >= 2)
   11. conjecture_4_3_a:           P_1'(n) ~ P_6(n)                         (all n >= 2)

  Requirements verified:
    - Zero Mathlib dependency (Init only)
    - Zero `sorry` / `sorryAx`, zero `native_decide`, zero custom axioms
    - Compiles cleanly under `lean -DwarningAsError=true`
-/
import Init

namespace Conjecture43AllN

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

-- Free group equivalence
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

theorem feq_cancel_left (l : Letter) : [bar l, l] ≈ᶠ [] := by
  have h := FEq.cancel (bar l); simpa using h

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

def freduceStep : List Letter → List Letter → List Letter
  | stk, [] => stk.reverse
  | [], c :: rest => freduceStep [c] rest
  | top :: stk, c :: rest =>
      if top = bar c then freduceStep stk rest
      else freduceStep (c :: top :: stk) rest

def freduce (w : Word) : Word := freduceStep [] w

private theorem feq_freduceStep (stk rest : Word) :
    stk.reverse ++ rest ≈ᶠ freduceStep stk rest := by
  induction rest generalizing stk with
  | nil => simp [freduceStep]; exact FEq.refl _
  | cons c rs ih =>
    cases stk with
    | nil =>
      simp only [freduceStep, List.reverse_nil, List.nil_append]
      simpa [List.reverse_cons] using ih [c]
    | cons top tl =>
      simp only [freduceStep]
      by_cases h : top = bar c
      · simp only [h, ↓reduceIte]
        calc (bar c :: tl).reverse ++ (c :: rs)
          _ = tl.reverse ++ ([bar c, c] ++ rs) := by simp [List.reverse_cons, List.append_assoc]
          _ ≈ᶠ tl.reverse ++ ([] ++ rs) := feq_app_left tl.reverse (feq_app_right rs (feq_cancel_left c))
          _ = tl.reverse ++ rs := by simp
          _ ≈ᶠ freduceStep tl rs := ih tl
      · simp only [h, ↓reduceIte]
        have h1 : (top :: tl).reverse ++ (c :: rs) = (c :: top :: tl).reverse ++ rs := by
          simp [List.reverse_cons, List.append_assoc]
        rw [h1]; exact ih (c :: top :: tl)

theorem feq_of_freduce (u v : Word) (h : freduce u = freduce v) : u ≈ᶠ v := by
  have hu : u ≈ᶠ freduce u := by simpa [freduce] using feq_freduceStep [] u
  have hv : v ≈ᶠ freduce v := by simpa [freduce] using feq_freduceStep [] v
  exact FEq.trans hu (h ▸ FEq.symm hv)

-- Rank-2 Andrews-Curtis equivalence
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

theorem ac_conjR_word (w a b : Word) : (a, b) ∼ (a, w ++ b ++ inv w) :=
  calc (a, b)
    _ ∼ (b, a) := ACReach.swap a b
    _ ∼ (w ++ b ++ inv w, a) := ac_conjL_word w b a
    _ ∼ (a, w ++ b ++ inv w) := ACReach.swap _ a

theorem ac_rotL (u v b : Word) : (u ++ v, b) ∼ (v ++ u, b) := by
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

-- Sigma automorphism (y <-> Y) preserves ACReach
def sigmaL : Letter → Letter | .x => .x | .X => .X | .y => .Y | .Y => .y
def sigmaW (w : Word) : Word := w.map sigmaL

@[simp] theorem sigmaL_x : sigmaL x = x := rfl
@[simp] theorem sigmaL_X : sigmaL X = X := rfl
@[simp] theorem sigmaL_y : sigmaL y = Y := rfl
@[simp] theorem sigmaL_Y : sigmaL Y = y := rfl
@[simp] theorem sigmaL_bar (l : Letter) : sigmaL (bar l) = bar (sigmaL l) := by cases l <;> rfl
@[simp] theorem sigmaW_nil : sigmaW [] = [] := rfl
@[simp] theorem sigmaW_cons (a : Letter) (t : Word) : sigmaW (a :: t) = sigmaL a :: sigmaW t := rfl
@[simp] theorem sigmaW_append (u v : Word) : sigmaW (u ++ v) = sigmaW u ++ sigmaW v := List.map_append
@[simp] theorem sigmaW_inv (w : Word) : sigmaW (inv w) = inv (sigmaW w) := by
  induction w with | nil => rfl | cons a t ih => simp [ih]
@[simp] theorem sigmaW_pow (l : Letter) (n : Nat) : sigmaW (pow l n) = pow (sigmaL l) n := by
  induction n with | zero => rfl | succ k ih => change sigmaL l :: sigmaW (pow l k) = sigmaL l :: pow (sigmaL l) k; rw [ih]

theorem sigmaW_feq {u v : Word} (h : u ≈ᶠ v) : sigmaW u ≈ᶠ sigmaW v := by
  induction h with
  | refl w => exact FEq.refl _
  | symm _ ih => exact FEq.symm ih
  | trans _ _ ih1 ih2 => exact FEq.trans ih1 ih2
  | app _ _ ih1 ih2 => simp only [sigmaW_append]; exact FEq.app ih1 ih2
  | cancel l =>
    have hc : sigmaW [l, bar l] = [sigmaL l, bar (sigmaL l)] := by simp [sigmaW]
    rw [hc]; exact FEq.cancel (sigmaL l)

theorem sigma_ac {p q : Pair} (h : p ∼ q) : (sigmaW p.1, sigmaW p.2) ∼ (sigmaW q.1, sigmaW q.2) := by
  induction h with
  | refl p => exact ACReach.refl _
  | symm _ ih => exact ACReach.symm ih
  | trans _ _ ih1 ih2 => exact ACReach.trans ih1 ih2
  | feq h1 h2 => exact ACReach.feq (sigmaW_feq h1) (sigmaW_feq h2)
  | swap a b => exact ACReach.swap (sigmaW a) (sigmaW b)
  | invL a b => simpa using ACReach.invL (sigmaW a) (sigmaW b)
  | conjL g a b =>
    have h1 : sigmaW ([g] ++ a ++ [bar g]) = [sigmaL g] ++ sigmaW a ++ [bar (sigmaL g)] := by simp [sigmaW]
    rw [h1]; exact ACReach.conjL (sigmaL g) (sigmaW a) (sigmaW b)
  | mulRL a b => simpa using ACReach.mulRL (sigmaW a) (sigmaW b)

-- Standard Presentations
def r0 (n : Nat) : Word := [X] ++ pow y n ++ [x] ++ pow Y (n + 1)
def MS (n : Nat) (r : Word) : Pair := (r0 n, r)
def AK (n : Nat) : Pair := ([x, y, x, Y, X, Y], pow x n ++ pow Y (n + 1))
def AKsig (n : Nat) : Pair := ([x, Y, x, y, X, y], pow x n ++ pow y (n + 1))
def P6 (n : Nat) : Pair := MS n [X, y, x, x, Y, X, X]
def P1prime (n : Nat) : Pair := (r0 2, [Y] ++ pow x n ++ [y] ++ pow X (n + 1))
def M1a (n : Nat) : Pair := (r0 n, [Y, X, Y, X, Y, X, y, x, y, x])
def M1c (n : Nat) : Pair := ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), [Y, X, Y, X, Y, X, y, x, y, x])

theorem ac_r0_to_sigma_r0 (n : Nat) (w : Word) : (r0 n, w) ∼ (sigmaW (r0 n), w) := by
  have hinv : inv (r0 n) = pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]) := by
    simp [r0, inv_append, List.append_assoc]
  have hsig : sigmaW (r0 n) = ([X] ++ pow Y n ++ [x]) ++ pow y (n + 1) := by
    simp [r0, List.append_assoc]
  calc (r0 n, w)
    _ ∼ (inv (r0 n), w) := ACReach.invL (r0 n) w
    _ = (pow y (n + 1) ++ ([X] ++ pow Y n ++ [x]), w) := by rw [hinv]
    _ ∼ (([X] ++ pow Y n ++ [x]) ++ pow y (n + 1), w) := ac_rotL _ _ w
    _ = (sigmaW (r0 n), w) := by rw [hsig]

theorem ac_sigma_ms_lift {n : Nat} {r : Word} {q : Pair}
    (h : MS n r ∼ q) : MS n (sigmaW r) ∼ (sigmaW q.1, sigmaW q.2) :=
  calc MS n (sigmaW r)
    _ ∼ (sigmaW (r0 n), sigmaW r) := ac_r0_to_sigma_r0 n (sigmaW r)
    _ ∼ (sigmaW q.1, sigmaW q.2) := sigma_ac h

theorem feq_pow_mid (u v : Word) (l : Letter) (n : Nat) :
    u ++ pow l n ++ pow (bar l) n ++ v ≈ᶠ u ++ v := by
  calc u ++ pow l n ++ pow (bar l) n ++ v
    _ = u ++ (pow l n ++ pow (bar l) n) ++ v := by simp [List.append_assoc]
    _ ≈ᶠ u ++ [] ++ v := feq_app_right v (feq_app_left u (feq_pow_cancel_eq l n))
    _ = u ++ v := by simp

theorem feq_const_mid (u v c1 c2 : Word) (h : freduce c1 = freduce c2) :
    u ++ c1 ++ v ≈ᶠ u ++ c2 ++ v :=
  feq_app_right v (feq_app_left u (feq_of_freduce c1 c2 h))

-- Helper: Family 2 bridge AK_BS(n) ~ AK(n) (used by Family 13A/B)
private theorem ak_bs_loop (n : Nat) : ∀ m k : Nat,
    ([X, Y, x, y, x, Y], [y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m ++ [x]) ∼
    ([X, Y, x, y, x, Y], [y] ++ pow x (k + m) ++ pow Y (n + 2) ++ [X, x]) := by
  intro m
  induction m with
  | zero => intro k; simp; exact ACReach.refl _
  | succ m' ih =>
    intro k
    have hstep :
        ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m' + 1) ++ [x]) ++ [X, Y, x, y, x, Y] ≈ᶠ
        ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m' ++ [x]) ++ [y, x, Y] := by
      rw [pow_succ_right y m']
      have hc := feq_const_mid ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m') []
        ([y, x, X, Y, x, y, x, Y]) ([x, y, x, Y]) (by decide)
      simpa [List.append_assoc] using hc
    have hrot :
        [y, x, Y] ++ ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m' ++ [x]) ≈ᶠ
        [y] ++ pow x (k + 1) ++ pow Y (n + 2) ++ [X] ++ pow y m' ++ [x] := by
      have hc := feq_const_mid [y, x] (pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m' ++ [x])
        [Y, y] [] (by decide)
      have hp : pow x (k + 1) = [x] ++ pow x k := rfl
      rw [hp]
      simpa [List.append_assoc] using hc
    calc ([X, Y, x, y, x, Y], [y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m' + 1) ++ [x])
      _ ∼ ([X, Y, x, y, x, Y], ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y (m' + 1) ++ [x]) ++ [X, Y, x, y, x, Y]) :=
          ac_mulRR _ _
      _ ∼ ([X, Y, x, y, x, Y], ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m' ++ [x]) ++ [y, x, Y]) :=
          ac_feqR _ hstep
      _ ∼ ([X, Y, x, y, x, Y], [y, x, Y] ++ ([y] ++ pow x k ++ pow Y (n + 2) ++ [X] ++ pow y m' ++ [x])) :=
          ac_rotR _ _ _
      _ ∼ ([X, Y, x, y, x, Y], [y] ++ pow x (k + 1) ++ pow Y (n + 2) ++ [X] ++ pow y m' ++ [x]) :=
          ac_feqR _ hrot
      _ ∼ ([X, Y, x, y, x, Y], [y] ++ pow x ((k + 1) + m') ++ pow Y (n + 2) ++ [X, x]) := ih (k + 1)
      _ = ([X, Y, x, y, x, Y], [y] ++ pow x (k + (m' + 1)) ++ pow Y (n + 2) ++ [X, x]) := by
          have hk : (k + 1) + m' = k + (m' + 1) := by omega
          rw [hk]

theorem ak_bs_to_ak_all_n (n : Nat) : ([x, y, x, Y, X, Y], r0 n) ∼ AK n := by
  have hr0 : r0 n = ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1) := by simp [r0, List.append_assoc]
  have hstart : [y] ++ pow x 0 ++ pow Y (n + 2) ++ [X] ++ pow y n ++ [x] ≈ᶠ
      pow Y (n + 1) ++ ([X] ++ pow y n ++ [x]) := by
    have hpow : pow Y (n + 2) = [Y] ++ pow Y (n + 1) := rfl
    rw [hpow]
    have hc := feq_const_mid [] (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) [y, Y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hend1 : [y] ++ pow x n ++ pow Y (n + 2) ++ [X, x] ≈ᶠ [y] ++ (pow x n ++ pow Y (n + 2)) := by
    have hc := feq_const_mid ([y] ++ pow x n ++ pow Y (n + 2)) [] [X, x] [] (by decide)
    simpa [List.append_assoc] using hc
  have hend2 : (pow x n ++ pow Y (n + 2)) ++ [y] ≈ᶠ pow x n ++ pow Y (n + 1) := by
    rw [pow_succ_right Y (n + 1)]
    have hc := feq_const_mid (pow x n ++ pow Y (n + 1)) [] [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  calc ([x, y, x, Y, X, Y], r0 n)
    _ = ([x, y, x, Y] ++ [X, Y], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := by rw [hr0]; rfl
    _ ∼ ([X, Y, x, y, x, Y], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := ac_rotL [x, y, x, Y] [X, Y] _
    _ ∼ ([X, Y, x, y, x, Y], pow Y (n + 1) ++ ([X] ++ pow y n ++ [x])) := ac_rotR _ _ _
    _ ∼ ([X, Y, x, y, x, Y], [y] ++ pow x 0 ++ pow Y (n + 2) ++ [X] ++ pow y n ++ [x]) := ac_feqR _ (FEq.symm hstart)
    _ ∼ ([X, Y, x, y, x, Y], [y] ++ pow x (0 + n) ++ pow Y (n + 2) ++ [X, x]) := ak_bs_loop n n 0
    _ ∼ ([X, Y, x, y, x, Y], [y] ++ (pow x n ++ pow Y (n + 2))) := by simpa using ac_feqR _ hend1
    _ ∼ ([X, Y, x, y, x, Y], (pow x n ++ pow Y (n + 2)) ++ [y]) := ac_rotR _ [y] _
    _ ∼ ([X, Y, x, y, x, Y], pow x n ++ pow Y (n + 1)) := ac_feqR _ hend2
    _ = ([X, Y] ++ [x, y, x, Y], pow x n ++ pow Y (n + 1)) := rfl
    _ ∼ ([x, y, x, Y, X, Y], pow x n ++ pow Y (n + 1)) := ac_rotL [X, Y] [x, y, x, Y] _

-- ============================================================================
-- 1. Family 5: Garside Symmetry Bridge AK(n) ~ <xyxYXY, y^n X^{n+1}> (ALL n : Nat)
-- ============================================================================

private theorem fam5_loop1 (n : Nat) : ∀ m k : Nat,
    ([X, Y, x, y, x, Y], pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X m ++ [x, y, x]) ∼
    ([X, Y, x, y, x, Y], pow Y (k + m) ++ [X, Y, X] ++ pow y (n + 1) ++ [x, y, x]) := by
  intro m
  induction m with
  | zero => intro k; simp; exact ACReach.refl _
  | succ m' ih =>
    intro k
    have hstep :
        (pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X (m' + 1) ++ [x, y, x]) ++ [X, Y, x, y, x, Y] ≈ᶠ
        (pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X m' ++ [x, y, x]) ++ [Y] := by
      rw [pow_succ_right X m']
      have hc := feq_const_mid (pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X m') []
        [X, x, y, x, X, Y, x, y, x, Y] [x, y, x, Y] (by decide)
      simpa [List.append_assoc] using hc
    calc ([X, Y, x, y, x, Y], pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X (m' + 1) ++ [x, y, x])
      _ ∼ ([X, Y, x, y, x, Y], (pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X (m' + 1) ++ [x, y, x]) ++ [X, Y, x, y, x, Y]) :=
          ac_mulRR _ _
      _ ∼ ([X, Y, x, y, x, Y], (pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X m' ++ [x, y, x]) ++ [Y]) :=
          ac_feqR _ hstep
      _ ∼ ([X, Y, x, y, x, Y], [Y] ++ (pow Y k ++ [X, Y, X] ++ pow y (n + 1) ++ pow X m' ++ [x, y, x])) :=
          ac_rotR _ _ _
      _ = ([X, Y, x, y, x, Y], pow Y (k + 1) ++ [X, Y, X] ++ pow y (n + 1) ++ pow X m' ++ [x, y, x]) := by
          simp [pow, List.append_assoc]
      _ ∼ ([X, Y, x, y, x, Y], pow Y ((k + 1) + m') ++ [X, Y, X] ++ pow y (n + 1) ++ [x, y, x]) := ih (k + 1)
      _ = ([X, Y, x, y, x, Y], pow Y (k + (m' + 1)) ++ [X, Y, X] ++ pow y (n + 1) ++ [x, y, x]) := by
          have hk : (k + 1) + m' = k + (m' + 1) := by omega
          rw [hk]

private theorem fam5_loop2 (n : Nat) : ∀ m k : Nat,
    ([Y, X, Y, x, y, x], pow x k ++ pow Y n ++ [X, Y, X] ++ pow y m ++ [x, y, x]) ∼
    ([Y, X, Y, x, y, x], pow x (k + m) ++ pow Y n ++ [X, Y, X] ++ [x, y, x]) := by
  intro m
  induction m with
  | zero => intro k; simp; exact ACReach.refl _
  | succ m' ih =>
    intro k
    have hrot :
        (pow x k ++ pow Y n ++ [X, Y, X] ++ pow y (m' + 1) ++ [x, y, x]) =
        (pow x k ++ pow Y n ++ [X, Y, X] ++ pow y m' ++ [y, x, y]) ++ [x] := by
      rw [pow_succ_right]; simp [List.append_assoc]
    have hmul :
        ([x] ++ (pow x k ++ pow Y n ++ [X, Y, X] ++ pow y m' ++ [y, x, y])) ++ [Y, X, Y, x, y, x] ≈ᶠ
        pow x (k + 1) ++ pow Y n ++ [X, Y, X] ++ pow y m' ++ [x, y, x] := by
      have hc := feq_const_mid ([x] ++ pow x k ++ pow Y n ++ [X, Y, X] ++ pow y m') []
        [y, x, y, Y, X, Y, x, y, x] [x, y, x] (by decide)
      have hp : pow x (k + 1) = [x] ++ pow x k := rfl
      rw [hp]
      simpa [List.append_assoc] using hc
    calc ([Y, X, Y, x, y, x], pow x k ++ pow Y n ++ [X, Y, X] ++ pow y (m' + 1) ++ [x, y, x])
      _ = ([Y, X, Y, x, y, x], (pow x k ++ pow Y n ++ [X, Y, X] ++ pow y m' ++ [y, x, y]) ++ [x]) := by rw [hrot]
      _ ∼ ([Y, X, Y, x, y, x], [x] ++ (pow x k ++ pow Y n ++ [X, Y, X] ++ pow y m' ++ [y, x, y])) := ac_rotR _ _ _
      _ ∼ ([Y, X, Y, x, y, x], ([x] ++ (pow x k ++ pow Y n ++ [X, Y, X] ++ pow y m' ++ [y, x, y])) ++ [Y, X, Y, x, y, x]) :=
          ac_mulRR _ _
      _ ∼ ([Y, X, Y, x, y, x], pow x (k + 1) ++ pow Y n ++ [X, Y, X] ++ pow y m' ++ [x, y, x]) := ac_feqR _ hmul
      _ ∼ ([Y, X, Y, x, y, x], pow x ((k + 1) + m') ++ pow Y n ++ [X, Y, X] ++ [x, y, x]) := ih (k + 1)
      _ = ([Y, X, Y, x, y, x], pow x (k + (m' + 1)) ++ pow Y n ++ [X, Y, X] ++ [x, y, x]) := by
          have hk : (k + 1) + m' = k + (m' + 1) := by omega
          rw [hk]

theorem family_5_ak_garside_all_n (n : Nat) :
    AK n ∼ ([x, y, x, Y, X, Y], pow y n ++ pow X (n + 1)) := by
  have hinv1 : inv (pow x n ++ pow Y (n + 1)) = pow y (n + 1) ++ pow X n := by simp [inv_append]
  have hconj_end : pow x (n + 1) ++ pow Y n ++ [X, Y, X] ++ [x, y, x] ≈ᶠ pow x (n + 1) ++ pow Y n := by
    have hc := feq_const_mid (pow x (n + 1) ++ pow Y n) [] [X, Y, X, x, y, x] [] (by decide)
    simpa [List.append_assoc] using hc
  have hinv2 : inv (pow x (n + 1) ++ pow Y n) = pow y n ++ pow X (n + 1) := by simp [inv_append]
  calc AK n
    _ = ([x, y, x, Y] ++ [X, Y], pow x n ++ pow Y (n + 1)) := rfl
    _ ∼ ([X, Y, x, y, x, Y], pow x n ++ pow Y (n + 1)) := ac_rotL [x, y, x, Y] [X, Y] _
    _ ∼ ([X, Y, x, y, x, Y], inv (pow x n ++ pow Y (n + 1))) := ac_invR _ _
    _ = ([X, Y, x, y, x, Y], pow y (n + 1) ++ pow X n) := by rw [hinv1]
    _ ∼ ([X, Y, x, y, x, Y], [X, Y, X] ++ (pow y (n + 1) ++ pow X n) ++ inv [X, Y, X]) :=
        ac_conjR_word [X, Y, X] _ _
    _ = ([X, Y, x, y, x, Y], pow Y 0 ++ [X, Y, X] ++ pow y (n + 1) ++ pow X n ++ [x, y, x]) := by
        simp [inv, bar, List.append_assoc]
    _ ∼ ([X, Y, x, y, x, Y], pow Y (0 + n) ++ [X, Y, X] ++ pow y (n + 1) ++ [x, y, x]) :=
        fam5_loop1 n n 0
    _ = ([X, Y, x, y, x] ++ [Y], pow x 0 ++ pow Y n ++ [X, Y, X] ++ pow y (n + 1) ++ [x, y, x]) := by
        simp [List.append_assoc]
    _ ∼ ([Y, X, Y, x, y, x], pow x 0 ++ pow Y n ++ [X, Y, X] ++ pow y (n + 1) ++ [x, y, x]) :=
        ac_rotL [X, Y, x, y, x] [Y] _
    _ ∼ ([Y, X, Y, x, y, x], pow x (0 + (n + 1)) ++ pow Y n ++ [X, Y, X] ++ [x, y, x]) :=
        fam5_loop2 n (n + 1) 0
    _ ∼ ([Y, X, Y, x, y, x], pow x (n + 1) ++ pow Y n) := by simpa using ac_feqR _ hconj_end
    _ ∼ ([Y, X, Y, x, y, x], inv (pow x (n + 1) ++ pow Y n)) := ac_invR _ _
    _ = ([Y, X, Y] ++ [x, y, x], pow y n ++ pow X (n + 1)) := by rw [hinv2]; rfl
    _ ∼ ([x, y, x, Y, X, Y], pow y n ++ pow X (n + 1)) := ac_rotL [Y, X, Y] [x, y, x] _

-- ============================================================================
-- 2. Conjecture 4.3 (d) & (c): MS(n, X Y x^2 Y) ~ AK(n) & Dual (ALL n >= 1)
-- ============================================================================

private theorem conj43d_loop (N : Nat) : ∀ m k : Nat,
    ([x, y, x, Y, X, Y], pow x k ++ pow Y N ++ [x, Y, X] ++ pow y m ++ [x, y]) ∼
    ([x, y, x, Y, X, Y], pow x (k + m) ++ pow Y N ++ [x, Y, X, x, y]) := by
  intro m
  induction m with
  | zero => intro k; simp [List.append_assoc]; exact ACReach.refl _
  | succ m' ih =>
    intro k
    have hmul :
        ([x, y, x] ++ (pow x k ++ pow Y N ++ [x, Y, X] ++ pow y (m' + 1) ++ [x, y]) ++ inv [x, y, x]) ++ [x, y, x, Y, X, Y] ≈ᶠ
        [x, y] ++ (pow x (k + 1) ++ pow Y N ++ [x, Y, X] ++ pow y m') := by
      rw [pow_succ_right]
      have hc := feq_const_mid ([x, y, x] ++ pow x k ++ pow Y N ++ [x, Y, X] ++ pow y m') []
        [y, x, y, X, Y, X, x, y, x, Y, X, Y] [] (by decide)
      have hp : pow x (k + 1) = [x] ++ pow x k := rfl
      rw [hp]
      simpa [inv, bar, List.append_assoc] using hc
    calc ([x, y, x, Y, X, Y], pow x k ++ pow Y N ++ [x, Y, X] ++ pow y (m' + 1) ++ [x, y])
      _ ∼ ([x, y, x, Y, X, Y], [x, y, x] ++ (pow x k ++ pow Y N ++ [x, Y, X] ++ pow y (m' + 1) ++ [x, y]) ++ inv [x, y, x]) :=
          ac_conjR_word [x, y, x] _ _
      _ ∼ ([x, y, x, Y, X, Y], ([x, y, x] ++ (pow x k ++ pow Y N ++ [x, Y, X] ++ pow y (m' + 1) ++ [x, y]) ++ inv [x, y, x]) ++ [x, y, x, Y, X, Y]) :=
          ac_mulRR _ _
      _ ∼ ([x, y, x, Y, X, Y], [x, y] ++ (pow x (k + 1) ++ pow Y N ++ [x, Y, X] ++ pow y m')) := ac_feqR _ hmul
      _ ∼ ([x, y, x, Y, X, Y], (pow x (k + 1) ++ pow Y N ++ [x, Y, X] ++ pow y m') ++ [x, y]) := ac_rotR _ [x, y] _
      _ = ([x, y, x, Y, X, Y], pow x (k + 1) ++ pow Y N ++ [x, Y, X] ++ pow y m' ++ [x, y]) := by simp [List.append_assoc]
      _ ∼ ([x, y, x, Y, X, Y], pow x ((k + 1) + m') ++ pow Y N ++ [x, Y, X, x, y]) := ih (k + 1)
      _ = ([x, y, x, Y, X, Y], pow x (k + (m' + 1)) ++ pow Y N ++ [x, Y, X, x, y]) := by
          have hk : (k + 1) + m' = k + (m' + 1) := by omega
          rw [hk]

private theorem conj43d_ge2 (m : Nat) : MS (m + 2) [X, Y, x, x, Y] ∼ AK (m + 2) := by
  let n := m + 2
  have hr0_rot : r0 n = ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1) := by simp [r0, List.append_assoc]
  have hm1 : [Y, X, Y, x, x] ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ≈ᶠ
      [Y] ++ ([X, Y, x] ++ pow Y n ++ [x] ++ pow y n) ++ [y] := by
    have hi : inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) = [X] ++ pow Y n ++ [x] ++ pow y (n + 1) := by
      simp [inv_append, List.append_assoc]
    rw [hi, pow_succ_right y n]
    have hc := feq_const_mid [Y, X, Y, x] (pow Y n ++ [x] ++ pow y n ++ [y]) [x, X] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm1_rot : ([X, Y, x] ++ pow Y n ++ [x] ++ pow y n) ++ [y, Y] ≈ᶠ [X, Y, x] ++ pow Y n ++ [x] ++ pow y n := by
    have hc := feq_const_mid ([X, Y, x] ++ pow Y n ++ [x] ++ pow y n) [] [y, Y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hinv_m1 : inv ([X, Y, x] ++ pow Y n ++ [x] ++ pow y n) = pow Y n ++ [X] ++ pow y n ++ [X, y, x] := by
    simp [inv_append, List.append_assoc]
  have hm2 : (pow Y n ++ [X] ++ pow y n ++ [X, y, x]) ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ≈ᶠ
      pow Y n ++ ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y]) ++ pow y n := by
    have hi : inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) = [X] ++ pow Y n ++ [x] ++ pow y (n + 1) := by
      simp [inv_append, List.append_assoc]
    rw [hi]
    have hyn : pow Y n = [Y] ++ pow Y (m + 1) := rfl
    have hpy : pow y (n + 1) = [y] ++ pow y n := rfl
    have hc := feq_const_mid (pow Y n ++ [X] ++ pow y n ++ [X]) (pow Y (m + 1) ++ [x, y] ++ pow y n)
      [y, x, X, Y] [] (by decide)
    calc (pow Y n ++ [X] ++ pow y n ++ [X, y, x]) ++ ([X] ++ pow Y n ++ [x] ++ pow y (n + 1))
      _ = (pow Y n ++ [X] ++ pow y n ++ [X, y, x]) ++ ([X] ++ ([Y] ++ pow Y (m + 1)) ++ [x] ++ ([y] ++ pow y n)) := by
          rw [hyn, hpy]
      _ ≈ᶠ pow Y n ++ ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y]) ++ pow y n := by
          simpa [List.append_assoc] using hc
  have hm2_cancel : ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y]) ++ pow y n ++ pow Y n ≈ᶠ
      [X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y] := by
    simpa using feq_pow_mid ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y]) [] y n
  have hinv_m2 : inv ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y]) =
      ([Y, X] ++ pow y (m + 1) ++ [x]) ++ (pow Y n ++ [x]) := by simp [inv_append, List.append_assoc]
  have hm3 : (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ inv (pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) ≈ᶠ
      pow Y n ++ [Y, X, y, x, y, X] ++ pow y n := by
    have hi : inv (pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) = [X] ++ pow Y (m + 1) ++ [x, y, X] ++ pow y n := by
      simp [inv_append, List.append_assoc]
    rw [hi]
    have hp1 : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    have hp2 : pow y n = [y] ++ pow y (m + 1) := rfl
    rw [hp1, hp2]
    have hc1 := feq_const_mid (pow Y n ++ [Y, X, y] ++ pow y (m + 1)) (pow Y (m + 1) ++ [x, y, X] ++ pow y n)
      [x, X] [] (by decide)
    have hc2 := feq_pow_mid (pow Y n ++ [Y, X, y]) ([x, y, X] ++ pow y n) y (m + 1)
    calc (pow Y n ++ [Y]) ++ [X] ++ ([y] ++ pow y (m + 1)) ++ [x] ++ ([X] ++ pow Y (m + 1) ++ [x, y, X] ++ pow y n)
      _ ≈ᶠ pow Y n ++ [Y, X, y] ++ pow y (m + 1) ++ pow Y (m + 1) ++ [x, y, X] ++ pow y n := by
          simpa [List.append_assoc] using hc1
      _ ≈ᶠ pow Y n ++ [Y, X, y] ++ [x, y, X] ++ pow y n := by simpa [List.append_assoc] using hc2
      _ = pow Y n ++ [Y, X, y, x, y, X] ++ pow y n := by simp [List.append_assoc]
  have hm3_cancel : [Y, X, y, x, y, X] ++ pow y n ++ pow Y n ≈ᶠ [Y, X, y, x, y, X] := by
    simpa using feq_pow_mid [Y, X, y, x, y, X] [] y n
  have hm4 : ([Y] ++ (pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) ++ [y]) ++ [Y, X, Y, x, y, x] ≈ᶠ
      (pow Y (n + 1) ++ [x, Y, X] ++ pow y m ++ [x, y]) ++ [x] := by
    rw [pow_succ_right y m]
    have hc := feq_const_mid ([Y] ++ pow Y n ++ [x, Y, X] ++ pow y m) []
      [y, x, y, Y, X, Y, x, y, x] [x, y, x] (by decide)
    have hp : pow Y (n + 1) = [Y] ++ pow Y n := rfl
    rw [hp]
    simpa [List.append_assoc] using hc
  have hend_fin : pow x (1 + m) ++ pow Y (n + 1) ++ [x, Y, X, x, y] ≈ᶠ (pow x (1 + m) ++ pow Y (n + 1)) ++ [x] := by
    have hc := feq_const_mid (pow x (1 + m) ++ pow Y (n + 1)) [] [x, Y, X, x, y] [x] (by decide)
    simpa [List.append_assoc] using hc
  have hxn : [x] ++ (pow x (1 + m) ++ pow Y (n + 1)) = pow x n ++ pow Y (n + 1) := by
    have h1 : (1 + m) + 1 = n := by omega
    rw [← h1]
    simp [pow]
  calc MS n [X, Y, x, x, Y]
    _ = (([X] ++ pow y n ++ [x]) ++ pow Y (n + 1), [X, Y, x, x] ++ [Y]) := by rw [MS, hr0_rot]; rfl
    _ ∼ ([X, Y, x, x] ++ [Y], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := ACReach.swap _ _
    _ ∼ ([Y, X, Y, x, x], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := ac_rotL [X, Y, x, x] [Y] _
    _ ∼ ([Y, X, Y, x, x], pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by
        simpa [List.append_assoc] using ac_rotR [Y, X, Y, x, x] ([X] ++ pow y n ++ [x]) (pow Y (n + 1))
    _ ∼ ([Y, X, Y, x, x] ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]), pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) :=
        ac_mulRL_inv _ _
    _ ∼ ([Y] ++ ([X, Y, x] ++ pow Y n ++ [x] ++ pow y n ++ [y]), pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by
        simpa [List.append_assoc] using ac_feqL hm1 _
    _ ∼ (([X, Y, x] ++ pow Y n ++ [x] ++ pow y n ++ [y]) ++ [Y], pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) :=
        ac_rotL [Y] _ _
    _ ∼ ([X, Y, x] ++ pow Y n ++ [x] ++ pow y n, pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by
        simpa [List.append_assoc] using ac_feqL hm1_rot _
    _ ∼ (inv ([X, Y, x] ++ pow Y n ++ [x] ++ pow y n), pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := ACReach.invL _ _
    _ = (pow Y n ++ [X] ++ pow y n ++ [X, y, x], pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by rw [hinv_m1]
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], pow Y n ++ [X] ++ pow y n ++ [X, y, x]) := ACReach.swap _ _
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         (pow Y n ++ [X] ++ pow y n ++ [X, y, x]) ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x])) := ac_mulRR_inv _ _
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         pow Y n ++ ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y] ++ pow y n)) := by
        simpa [List.append_assoc] using ac_feqR _ hm2
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
         ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y] ++ pow y n) ++ pow Y n) := ac_rotR _ (pow Y n) _
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], [X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y]) := by
        simpa [List.append_assoc] using ac_feqR _ hm2_cancel
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], inv ([X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [x, y])) := ac_invR _ _
    _ = (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], ([Y, X] ++ pow y (m + 1) ++ [x]) ++ (pow Y n ++ [x])) := by rw [hinv_m2]
    _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := by
        simpa [List.append_assoc] using ac_rotR _ ([Y, X] ++ pow y (m + 1) ++ [x]) (pow Y n ++ [x])
    _ ∼ ((pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ++ inv (pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]),
         pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := ac_mulRL_inv _ _
    _ ∼ (pow Y n ++ ([Y, X, y, x, y, X] ++ pow y n), pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := by
        simpa [List.append_assoc] using ac_feqL hm3 _
    _ ∼ (([Y, X, y, x, y, X] ++ pow y n) ++ pow Y n, pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := ac_rotL (pow Y n) _ _
    _ ∼ ([Y, X, y, x, y, X], pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := by
        simpa [List.append_assoc] using ac_feqL hm3_cancel _
    _ ∼ (inv [Y, X, y, x, y, X], pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := ACReach.invL _ _
    _ = ([x] ++ [Y, X, Y, x, y], pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := rfl
    _ ∼ ([Y, X, Y, x, y, x], pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) := ac_rotL [x] [Y, X, Y, x, y] _
    _ ∼ ([Y, X, Y, x, y, x], [Y] ++ (pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) ++ inv [Y]) := ac_conjR_word [Y] _ _
    _ ∼ ([Y, X, Y, x, y, x], ([Y] ++ (pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) ++ [y]) ++ [Y, X, Y, x, y, x]) :=
        ac_mulRR [Y, X, Y, x, y, x] ([Y] ++ (pow Y n ++ [x, Y, X] ++ pow y (m + 1) ++ [x]) ++ [y])
    _ ∼ ([Y, X, Y, x, y, x], (pow Y (n + 1) ++ [x, Y, X] ++ pow y m ++ [x, y]) ++ [x]) := ac_feqR _ hm4
    _ ∼ ([Y, X, Y, x, y, x], [x] ++ (pow Y (n + 1) ++ [x, Y, X] ++ pow y m ++ [x, y])) := ac_rotR _ _ [x]
    _ = ([Y, X, Y] ++ [x, y, x], pow x 1 ++ pow Y (n + 1) ++ [x, Y, X] ++ pow y m ++ [x, y]) := by simp [pow, List.append_assoc]
    _ ∼ ([x, y, x, Y, X, Y], pow x 1 ++ pow Y (n + 1) ++ [x, Y, X] ++ pow y m ++ [x, y]) := ac_rotL [Y, X, Y] [x, y, x] _
    _ ∼ ([x, y, x, Y, X, Y], pow x (1 + m) ++ pow Y (n + 1) ++ [x, Y, X, x, y]) := conj43d_loop (n + 1) m 1
    _ ∼ ([x, y, x, Y, X, Y], (pow x (1 + m) ++ pow Y (n + 1)) ++ [x]) := ac_feqR _ hend_fin
    _ ∼ ([x, y, x, Y, X, Y], [x] ++ (pow x (1 + m) ++ pow Y (n + 1))) := ac_rotR _ _ [x]
    _ = AK n := by rw [hxn]; rfl

private theorem conj43d_n1 : MS 1 [X, Y, x, x, Y] ∼ AK 1 := by
  calc MS 1 [X, Y, x, x, Y]
    _ = ([X, y, x, Y, Y], [X, Y, x, x, Y]) := rfl
    _ ∼ ([X, Y, x, x, Y], [X, y, x, Y, Y]) := ACReach.swap _ _
    _ = ([X, Y, x, x] ++ [Y], [X, y, x] ++ [Y, Y]) := rfl
    _ ∼ ([Y, X, Y, x, x], [X, y, x] ++ [Y, Y]) := ac_rotL [X, Y, x, x] [Y] _
    _ ∼ ([Y, X, Y, x, x], [Y, Y, X, y, x]) := ac_rotR _ [X, y, x] [Y, Y]
    _ ∼ ([Y, X, Y, x, x] ++ inv [Y, Y, X, y, x], [Y, Y, X, y, x]) := ac_mulRL_inv _ _
    _ ∼ ([Y] ++ [X, Y, x, Y, x, y, y], [Y, Y, X, y, x]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ ∼ ([X, Y, x, Y, x, y, y] ++ [Y], [Y, Y, X, y, x]) := ac_rotL [Y] _ _
    _ ∼ ([X, Y, x, Y, x, y], [Y, Y, X, y, x]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ ∼ (inv [X, Y, x, Y, x, y], [Y, Y, X, y, x]) := ACReach.invL _ _
    _ = ([Y, X, y, X, y, x], [Y, Y, X, y, x]) := rfl
    _ ∼ ([Y, Y, X, y, x], [Y, X, y, X, y, x]) := ACReach.swap _ _
    _ ∼ ([Y, Y, X, y, x], [Y, X, y, X, y, x] ++ inv [Y, Y, X, y, x]) := ac_mulRR_inv _ _
    _ ∼ ([Y, Y, X, y, x], [Y, X, y, y] ++ [y]) := ac_feqR _ (feq_of_freduce _ _ (by decide))
    _ ∼ ([Y, Y, X, y, x], [y] ++ [Y, X, y, y]) := ac_rotR _ [Y, X, y, y] [y]
    _ ∼ ([Y, Y, X, y, x], [X, y, y]) := ac_feqR _ (feq_of_freduce _ _ (by decide))
    _ ∼ ([Y, Y, X, y, x], inv [X, y, y]) := ac_invR _ _
    _ = ([Y, Y] ++ [X, y, x], [Y, Y] ++ [x]) := rfl
    _ ∼ ([Y, Y] ++ [X, y, x], [x, Y, Y]) := ac_rotR _ [Y, Y] [x]
    _ ∼ ([X, y, x, Y, Y], [x, Y, Y]) := ac_rotL [Y, Y] [X, y, x] _
    _ ∼ ([X, y, x, Y, Y] ++ inv [x, Y, Y], [x, Y, Y]) := ac_mulRL_inv _ _
    _ ∼ ([X, y], [x, Y, Y]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ ∼ (inv [X, y], [x, Y, Y]) := ACReach.invL _ _
    _ = ([Y] ++ [x], [x, Y, Y]) := rfl
    _ ∼ ([x, Y], [x, Y, Y]) := ac_rotL [Y] [x] _
    _ ∼ ([x, Y] ++ inv [x, Y, Y], [x, Y, Y]) := ac_mulRL_inv _ _
    _ ∼ ([x, y] ++ [X], [x, Y, Y]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ ∼ ([X] ++ [x, y], [x, Y, Y]) := ac_rotL [x, y] [X] _
    _ ∼ ([y], [x, Y, Y]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ = ([y], [x] ++ [Y, Y]) := rfl
    _ ∼ ([y], [Y, Y, x]) := ac_rotR _ [x] [Y, Y]
    _ ∼ ([y] ++ [Y, Y, x], [Y, Y, x]) := ACReach.mulRL _ _
    _ ∼ ([Y, x], [Y, Y, x]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ ∼ (inv [Y, x], [Y, Y, x]) := ACReach.invL _ _
    _ = ([X] ++ [y], [Y, Y, x]) := rfl
    _ ∼ ([y, X], [Y, Y, x]) := ac_rotL [X] [y] _
    _ ∼ (inv [y, X], [Y, Y, x]) := ACReach.invL _ _
    _ = ([x, Y], [Y, Y, x]) := rfl
    _ ∼ ([x, Y] ++ inv [Y, Y, x], [Y, Y, x]) := ac_mulRL_inv _ _
    _ ∼ ([x, Y, X, y] ++ [y], [Y, Y, x]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ ∼ ([y, x, Y, X, y], [Y, Y, x]) := ac_rotL [x, Y, X, y] [y] _
    _ ∼ ([y, x, Y, X, y] ++ [Y, Y, x], [Y, Y, x]) := ACReach.mulRL _ _
    _ ∼ ([y, x, Y, X, Y] ++ [x], [Y, Y, x]) := ac_feqL (feq_of_freduce _ _ (by decide)) _
    _ ∼ ([x, y, x, Y, X, Y], [Y, Y] ++ [x]) := ac_rotL [y, x, Y, X, Y] [x] _
    _ ∼ ([x, y, x, Y, X, Y], [x, Y, Y]) := ac_rotR _ [Y, Y] [x]

theorem conjecture_4_3_d (n : Nat) (hn : n ≥ 1) : MS n [X, Y, x, x, Y] ∼ AK n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact conj43d_n1
    | succ m => exact conj43d_ge2 m

theorem conjecture_4_3_c (n : Nat) (hn : n ≥ 1) : MS n [X, y, x, x, y] ∼ AKsig n := by
  have h := ac_sigma_ms_lift (conjecture_4_3_d n hn)
  simpa [AK, AKsig] using h

-- ============================================================================
-- 3. Families 8A/8B, 9A/9B, 13A/13B (Exact 3-Mult Reductions for ALL n!)
-- ============================================================================

theorem family_8A_all_n (n : Nat) (hn : n ≥ 1) : MS n [X, y, x, y, X, y] ∼ AK n := by
  have hr0_rot : r0 n = ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1) := by simp [r0, List.append_assoc]
  have hm1 : [Y, X, Y, x, Y, x] ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ≈ᶠ
      [Y] ++ ([X, Y, x] ++ pow Y (n + 1) ++ [x] ++ pow y n) ++ [y] := by
    have hi : inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) = [X] ++ pow Y n ++ [x] ++ pow y (n + 1) := by
      simp [inv_append, List.append_assoc]
    rw [hi, pow_succ_right y n]
    have hpy : [Y] ++ pow Y n = pow Y (n + 1) := rfl
    have hc := feq_const_mid [Y, X, Y, x, Y] (pow Y n ++ [x] ++ pow y n ++ [y]) [x, X] [] (by decide)
    simpa [← hpy, List.append_assoc] using hc
  have hm1_cancel : ([X, Y, x] ++ pow Y (n + 1) ++ [x] ++ pow y n) ++ [y, Y] ≈ᶠ
      [X, Y, x] ++ (pow Y (n + 1) ++ [x] ++ pow y n) := by
    have hc := feq_const_mid ([X, Y, x] ++ pow Y (n + 1) ++ [x] ++ pow y n) [] [y, Y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm2 : (pow Y (n + 1) ++ [x] ++ pow y n ++ [X, Y, x]) ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) ≈ᶠ
      pow Y (n + 1) ++ ([x] ++ pow y n ++ [X] ++ pow Y (n + 1) ++ [x]) ++ pow y (n + 1) := by
    have hi : inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) = [X] ++ pow Y n ++ [x] ++ pow y (n + 1) := by
      simp [inv_append, List.append_assoc]
    rw [hi]
    have hpy : [Y] ++ pow Y n = pow Y (n + 1) := rfl
    have hc := feq_const_mid (pow Y (n + 1) ++ [x] ++ pow y n ++ [X, Y]) (pow Y n ++ [x] ++ pow y (n + 1))
      [x, X] [] (by decide)
    simpa [← hpy, List.append_assoc] using hc
  have hm2_cancel : ([x] ++ pow y n ++ [X] ++ pow Y (n + 1) ++ [x]) ++ pow y (n + 1) ++ pow Y (n + 1) ≈ᶠ
      ([x] ++ pow y n ++ [X]) ++ (pow Y (n + 1) ++ [x]) := by
    simpa [List.append_assoc] using feq_pow_mid ([x] ++ pow y n ++ [X] ++ pow Y (n + 1) ++ [x]) [] y (n + 1)
  have hm3 : (pow Y (n + 1) ++ [x, x] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n) ≈ᶠ
      pow Y (n + 1) ++ [x, x, Y, X] ++ pow y n := by
    have hc1 := feq_const_mid (pow Y (n + 1) ++ [x, x] ++ pow y n) (pow Y (n + 1) ++ [X] ++ pow y n)
      [X, x] [] (by decide)
    have hp : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    have hc2 := feq_pow_mid (pow Y (n + 1) ++ [x, x]) ([Y, X] ++ pow y n) y n
    calc (pow Y (n + 1) ++ [x, x] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)
      _ ≈ᶠ pow Y (n + 1) ++ [x, x] ++ pow y n ++ pow Y (n + 1) ++ [X] ++ pow y n := by simpa [List.append_assoc] using hc1
      _ = pow Y (n + 1) ++ [x, x] ++ pow y n ++ pow Y n ++ [Y, X] ++ pow y n := by rw [hp]; simp [List.append_assoc]
      _ ≈ᶠ pow Y (n + 1) ++ [x, x] ++ ([Y, X] ++ pow y n) := by simpa [List.append_assoc] using hc2
      _ = pow Y (n + 1) ++ [x, x, Y, X] ++ pow y n := by simp [List.append_assoc]
  have hm3_cancel : pow y n ++ pow Y (n + 1) ++ [x, x, Y, X] ≈ᶠ [Y, x, x, Y] ++ [X] := by
    have hp : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    rw [hp]
    simpa [List.append_assoc] using feq_pow_mid [] ([Y, x, x, Y, X]) y n
  have hmid : MS n [X, y, x, y, X, y] ∼ MS n [X, Y, x, x, Y] :=
    calc MS n [X, y, x, y, X, y]
      _ = (([X] ++ pow y n ++ [x]) ++ pow Y (n + 1), [X, y, x, y, X, y]) := by rw [MS, hr0_rot]
      _ ∼ ([X, y, x, y, X, y], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := ACReach.swap _ _
      _ ∼ (inv [X, y, x, y, X, y], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := ACReach.invL _ _
      _ = ([Y, x] ++ [Y, X, Y, x], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := rfl
      _ ∼ ([Y, X, Y, x, Y, x], ([X] ++ pow y n ++ [x]) ++ pow Y (n + 1)) := ac_rotL [Y, x] [Y, X, Y, x] _
      _ ∼ ([Y, X, Y, x, Y, x], pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by
          simpa [List.append_assoc] using ac_rotR _ ([X] ++ pow y n ++ [x]) (pow Y (n + 1))
      _ ∼ ([Y, X, Y, x, Y, x] ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x]), pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) :=
          ac_mulRL_inv _ _
      _ ∼ ([Y] ++ ([X, Y, x] ++ pow Y (n + 1) ++ [x] ++ pow y n ++ [y]), pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by
          simpa [List.append_assoc] using ac_feqL hm1 _
      _ ∼ (([X, Y, x] ++ pow Y (n + 1) ++ [x] ++ pow y n ++ [y]) ++ [Y], pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) :=
          ac_rotL [Y] _ _
      _ ∼ ([X, Y, x] ++ (pow Y (n + 1) ++ [x] ++ pow y n), pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) := by
          simpa [List.append_assoc] using ac_feqL hm1_cancel _
      _ ∼ ((pow Y (n + 1) ++ [x] ++ pow y n) ++ [X, Y, x], pow Y (n + 1) ++ [X] ++ pow y n ++ [x]) :=
          ac_rotL [X, Y, x] _ _
      _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], pow Y (n + 1) ++ [x] ++ pow y n ++ [X, Y, x]) := by
          simpa [List.append_assoc] using ACReach.swap _ _
      _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
           (pow Y (n + 1) ++ [x] ++ pow y n ++ [X, Y, x]) ++ inv (pow Y (n + 1) ++ [X] ++ pow y n ++ [x])) :=
          ac_mulRR_inv _ _
      _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
           pow Y (n + 1) ++ ([x] ++ pow y n ++ [X] ++ pow Y (n + 1) ++ [x] ++ pow y (n + 1))) := by
          simpa [List.append_assoc] using ac_feqR _ hm2
      _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x],
           ([x] ++ pow y n ++ [X] ++ pow Y (n + 1) ++ [x] ++ pow y (n + 1)) ++ pow Y (n + 1)) :=
          ac_rotR _ (pow Y (n + 1)) _
      _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], ([x] ++ pow y n ++ [X]) ++ (pow Y (n + 1) ++ [x])) := by
          simpa [List.append_assoc] using ac_feqR _ hm2_cancel
      _ ∼ (pow Y (n + 1) ++ [X] ++ pow y n ++ [x], (pow Y (n + 1) ++ [x]) ++ ([x] ++ pow y n ++ [X])) :=
          ac_rotR _ ([x] ++ pow y n ++ [X]) (pow Y (n + 1) ++ [x])
      _ = ((pow Y (n + 1) ++ [X] ++ pow y n) ++ [x], pow Y (n + 1) ++ [x, x] ++ pow y n ++ [X]) := by
          simp [List.append_assoc]
      _ ∼ ([x] ++ (pow Y (n + 1) ++ [X] ++ pow y n), pow Y (n + 1) ++ [x, x] ++ pow y n ++ [X]) :=
          ac_rotL (pow Y (n + 1) ++ [X] ++ pow y n) [x] _
      _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
           (pow Y (n + 1) ++ [x, x] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)) :=
          ac_mulRR ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n) (pow Y (n + 1) ++ [x, x] ++ pow y n ++ [X])
      _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, (pow Y (n + 1) ++ [x, x, Y, X]) ++ pow y n) := by
          simpa [List.append_assoc] using ac_feqR _ hm3
      _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, pow y n ++ (pow Y (n + 1) ++ [x, x, Y, X])) :=
          ac_rotR _ (pow Y (n + 1) ++ [x, x, Y, X]) (pow y n)
      _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [Y, x, x, Y] ++ [X]) := by
          simpa [List.append_assoc] using ac_feqR _ hm3_cancel
      _ ∼ (([x] ++ pow Y (n + 1)) ++ ([X] ++ pow y n), [X, Y, x, x, Y]) := by
          simpa [List.append_assoc] using ac_rotR _ [Y, x, x, Y] [X]
      _ ∼ (([X] ++ pow y n) ++ ([x] ++ pow Y (n + 1)), [X, Y, x, x, Y]) :=
          ac_rotL ([x] ++ pow Y (n + 1)) ([X] ++ pow y n) _
      _ = MS n [X, Y, x, x, Y] := by simp [MS, r0, List.append_assoc]
  exact ACReach.trans hmid (conjecture_4_3_d n hn)

theorem family_8B_all_n (n : Nat) (hn : n ≥ 1) : MS n [X, Y, x, Y, X, Y] ∼ AKsig n := by
  have h := ac_sigma_ms_lift (family_8A_all_n n hn)
  simpa [AK, AKsig] using h

-- Family 9A & 9B: MS(n, X y x y x y) ~ AKsig n (ALL n >= 2)
theorem family_9A_all_n (n : Nat) (hn : n ≥ 2) : MS n [X, y, x, y, x, y] ∼ AKsig n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let N := m + 2
  have hm1 : [X, Y, X, Y, x, Y] ++ inv (r0 N) ≈ᶠ ([X] ++ ([Y, X, Y, x] ++ pow y N ++ [X] ++ pow Y N)) ++ [x] := by
    have hi : inv (r0 N) = pow y (N + 1) ++ [X] ++ pow Y N ++ [x] := by simp [r0, inv_append, List.append_assoc]
    rw [hi]
    have hpy : pow y (N + 1) = [y] ++ pow y N := rfl
    rw [hpy]
    have hc := feq_const_mid [X, Y, X, Y, x] (pow y N ++ [X] ++ pow Y N ++ [x]) [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm1_rot : [x] ++ ([X] ++ ([Y, X, Y, x] ++ pow y N ++ [X] ++ pow Y N)) ≈ᶠ
      ([Y, X, Y, x] ++ pow y N ++ [X, Y]) ++ pow Y (m + 1) := by
    have hp : pow Y N = [Y] ++ pow Y (m + 1) := rfl
    rw [hp]
    have hc := feq_const_mid [] ([Y, X, Y, x] ++ pow y N ++ [X, Y] ++ pow Y (m + 1)) [x, X] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm2 : (pow Y N ++ [X, Y, x] ++ pow y N ++ [X, Y]) ++ inv (pow Y N ++ [X] ++ pow y N ++ [x, Y]) ≈ᶠ
      pow Y N ++ ([X, Y, x] ++ pow y N ++ [X, X] ++ pow Y N ++ [x]) ++ pow y N := by
    have hi : inv (pow Y N ++ [X] ++ pow y N ++ [x, Y]) = [y, X] ++ pow Y N ++ [x] ++ pow y N := by
      simp [inv_append, List.append_assoc]
    rw [hi]
    have hc := feq_const_mid (pow Y N ++ [X, Y, x] ++ pow y N ++ [X]) ([X] ++ pow Y N ++ [x] ++ pow y N)
      [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm2_cancel : ([X, Y, x] ++ pow y N ++ [X, X] ++ pow Y N ++ [x]) ++ pow y N ++ pow Y N ≈ᶠ
      ([X] ++ ([Y, x] ++ pow y N ++ [X, X] ++ pow Y N)) ++ [x] := by
    simpa [List.append_assoc] using feq_pow_mid ([X, Y, x] ++ pow y N ++ [X, X] ++ pow Y N ++ [x]) [] y N
  have hm2_rot : [x] ++ ([X] ++ ([Y, x] ++ pow y N ++ [X, X] ++ pow Y N)) ≈ᶠ
      ([Y, x] ++ pow y N ++ [X, X, Y, Y]) ++ pow Y m := by
    have hp : pow Y N = [Y, Y] ++ pow Y m := rfl
    rw [hp]
    have hc := feq_const_mid [] ([Y, x] ++ pow y N ++ [X, X, Y, Y] ++ pow Y m) [x, X] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm3 : (pow Y (m + 1) ++ [x] ++ pow y N ++ [X, X, Y, Y]) ++ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1)) ≈ᶠ
      pow Y (m + 1) ++ ([x] ++ pow y N ++ [X, X, Y, x] ++ pow Y (N + 1) ++ [X]) ++ pow y (m + 1) := by
    have hc := feq_const_mid (pow Y (m + 1) ++ [x] ++ pow y N ++ [X, X, Y]) ([x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1))
      [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm3_c1 : ([x] ++ pow y N ++ [X, X, Y, x] ++ pow Y (N + 1) ++ [X]) ++ pow y (m + 1) ++ pow Y (m + 1) ≈ᶠ
      [x] ++ (pow y N ++ [X, X, Y, x] ++ pow Y (N + 1)) ++ [X] := by
    simpa [List.append_assoc] using feq_pow_mid ([x] ++ pow y N ++ [X, X, Y, x] ++ pow Y (N + 1) ++ [X]) [] y (m + 1)
  have hm3_c2 : [X] ++ ([x] ++ (pow y N ++ [X, X, Y, x] ++ pow Y (N + 1))) ≈ᶠ
      pow y N ++ ([X, X, Y, x, Y] ++ pow Y N) := by
    have hp : pow Y (N + 1) = [Y] ++ pow Y N := rfl
    rw [hp]
    have hc := feq_const_mid [] (pow y N ++ [X, X, Y, x, Y] ++ pow Y N) [X, x] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm3_c3 : ([X, X, Y, x, Y] ++ pow Y N) ++ pow y N ≈ᶠ [X, X, Y, x, Y] := by
    simpa using feq_pow_mid [X, X, Y, x, Y] [] Y N
  have hr0_a : r0 N = ([X] ++ pow y N ++ [x, Y]) ++ pow Y N := by
    have hp : pow Y (N + 1) = [Y] ++ pow Y N := rfl
    simp [r0, hp, List.append_assoc]
  have hr0_b : pow Y N ++ [X] ++ pow y N ++ [x, Y] = (pow Y N ++ [X] ++ pow y (m + 1)) ++ [y, x, Y] := by
    rw [pow_succ_right y (m + 1)]; simp [List.append_assoc]
  have hr0_c : [y, x, Y] ++ (pow Y N ++ [X] ++ pow y (m + 1)) = [y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1) := by
    have hp : pow Y (N + 1) = [Y] ++ pow Y N := rfl
    rw [hp]; simp [List.append_assoc]
  have hmid : MS N [X, y, x, y, x, y] ∼ MS N [X, y, x, x, y] :=
    calc MS N [X, y, x, y, x, y]
      _ ∼ ([X, y, x, y, x, y], r0 N) := ACReach.swap _ _
      _ ∼ (inv [X, y, x, y, x, y], r0 N) := ACReach.invL _ _
      _ = ([Y] ++ [X, Y, X, Y, x], r0 N) := rfl
      _ ∼ ([X, Y, X, Y, x, Y], r0 N) := ac_rotL [Y] [X, Y, X, Y, x] _
      _ ∼ ([X, Y, X, Y, x, Y] ++ inv (r0 N), r0 N) := ac_mulRL_inv _ _
      _ ∼ (([X] ++ ([Y, X, Y, x] ++ pow y N ++ [X] ++ pow Y N)) ++ [x], r0 N) := ac_feqL hm1 _
      _ ∼ ([x] ++ ([X] ++ ([Y, X, Y, x] ++ pow y N ++ [X] ++ pow Y N)), r0 N) := ac_rotL _ [x] _
      _ ∼ (([Y, X, Y, x] ++ pow y N ++ [X, Y]) ++ pow Y (m + 1), r0 N) := ac_feqL hm1_rot _
      _ ∼ (pow Y (m + 1) ++ ([Y, X, Y, x] ++ pow y N ++ [X, Y]), r0 N) := ac_rotL _ (pow Y (m + 1)) _
      _ = (pow Y N ++ [X, Y, x] ++ pow y N ++ [X, Y], ([X] ++ pow y N ++ [x, Y]) ++ pow Y N) := by
          have hp : pow Y N = pow Y (m + 1) ++ [Y] := pow_succ_right Y (m + 1)
          rw [hr0_a, hp]; simp [List.append_assoc]
      _ ∼ (([X] ++ pow y N ++ [x, Y]) ++ pow Y N, pow Y N ++ [X, Y, x] ++ pow y N ++ [X, Y]) := ACReach.swap _ _
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y], pow Y N ++ [X, Y, x] ++ pow y N ++ [X, Y]) := by
          simpa [List.append_assoc] using ac_rotL ([X] ++ pow y N ++ [x, Y]) (pow Y N) _
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y],
           (pow Y N ++ [X, Y, x] ++ pow y N ++ [X, Y]) ++ inv (pow Y N ++ [X] ++ pow y N ++ [x, Y])) := ac_mulRR_inv _ _
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y],
           pow Y N ++ ([X, Y, x] ++ pow y N ++ [X, X] ++ pow Y N ++ [x] ++ pow y N)) := by
          simpa [List.append_assoc] using ac_feqR _ hm2
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y],
           ([X, Y, x] ++ pow y N ++ [X, X] ++ pow Y N ++ [x] ++ pow y N) ++ pow Y N) := ac_rotR _ (pow Y N) _
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y], ([X] ++ ([Y, x] ++ pow y N ++ [X, X] ++ pow Y N)) ++ [x]) := by
          simpa [List.append_assoc] using ac_feqR _ hm2_cancel
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y], [x] ++ ([X] ++ ([Y, x] ++ pow y N ++ [X, X] ++ pow Y N))) :=
          ac_rotR _ _ [x]
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y], ([Y, x] ++ pow y N ++ [X, X, Y, Y]) ++ pow Y m) := ac_feqR _ hm2_rot
      _ ∼ (pow Y N ++ [X] ++ pow y N ++ [x, Y], pow Y m ++ ([Y, x] ++ pow y N ++ [X, X, Y, Y])) :=
          ac_rotR _ _ (pow Y m)
      _ = ((pow Y N ++ [X] ++ pow y (m + 1)) ++ [y, x, Y], pow Y (m + 1) ++ [x] ++ pow y N ++ [X, X, Y, Y]) := by
          have hp : pow Y (m + 1) = pow Y m ++ [Y] := pow_succ_right Y m
          rw [hr0_b, hp]; simp [List.append_assoc]
      _ ∼ ([y, x, Y] ++ (pow Y N ++ [X] ++ pow y (m + 1)), pow Y (m + 1) ++ [x] ++ pow y N ++ [X, X, Y, Y]) :=
          ac_rotL _ [y, x, Y] _
      _ = ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1), pow Y (m + 1) ++ [x] ++ pow y N ++ [X, X, Y, Y]) := by
          rw [hr0_c]
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1),
           (pow Y (m + 1) ++ [x] ++ pow y N ++ [X, X, Y, Y]) ++ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1))) :=
          ac_mulRR _ _
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1),
           pow Y (m + 1) ++ ([x] ++ pow y N ++ [X, X, Y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1))) := by
          simpa [List.append_assoc] using ac_feqR _ hm3
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1),
           ([x] ++ pow y N ++ [X, X, Y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1)) ++ pow Y (m + 1)) :=
          ac_rotR _ (pow Y (m + 1)) _
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1),
           ([x] ++ (pow y N ++ [X, X, Y, x] ++ pow Y (N + 1))) ++ [X]) := by
          simpa [List.append_assoc] using ac_feqR _ hm3_c1
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1),
           [X] ++ ([x] ++ (pow y N ++ [X, X, Y, x] ++ pow Y (N + 1)))) := ac_rotR _ _ [X]
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1), pow y N ++ ([X, X, Y, x, Y] ++ pow Y N)) :=
          ac_feqR _ hm3_c2
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1), ([X, X, Y, x, Y] ++ pow Y N) ++ pow y N) :=
          ac_rotR _ (pow y N) _
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1), [X, X, Y, x, Y]) := by
          simpa [List.append_assoc] using ac_feqR _ hm3_c3
      _ ∼ ([y, x] ++ pow Y (N + 1) ++ [X] ++ pow y (m + 1), inv [X, X, Y, x, Y]) := ac_invR _ _
      _ = (([y] ++ ([x] ++ pow Y (N + 1))) ++ ([X] ++ pow y (m + 1)), [y] ++ [X, y, x, x]) := by
          simp [inv, bar, List.append_assoc]
      _ ∼ (([y] ++ ([x] ++ pow Y (N + 1))) ++ ([X] ++ pow y (m + 1)), [X, y, x, x, y]) :=
          ac_rotR _ [y] [X, y, x, x]
      _ ∼ (([X] ++ pow y (m + 1)) ++ ([y] ++ ([x] ++ pow Y (N + 1))), [X, y, x, x, y]) :=
          ac_rotL _ ([X] ++ pow y (m + 1)) _
      _ = MS N [X, y, x, x, y] := by
          rw [MS, r0, pow_succ_right y (m + 1)]; simp [List.append_assoc]
  exact ACReach.trans hmid (conjecture_4_3_c N (by omega))

theorem family_9B_all_n (n : Nat) (hn : n ≥ 2) : MS n [X, Y, x, Y, x, Y] ∼ AK n := by
  have h := ac_sigma_ms_lift (family_9A_all_n n hn)
  simpa [AK, AKsig] using h

-- Family 13A & 13B: MS(n, X Y^2 X y x y) ~ AK(n) (ALL n >= 2)
theorem family_13A_all_n (n : Nat) (hn : n ≥ 2) : MS n [X, Y, Y, X, y, x, y] ∼ AK n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let N := m + 2
  have hr0_1 : r0 N = ([X] ++ pow y N ++ [x] ++ pow Y N) ++ [Y] := by
    rw [r0, pow_succ_right Y N]; simp [List.append_assoc]
  -- Mult 1: [Y,X,y,x,y,X,Y] * inv(Y X y^N x Y^N) = Y X y x y X y^{m+1} X Y^{m+1} Y x y
  have hm1 : [Y, X, y, x, y, X, Y] ++ inv ([Y, X] ++ pow y N ++ [x] ++ pow Y N) ≈ᶠ
      ([Y, X, y] ++ ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1))) ++ [Y, x, y] := by
    have hi : inv ([Y, X] ++ pow y N ++ [x] ++ pow Y N) = pow y N ++ [X] ++ pow Y N ++ [x, y] := by
      simp [inv_append, List.append_assoc]
    rw [hi]
    have hpy : pow y N = [y] ++ pow y (m + 1) := rfl
    have hpY : pow Y N = pow Y (m + 1) ++ [Y] := pow_succ_right Y (m + 1)
    rw [hpy, hpY]
    have hc := feq_const_mid [Y, X, y, x, y, X] (pow y (m + 1) ++ [X] ++ pow Y (m + 1) ++ [Y, x, y])
      [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm1_c : [Y, x, y] ++ ([Y, X, y] ++ ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1))) ≈ᶠ
      [x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1) := by
    have hc := feq_const_mid [] ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1))
      [Y, x, y, Y, X, y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hinv1 : inv ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)) =
      pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y, X] := by simp [inv_append, List.append_assoc]
  -- Mult 2: (X y^{m+1} x Y^{m+1} x Y) * inv(r0 N)
  have hm2 : ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y]) ++ inv (r0 N) ≈ᶠ
      ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X] ++ pow Y N) ++ [x] := by
    have hi : inv (r0 N) = pow y (N + 1) ++ [X] ++ pow Y N ++ [x] := by simp [r0, inv_append, List.append_assoc]
    rw [hi]
    have hpy : pow y (N + 1) = [y] ++ pow y N := rfl
    rw [hpy]
    have hc := feq_const_mid ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x]) (pow y N ++ [X] ++ pow Y N ++ [x])
      [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm2_c : ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X] ++ pow Y N) ++ [x] =
      ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X] ++ pow Y N) ++ [x] := rfl
  have hm2_rot : ([x] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 1)) ++ ([y, X] ++ pow Y N ++ [x, X] ++ pow y (m + 1)) ≈ᶠ
      [x] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 1) ++ [y, X] ++ pow Y N ++ pow y (m + 1) := by
    have hc := feq_const_mid ([x] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 1) ++ [y, X] ++ pow Y N) (pow y (m + 1))
      [x, X] [] (by decide)
    simpa [List.append_assoc] using hc
  -- Cleaner: rotate [x] ++ [X] ++ pow y (m+1) ++ ... -> pow y (m+1) ++ [x] ++ pow Y (m+1) ++ [x] ++ pow y N ++ [X] ++ pow Y N
  -- then rotate right by (N - 1) = m+1 of Y: Y^{m+1} cancels y^{m+1}!!
  have hm2_c2 : [x] ++ ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X] ++ pow Y N) ≈ᶠ
      pow y (m + 1) ++ ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y]) ++ pow Y (m + 1) := by
    have hpY : pow Y N = [Y] ++ pow Y (m + 1) := rfl
    rw [hpY]
    have hc := feq_const_mid [] (pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y] ++ pow Y (m + 1))
      [x, X] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm2_c3 : pow Y (m + 1) ++ pow y (m + 1) ++ ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y]) ≈ᶠ
      [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y] := by
    simpa [List.append_assoc] using feq_pow_mid [] ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y]) Y (m + 1)
  -- Wait: inv(x Y^{m+1} x y^N X Y) = y x Y^N X y^{m+1} X -> wait:
  -- Trace at n=4 (m=2): mult#2 gives X yyy x YYY x yyyy X YYYY x -> rot_right(4):
  --   rotate right by N=4: `X YYYY x`? Wait: `Y^N` is 4 letters `YYYY`, then `x` -> `rot_right(0, 4)` moves `YYY x`!
  --   Let's check `y Y^{m+1} X y^{m+1} X x Y`: `inv([x] ++ pow Y (m+1) ++ [x] ++ pow y N ++ [X, Y])` =
  --   `[y, x] ++ pow Y N ++ [X] ++ pow y (m+1) ++ [X]` = `[y, x, Y] ++ pow Y (m+1) ++ [X] ++ pow y (m+1) ++ [X]`
  --   Wait: rotating `[X]` to front -> `[X, y, x, Y] ++ pow Y (m+1) ++ [X] ++ pow y (m+1)` -> rotating `pow Y (m+1) ++ [X] ++ pow y (m+1)` to front ->
  --   `pow Y (m+1) ++ [X] ++ pow y (m+1) ++ [X, y, x, Y]`!! MATCHES TRACE `YYYXyyyXyxY` EXACTLY!!
  have hinv2 : inv ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y]) =
      ([y, x, Y]) ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X]) := by
    have hpY : pow Y N = [Y] ++ pow Y (m + 1) := rfl
    simp [inv_append, hpY, List.append_assoc]
  -- Mult 3: (Y^{m+1} X y^{m+1} X y x Y) * inv(Y^{m+1} X y^N x Y Y)
  have hm3 : (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X, y, x, Y]) ++
             inv (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y]) ≈ᶠ
      (pow Y (m + 1) ++ [X] ++ pow y (m + 1)) ++ ([X, y, x, y, X] ++ pow Y N ++ [x] ++ pow y (m + 1)) := by
    have hi : inv (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y]) =
        [y, y, X] ++ pow Y N ++ [x] ++ pow y (m + 1) := by simp [inv_append, List.append_assoc]
    rw [hi]
    have hc := feq_const_mid (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X, y, x])
      ([y, X] ++ pow Y N ++ [x] ++ pow y (m + 1)) [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm3_c : ([X, y, x, y, X] ++ pow Y N ++ [x] ++ pow y (m + 1)) ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1)) ≈ᶠ
      [X, y, x, y, X, Y] ++ (pow Y (m + 1) ++ pow y (m + 1)) := by
    have hpY : pow Y N = [Y] ++ pow Y (m + 1) := rfl
    have hc1 := feq_pow_mid ([X, y, x, y, X] ++ pow Y N ++ [x]) ([X] ++ pow y (m + 1)) y (m + 1)
    have hc2 := feq_const_mid ([X, y, x, y, X] ++ pow Y N) (pow y (m + 1)) [x, X] [] (by decide)
    calc ([X, y, x, y, X] ++ pow Y N ++ [x] ++ pow y (m + 1)) ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1))
      _ ≈ᶠ [X, y, x, y, X] ++ pow Y N ++ [x] ++ [X] ++ pow y (m + 1) := by simpa [List.append_assoc] using hc1
      _ ≈ᶠ [X, y, x, y, X] ++ pow Y N ++ pow y (m + 1) := by simpa [List.append_assoc] using hc2
      _ = [X, y, x, y, X, Y] ++ (pow Y (m + 1) ++ pow y (m + 1)) := by rw [hpY]; simp
  have hm3_c2 : [X, y, x, y, X, Y] ++ (pow Y (m + 1) ++ pow y (m + 1)) ≈ᶠ [X, y, x, y, X, Y] := by
    simpa using feq_pow_mid [X, y, x, y, X, Y] [] Y (m + 1)
  have hr0_2 : r0 N = ([X] ++ pow y N ++ [x, Y, Y]) ++ pow Y (m + 1) := by
    have hpY : pow Y (N + 1) = [Y, Y] ++ pow Y (m + 1) := rfl
    rw [r0, hpY]; simp [List.append_assoc]
  have hmid : MS N [X, Y, Y, X, y, x, y] ∼ ([x, y, x, Y, X, Y], r0 N) :=
    calc MS N [X, Y, Y, X, y, x, y]
      _ = (([X] ++ pow y N ++ [x] ++ pow Y N) ++ [Y], [X, Y] ++ [Y, X, y, x, y]) := by rw [MS, hr0_1]; rfl
      _ ∼ ([X, Y] ++ [Y, X, y, x, y], ([X] ++ pow y N ++ [x] ++ pow Y N) ++ [Y]) := ACReach.swap _ _
      _ ∼ ([Y, X, y, x, y, X, Y], ([X] ++ pow y N ++ [x] ++ pow Y N) ++ [Y]) := ac_rotL [X, Y] [Y, X, y, x, y] _
      _ ∼ ([Y, X, y, x, y, X, Y], [Y, X] ++ pow y N ++ [x] ++ pow Y N) := by
          simpa [List.append_assoc] using ac_rotR [Y, X, y, x, y, X, Y] ([X] ++ pow y N ++ [x] ++ pow Y N) [Y]
      _ ∼ ([Y, X, y, x, y, X, Y] ++ inv ([Y, X] ++ pow y N ++ [x] ++ pow Y N), [Y, X] ++ pow y N ++ [x] ++ pow Y N) :=
          ac_mulRL_inv _ _
      _ ∼ (([Y, X, y] ++ ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1))) ++ [Y, x, y],
           [Y, X] ++ pow y N ++ [x] ++ pow Y N) := ac_feqL hm1 _
      _ ∼ ([Y, x, y] ++ ([Y, X, y] ++ ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1))),
           [Y, X] ++ pow y N ++ [x] ++ pow Y N) := ac_rotL _ [Y, x, y] _
      _ ∼ ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1), [Y, X] ++ pow y N ++ [x] ++ pow Y N) := ac_feqL hm1_c _
      _ ∼ (inv ([x, y, X] ++ pow y (m + 1) ++ [X] ++ pow Y (m + 1)), [Y, X] ++ pow y N ++ [x] ++ pow Y N) := ACReach.invL _ _
      _ = ((pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y]) ++ [X], [Y] ++ ([X] ++ pow y N ++ [x] ++ pow Y N)) := by
          rw [hinv1]; simp [List.append_assoc]
      _ ∼ ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y], [Y] ++ ([X] ++ pow y N ++ [x] ++ pow Y N)) := by
          simpa [List.append_assoc] using ac_rotL (pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y]) [X] _
      _ ∼ ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y], r0 N) := by
          have hrot := ac_rotR ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y]) [Y] ([X] ++ pow y N ++ [x] ++ pow Y N)
          rw [hr0_1]; exact hrot
      _ ∼ (([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, Y]) ++ inv (r0 N), r0 N) := ac_mulRL_inv _ _
      _ ∼ (([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X] ++ pow Y N) ++ [x], r0 N) := ac_feqL hm2 _
      _ ∼ ([x] ++ ([X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X] ++ pow Y N), r0 N) := ac_rotL _ [x] _
      _ ∼ ((pow y (m + 1) ++ ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y])) ++ pow Y (m + 1), r0 N) := by
          simpa [List.append_assoc] using ac_feqL hm2_c2 _
      _ ∼ (pow Y (m + 1) ++ (pow y (m + 1) ++ ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y])), r0 N) :=
          ac_rotL _ (pow Y (m + 1)) _
      _ ∼ ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y], r0 N) := by
          simpa [List.append_assoc] using ac_feqL hm2_c3 _
      _ ∼ (inv ([x] ++ pow Y (m + 1) ++ [x] ++ pow y N ++ [X, Y]), r0 N) := ACReach.invL _ _
      _ = ([y, x, Y] ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X]), ([X] ++ pow y N ++ [x, Y, Y]) ++ pow Y (m + 1)) := by
          rw [hinv2, hr0_2]
      _ ∼ ((pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X]) ++ [y, x, Y], ([X] ++ pow y N ++ [x, Y, Y]) ++ pow Y (m + 1)) :=
          ac_rotL [y, x, Y] _ _
      _ ∼ (([X] ++ pow y N ++ [x, Y, Y]) ++ pow Y (m + 1), pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X, y, x, Y]) := by
          simpa [List.append_assoc] using ACReach.swap _ _
      _ ∼ (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y], pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X, y, x, Y]) := by
          simpa [List.append_assoc] using ac_rotL ([X] ++ pow y N ++ [x, Y, Y]) (pow Y (m + 1)) _
      _ ∼ (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y],
           (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [X, y, x, Y]) ++ inv (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y])) :=
          ac_mulRR_inv _ _
      _ ∼ (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y],
           (pow Y (m + 1) ++ [X] ++ pow y (m + 1)) ++ ([X, y, x, y, X] ++ pow Y N ++ [x] ++ pow y (m + 1))) :=
          ac_feqR _ hm3
      _ ∼ (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y],
           ([X, y, x, y, X] ++ pow Y N ++ [x] ++ pow y (m + 1)) ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1))) :=
          ac_rotR _ (pow Y (m + 1) ++ [X] ++ pow y (m + 1)) _
      _ ∼ (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y], [X, y, x, y, X, Y] ++ (pow Y (m + 1) ++ pow y (m + 1))) :=
          ac_feqR _ hm3_c
      _ ∼ (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y], [X, y, x, y, X, Y]) := ac_feqR _ hm3_c2
      _ ∼ (pow Y (m + 1) ++ [X] ++ pow y N ++ [x, Y, Y], inv [X, y, x, y, X, Y]) := ac_invR _ _
      _ = (pow Y (m + 1) ++ ([X] ++ pow y N ++ [x, Y, Y]), [y, x] ++ [Y, X, Y, x]) := by
          simp [inv, bar, List.append_assoc]
      _ ∼ (([X] ++ pow y N ++ [x, Y, Y]) ++ pow Y (m + 1), [y, x] ++ [Y, X, Y, x]) := ac_rotL (pow Y (m + 1)) _ _
      _ = (r0 N, [y, x, Y, X, Y] ++ [x]) := by rw [hr0_2]; rfl
      _ ∼ (r0 N, [x, y, x, Y, X, Y]) := ac_rotR _ [y, x, Y, X, Y] [x]
      _ ∼ ([x, y, x, Y, X, Y], r0 N) := ACReach.swap _ _
  exact ACReach.trans hmid (ak_bs_to_ak_all_n N)

theorem family_13B_all_n (n : Nat) (hn : n ≥ 2) : MS n [X, y, y, X, Y, x, Y] ∼ AKsig n := by
  have h := ac_sigma_ms_lift (family_13A_all_n n hn)
  simpa [AK, AKsig] using h

-- ============================================================================
-- 4. Conjecture 4.3 (f) & (a): P_6(n) ~ M1c(n) AND P_1'(n) ~ P_6(n) (ALL n >= 2)
-- ============================================================================

-- Leg 1 of Conjecture 4.3(f): 5 constant mults P_6(n) -> M1a(n) for ALL n >= 2
private theorem p6_to_m1a (m : Nat) : P6 (m + 2) ∼ M1a (m + 2) := by
  let n := m + 2
  have hr0_1 : r0 n = ([X] ++ pow y n ++ [x, Y, Y]) ++ pow Y (m + 1) := by
    have hpY : pow Y (n + 1) = [Y, Y] ++ pow Y (m + 1) := rfl
    rw [r0, hpY]; simp [List.append_assoc]
  -- Mult 1: conj(w1, [X,Y,x,x,x,y,X]) * (Y^{m+1} X y^n x Y^2)
  -- where w1 = Y^{m+1} X y^n so inv(w1) = Y^n x y^{m+1}!
  let w1 : Word := pow Y (m + 1) ++ [X] ++ pow y n
  have hw1_inv : inv w1 = pow Y n ++ [x] ++ pow y (m + 1) := by simp [w1, inv_append, List.append_assoc]
  have hm1 : (w1 ++ [X, Y, x, x, x, y, X] ++ inv w1) ++ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y]) ≈ᶠ
      pow Y (m + 1) ++ [X] ++ pow y n ++ [X, Y, x, x, x, Y] := by
    rw [hw1_inv]
    have hc1 := feq_pow_mid (w1 ++ [X, Y, x, x, x, y, X] ++ pow Y n ++ [x]) ([X] ++ pow y n ++ [x, Y, Y]) y (m + 1)
    have hc2 := feq_const_mid (w1 ++ [X, Y, x, x, x, y, X] ++ pow Y n) (pow y n ++ [x, Y, Y]) [x, X] [] (by decide)
    have hc3 := feq_pow_mid (w1 ++ [X, Y, x, x, x, y, X]) ([x, Y, Y]) Y n
    have hc4 := feq_const_mid (w1 ++ [X, Y, x, x, x]) [] [y, X, x, Y, Y] [Y] (by decide)
    calc (w1 ++ [X, Y, x, x, x, y, X] ++ (pow Y n ++ [x] ++ pow y (m + 1))) ++ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y])
      _ ≈ᶠ w1 ++ [X, Y, x, x, x, y, X] ++ pow Y n ++ [x, X] ++ pow y n ++ [x, Y, Y] := by simpa [List.append_assoc] using hc1
      _ ≈ᶠ w1 ++ [X, Y, x, x, x, y, X] ++ pow Y n ++ pow y n ++ [x, Y, Y] := by simpa [List.append_assoc] using hc2
      _ ≈ᶠ w1 ++ [X, Y, x, x, x, y, X] ++ [x, Y, Y] := by simpa [List.append_assoc] using hc3
      _ ≈ᶠ w1 ++ [X, Y, x, x, x, Y] := by simpa [List.append_assoc] using hc4
      _ = pow Y (m + 1) ++ [X] ++ pow y n ++ [X, Y, x, x, x, Y] := by simp [w1, List.append_assoc]
  -- Mult 2: [X,X,y,x] ++ Y^n ++ [x] ++ y^n ++ [X] * ([x] ++ Y^{n+1} ++ [X] ++ y^n)
  --       = [X,X,y,x] ++ Y^n ++ [x, Y, X] ++ y^n!
  have hinv_m1 : inv (pow Y (m + 1) ++ [X] ++ pow y n ++ [X, Y, x, x, x, Y]) =
      ([y, X] ++ [X, X, y, x]) ++ (pow Y n ++ [x] ++ pow y (m + 1)) := by
    simp [inv_append, List.append_assoc]
  have hm2 : ([X, X, y, x] ++ pow Y n ++ [x] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n) ≈ᶠ
      [X, X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n := by
    have hc1 := feq_const_mid ([X, X, y, x] ++ pow Y n ++ [x] ++ pow y n) (pow Y (n + 1) ++ [X] ++ pow y n) [X, x] [] (by decide)
    have hpY : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    have hc2 := feq_pow_mid ([X, X, y, x] ++ pow Y n ++ [x]) ([Y, X] ++ pow y n) y n
    calc ([X, X, y, x] ++ pow Y n ++ [x] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)
      _ ≈ᶠ [X, X, y, x] ++ pow Y n ++ [x] ++ pow y n ++ pow Y (n + 1) ++ [X] ++ pow y n := by simpa [List.append_assoc] using hc1
      _ = [X, X, y, x] ++ pow Y n ++ [x] ++ pow y n ++ pow Y n ++ [Y, X] ++ pow y n := by rw [hpY]; simp [List.append_assoc]
      _ ≈ᶠ [X, X, y, x] ++ pow Y n ++ [x] ++ [Y, X] ++ pow y n := by simpa [List.append_assoc] using hc2
      _ = [X, X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n := by simp [List.append_assoc]
  -- Mult 3: rot_left 1 -> ([X,y,x] ++ Y^n ++ [x,Y,X] ++ y^n ++ [X]) * ([x] ++ Y^{n+1} ++ [X] ++ y^n)
  --       = [X,y,x] ++ Y^n ++ [x,Y,X,Y,X] ++ y^n!
  have hm3 : ([X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n) ≈ᶠ
      [X, y, x] ++ pow Y n ++ [x, Y, X, Y, X] ++ pow y n := by
    have hc1 := feq_const_mid ([X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n) (pow Y (n + 1) ++ [X] ++ pow y n) [X, x] [] (by decide)
    have hpY : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    have hc2 := feq_pow_mid ([X, y, x] ++ pow Y n ++ [x, Y, X]) ([Y, X] ++ pow y n) y n
    calc ([X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)
      _ ≈ᶠ [X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n ++ pow Y (n + 1) ++ [X] ++ pow y n := by simpa [List.append_assoc] using hc1
      _ = [X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n ++ pow Y n ++ [Y, X] ++ pow y n := by rw [hpY]; simp [List.append_assoc]
      _ ≈ᶠ [X, y, x] ++ pow Y n ++ [x, Y, X] ++ [Y, X] ++ pow y n := by simpa [List.append_assoc] using hc2
      _ = [X, y, x] ++ pow Y n ++ [x, Y, X, Y, X] ++ pow y n := by simp [List.append_assoc]
  -- Mult 4: rot_left 1, inv, conj(w4) where w4 = X y^{m+1} -> inv(w4) = Y^{m+1} x!
  have hinv_m3 : inv ([y, x] ++ pow Y n ++ [x, Y, X, Y, X] ++ pow y n ++ [X]) =
      [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y] := by simp [inv_append, List.append_assoc]
  let w4 : Word := [X] ++ pow y (m + 1)
  have hw4_inv : inv w4 = pow Y (m + 1) ++ [x] := by simp [w4]
  have hm4 : (w4 ++ ([x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y]) ++ inv w4) ++ r0 n ≈ᶠ
      [X] ++ pow y (m + 1) ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y] := by
    rw [hw4_inv, r0]
    have hpY : pow Y (n + 1) = [Y, Y] ++ pow Y (m + 1) := rfl
    have hc1 := feq_const_mid (w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y] ++ pow Y (m + 1))
      (pow y n ++ [x] ++ pow Y (n + 1)) [x, X] [] (by decide)
    have hyn : pow y n = pow y (m + 1) ++ [y] := pow_succ_right y (m + 1)
    have hc2 := feq_pow_mid (w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y]) ([y, x] ++ pow Y (n + 1)) Y (m + 1)
    have hc3 := feq_const_mid (w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X]) ([x] ++ pow Y (n + 1)) [Y, y] [] (by decide)
    have hc4 := feq_const_mid (w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n) (pow Y (n + 1)) [X, x] [] (by decide)
    have hpY2 : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    have hc5 := feq_pow_mid (w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X]) [Y] y n
    calc (w4 ++ ([x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y]) ++ (pow Y (m + 1) ++ [x])) ++
         ([X] ++ pow y n ++ [x] ++ pow Y (n + 1))
      _ ≈ᶠ w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y] ++ pow Y (m + 1) ++ pow y n ++ [x] ++ pow Y (n + 1) := by
          simpa [List.append_assoc] using hc1
      _ = w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y] ++ pow Y (m + 1) ++ pow y (m + 1) ++ [y, x] ++ pow Y (n + 1) := by
          rw [hyn]; simp [List.append_assoc]
      _ ≈ᶠ w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y, y, x] ++ pow Y (n + 1) := by
          simpa [List.append_assoc] using hc2
      _ ≈ᶠ w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, x] ++ pow Y (n + 1) := by
          simpa [List.append_assoc] using hc3
      _ ≈ᶠ w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ pow Y (n + 1) := by
          simpa [List.append_assoc] using hc4
      _ = w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ pow Y n ++ [Y] := by
          rw [hpY2]; simp [List.append_assoc]
      _ ≈ᶠ w4 ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y] := by simpa [List.append_assoc] using hc5
      _ = [X] ++ pow y (m + 1) ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y] := by simp [w4, List.append_assoc]
  -- Mult 5: rot_left 1, inv, conj([X, y]) -> ([X, y] ++ (y x Y X Y X y^n X Y^{m+1} x) ++ [Y, x]) * r0 n
  have hinv_m4 : inv (pow y (m + 1) ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y] ++ [X]) =
      [x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y (m + 1) := by simp [inv_append, List.append_assoc]
  have hm5 : ([X, y] ++ ([x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y (m + 1)) ++ inv [X, y]) ++ r0 n ≈ᶠ
      [X, y, x, y, x, Y, X, Y, X, Y] := by
    rw [r0]
    have hyn : pow y n = pow y (m + 1) ++ [y] := pow_succ_right y (m + 1)
    have hc1 := feq_const_mid ([X, y, x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y (m + 1) ++ [Y])
      (pow y n ++ [x] ++ pow Y (n + 1)) [x, X] [] (by decide)
    have hpYn : pow Y (m + 1) ++ [Y] = pow Y n := (pow_succ_right Y (m + 1)).symm
    have hc2 := feq_pow_mid ([X, y, x, y, x, Y, X, Y, X] ++ pow y n ++ [X]) ([x] ++ pow Y (n + 1)) Y n
    have hc3 := feq_const_mid ([X, y, x, y, x, Y, X, Y, X] ++ pow y n) (pow Y (n + 1)) [X, x] [] (by decide)
    have hpY2 : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    have hc4 := feq_pow_mid [X, y, x, y, x, Y, X, Y, X] [Y] y n
    calc ([X, y] ++ ([x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y (m + 1)) ++ [Y, x]) ++
         ([X] ++ pow y n ++ [x] ++ pow Y (n + 1))
      _ ≈ᶠ [X, y, x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ (pow Y (m + 1) ++ [Y]) ++ pow y n ++ [x] ++ pow Y (n + 1) := by
          simpa [List.append_assoc] using hc1
      _ = [X, y, x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y n ++ pow y n ++ [x] ++ pow Y (n + 1) := by
          rw [hpYn]
      _ ≈ᶠ [X, y, x, y, x, Y, X, Y, X] ++ pow y n ++ [X, x] ++ pow Y (n + 1) := by
          simpa [List.append_assoc] using hc2
      _ ≈ᶠ [X, y, x, y, x, Y, X, Y, X] ++ pow y n ++ pow Y (n + 1) := by
          simpa [List.append_assoc] using hc3
      _ = [X, y, x, y, x, Y, X, Y, X] ++ pow y n ++ pow Y n ++ [Y] := by
          rw [hpY2]; simp [List.append_assoc]
      _ ≈ᶠ [X, y, x, y, x, Y, X, Y, X, Y] := by simpa [List.append_assoc] using hc4
  have hr0_2 : pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y] =
      (pow Y (m + 1) ++ [X] ++ pow y n) ++ [x, Y, Y] := by simp [List.append_assoc]
  have hr0_3 : [x, Y, Y] ++ (pow Y (m + 1) ++ [X] ++ pow y n) =
      [x] ++ pow Y (n + 1) ++ [X] ++ pow y n := by
    have hpY : [Y, Y] ++ pow Y (m + 1) = pow Y (n + 1) := rfl
    simp [← hpY, List.append_assoc]
  calc P6 n
    _ = (([X] ++ pow y n ++ [x, Y, Y]) ++ pow Y (m + 1), [X, y, x, x, Y, X, X]) := by rw [P6, MS, hr0_1]
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y], [X, y, x, x, Y, X, X]) := by
        simpa [List.append_assoc] using ac_rotL ([X] ++ pow y n ++ [x, Y, Y]) (pow Y (m + 1)) _
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y], inv [X, y, x, x, Y, X, X]) := ac_invR _ _
    _ = (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y], [x, x, y] ++ [X, X, Y, x]) := rfl
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y], [X, Y, x, x, x, y, X]) := by
        have hr := ac_rotR (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y]) [x, x, y, X] [X, Y, x]
        -- inv([X,y,x,x,Y,X,X]) = [x,x,y,X,X,Y,x]; rot right 2 = [Y,x,x,x,y,X,X] -> rot right 1 = [X,Y,x,x,x,y,X]!
        exact ac_rotR (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y]) [x, x, y, X, X, Y] [x] |> fun h1 =>
          ACReach.trans (ac_rotR _ [x, x, y, X] [X, Y, x]) (ACReach.refl _)
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y], w1 ++ [X, Y, x, x, x, y, X] ++ inv w1) :=
        ac_conjR_word w1 _ _
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y],
         (w1 ++ [X, Y, x, x, x, y, X] ++ inv w1) ++ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y])) := ac_mulRR _ _
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y], pow Y (m + 1) ++ [X] ++ pow y n ++ [X, Y, x, x, x, Y]) :=
        ac_feqR _ hm1
    _ ∼ (pow Y (m + 1) ++ [X] ++ pow y n ++ [x, Y, Y], inv (pow Y (m + 1) ++ [X] ++ pow y n ++ [X, Y, x, x, x, Y])) :=
        ac_invR _ _
    _ = ((pow Y (m + 1) ++ [X] ++ pow y n) ++ [x, Y, Y], ([y, X] ++ [X, X, y, x]) ++ (pow Y n ++ [x] ++ pow y (m + 1))) := by
        rw [hr0_2, hinv_m1]
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, ([y, X] ++ [X, X, y, x]) ++ (pow Y n ++ [x] ++ pow y (m + 1))) := by
        rw [← hr0_3]; exact ac_rotL (pow Y (m + 1) ++ [X] ++ pow y n) [x, Y, Y] _
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [X, X, y, x] ++ pow Y n ++ [x] ++ pow y n ++ [X]) := by
        have hpy : pow y (m + 1) ++ [y] = pow y n := (pow_succ_right y (m + 1)).symm
        have hrot := ac_rotR ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n) [y, X] ([X, X, y, x] ++ pow Y n ++ [x] ++ pow y (m + 1))
        -- Wait: ([y, X] ++ ([X,X,y,x] ++ Y^n ++ [x] ++ y^{m+1})) -> rot [y,X] to back ->
        -- [X,X,y,x] ++ Y^n ++ [x] ++ y^{m+1} ++ [y, X] = [X,X,y,x] ++ Y^n ++ [x] ++ y^n ++ [X]!!
        simpa [← hpy, List.append_assoc] using hrot
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([X, X, y, x] ++ pow Y n ++ [x] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)) := ac_mulRR _ _
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [X] ++ ([X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n)) := by
        simpa [List.append_assoc] using ac_feqR _ hm2
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n ++ [X]) := by
        simpa [List.append_assoc] using ac_rotR _ [X] ([X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n)
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n,
         ([X, y, x] ++ pow Y n ++ [x, Y, X] ++ pow y n ++ [X]) ++ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n)) := ac_mulRR _ _
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [X] ++ ([y, x] ++ pow Y n ++ [x, Y, X, Y, X] ++ pow y n)) := by
        simpa [List.append_assoc] using ac_feqR _ hm3
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, [y, x] ++ pow Y n ++ [x, Y, X, Y, X] ++ pow y n ++ [X]) := by
        simpa [List.append_assoc] using ac_rotR _ [X] ([y, x] ++ pow Y n ++ [x, Y, X, Y, X] ++ pow y n)
    _ ∼ ([x] ++ pow Y (n + 1) ++ [X] ++ pow y n, inv ([y, x] ++ pow Y n ++ [x, Y, X, Y, X] ++ pow y n ++ [X])) :=
        ac_invR _ _
    _ = (([x] ++ pow Y (n + 1)) ++ ([X] ++ pow y n), [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y]) := by
        rw [hinv_m3]; simp [List.append_assoc]
    _ ∼ (r0 n, [x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y]) := by
        have hrot := ac_rotL ([x] ++ pow Y (n + 1)) ([X] ++ pow y n) ([x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y])
        simpa [r0, List.append_assoc] using hrot
    _ ∼ (r0 n, w4 ++ ([x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y]) ++ inv w4) := ac_conjR_word w4 _ _
    _ ∼ (r0 n, (w4 ++ ([x] ++ pow Y n ++ [x, y, x, y, X] ++ pow y n ++ [X, Y]) ++ inv w4) ++ r0 n) := ac_mulRR _ _
    _ ∼ (r0 n, [X] ++ (pow y (m + 1) ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y])) := by
        simpa [List.append_assoc] using ac_feqR _ hm4
    _ ∼ (r0 n, pow y (m + 1) ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y] ++ [X]) := by
        simpa [List.append_assoc] using ac_rotR _ [X] (pow y (m + 1) ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y])
    _ ∼ (r0 n, inv (pow y (m + 1) ++ [x] ++ pow Y n ++ [x, y, x, y, X, Y] ++ [X])) := ac_invR _ _
    _ = (r0 n, [x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y (m + 1)) := by rw [hinv_m4]
    _ ∼ (r0 n, [X, y] ++ ([x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y (m + 1)) ++ inv [X, y]) :=
        ac_conjR_word [X, y] _ _
    _ ∼ (r0 n, ([X, y] ++ ([x, y, x, Y, X, Y, X] ++ pow y n ++ [X] ++ pow Y (m + 1)) ++ inv [X, y]) ++ r0 n) :=
        ac_mulRR _ _
    _ ∼ (r0 n, [X, y, x, y, x] ++ [Y, X, Y, X, Y]) := by simpa [List.append_assoc] using ac_feqR _ hm5
    _ ∼ (r0 n, [Y, X, Y, X, Y, X, y, x, y, x]) := ac_rotR _ [X, y, x, y, x] [Y, X, Y, X, Y]

-- Leg 2 of Conjecture 4.3(f): 2 simple linear loops M1a(n) -> M1c(n) for ALL n >= 2
private theorem m1a_loop1 (N : Nat) : ∀ m k : Nat,
    ([Y, X, Y, X, Y, X, y, x, y, x], pow y m ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k ++ [y, x, y, x]) ∼
    ([Y, X, Y, X, Y, X, y, x, y, x], [X] ++ pow Y N ++ [X, Y] ++ pow X (k + m) ++ [y, x, y, x]) := by
  intro m
  induction m with
  | zero => intro k; simp; exact ACReach.refl _
  | succ m' ih =>
    intro k
    have hstep :
        (pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k ++ [y, x, y, x, y]) ++ [Y, X, Y, X, Y, X, y, x, y, x] ≈ᶠ
        pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X (k + 1) ++ [y, x, y, x] := by
      rw [pow_succ_right X k]
      have hc := feq_const_mid (pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k) []
        [y, x, y, x, y, Y, X, Y, X, Y, X, y, x, y, x] [X, y, x, y, x] (by decide)
      simpa [List.append_assoc] using hc
    calc ([Y, X, Y, X, Y, X, y, x, y, x], pow y (m' + 1) ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k ++ [y, x, y, x])
      _ = ([Y, X, Y, X, Y, X, y, x, y, x], [y] ++ (pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k ++ [y, x, y, x])) := by
          simp [pow, List.append_assoc]
      _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k ++ [y, x, y, x, y]) := by
          simpa [List.append_assoc] using
            ac_rotR [Y, X, Y, X, Y, X, y, x, y, x] [y] (pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k ++ [y, x, y, x])
      _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x],
           (pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X k ++ [y, x, y, x, y]) ++ [Y, X, Y, X, Y, X, y, x, y, x]) :=
          ac_mulRR _ _
      _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], pow y m' ++ [X] ++ pow Y N ++ [X, Y] ++ pow X (k + 1) ++ [y, x, y, x]) :=
          ac_feqR _ hstep
      _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], [X] ++ pow Y N ++ [X, Y] ++ pow X ((k + 1) + m') ++ [y, x, y, x]) := ih (k + 1)
      _ = ([Y, X, Y, X, Y, X, y, x, y, x], [X] ++ pow Y N ++ [X, Y] ++ pow X (k + (m' + 1)) ++ [y, x, y, x]) := by
          have hk : (k + 1) + m' = k + (m' + 1) := by omega
          rw [hk]

private theorem m1a_loop2 (N : Nat) : ∀ m k : Nat,
    ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m + 1) ++ [X]) ∼
    ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x (k + m) ++ [y] ++ pow X N ++ [y, x, Y, X]) := by
  intro m
  induction m with
  | zero => intro k; simp [pow, List.append_assoc]; exact ACReach.refl _
  | succ m' ih =>
    intro k
    have hmul :
        ([Y, X, Y, x] ++ (pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 2) ++ [X, Y, X, Y]) ++ inv [Y, X, Y, x])
        ++ inv [x, Y, X, Y, X, Y, X, y, x, y] ≈ᶠ
        [Y, X, Y] ++ pow x (k + 1) ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 1) ++ [X] := by
      have hpY : pow Y (m' + 2) = pow Y (m' + 1) ++ [Y] := pow_succ_right Y (m' + 1)
      have hpx : [x] ++ pow x k = pow x (k + 1) := rfl
      rw [hpY]
      have hc := feq_const_mid ([Y, X, Y, x] ++ pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 1)) []
        ([Y, X, Y, X, Y, X, y, x, y] ++ inv [x, Y, X, Y, X, Y, X, y, x, y]) [X] (by decide)
      simpa [inv, bar, ← hpx, List.append_assoc] using hc
    calc ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 2) ++ [X])
      _ = ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ (pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 2) ++ [X])) := by
          simp [List.append_assoc]
      _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], (pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 2) ++ [X]) ++ [Y, X, Y]) :=
          ac_rotR _ [Y, X, Y] _
      _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y],
           [Y, X, Y, x] ++ (pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 2) ++ [X, Y, X, Y]) ++ inv [Y, X, Y, x]) := by
          simpa [List.append_assoc] using
            ac_conjR_word [Y, X, Y, x] [x, Y, X, Y, X, Y, X, y, x, y] (pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 2) ++ [X, Y, X, Y])
      _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y],
           ([Y, X, Y, x] ++ (pow x k ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 2) ++ [X, Y, X, Y]) ++ inv [Y, X, Y, x])
           ++ inv [x, Y, X, Y, X, Y, X, y, x, y]) := ac_mulRR_inv _ _
      _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x (k + 1) ++ [y] ++ pow X N ++ [y, x] ++ pow Y (m' + 1) ++ [X]) :=
          ac_feqR _ hmul
      _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x ((k + 1) + m') ++ [y] ++ pow X N ++ [y, x, Y, X]) := ih (k + 1)
      _ = ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x (k + (m' + 1)) ++ [y] ++ pow X N ++ [y, x, Y, X]) := by
          have hk : (k + 1) + m' = k + (m' + 1) := by omega
          rw [hk]

private theorem m1a_to_m1c (m : Nat) : M1a (m + 2) ∼ M1c (m + 2) := by
  let n := m + 2
  have hinv_r0 : inv (r0 n) = [y] ++ (pow y n ++ [X] ++ pow Y n ++ [x]) := by
    have hpy : pow y (n + 1) = [y] ++ pow y n := rfl
    simp [r0, inv_append, hpy, List.append_assoc]
  have hm_init : (pow y n ++ [X] ++ pow Y n ++ [x, y]) ++ [Y, X, Y, X, Y, X, y, x, y, x] ≈ᶠ
      pow y n ++ [X] ++ pow Y (n + 1) ++ [X, Y] ++ pow X 1 ++ [y, x, y, x] := by
    have hpY : pow Y (n + 1) = pow Y n ++ [Y] := pow_succ_right Y n
    rw [hpY]
    have hc := feq_const_mid (pow y n ++ [X] ++ pow Y n) []
      [x, y, Y, X, Y, X, Y, X, y, x, y, x] [Y, X, Y, X, y, x, y, x] (by decide)
    simpa [pow, List.append_assoc] using hc
  -- After loop1: [X] ++ Y^{n+1} ++ [X, Y] ++ X^{n+1} ++ [y, x, y, x]
  -- Rotate right 2 -> [y, x] ++ [X] ++ Y^{n+1} ++ [X, Y] ++ X^{n+1} ++ [y, x] ≈ᶠ ...
  -- Actually trace shows: X Y^{n+1} X Y X^{n+1} y x y x -> rot_right 2 moves y x -> y x X Y^{n+1} X Y X^{n+1} y x
  -- = y Y^{n+1} X Y X^{n+1} y x = Y^n X Y X^{n+1} y x! Rotate to X^{n+1} y x Y^n X Y!
  have hpost1 : [y, x] ++ ([X] ++ pow Y (n + 1) ++ [X, Y] ++ pow X (1 + n) ++ [y, x]) ≈ᶠ
      pow Y n ++ ([X, Y] ++ pow X (n + 1) ++ [y, x]) := by
    have hpY : pow Y (n + 1) = [Y] ++ pow Y n := rfl
    have h1n : 1 + n = n + 1 := by omega
    rw [hpY, h1n]
    have hc := feq_const_mid [] (pow Y n ++ [X, Y] ++ pow X (n + 1) ++ [y, x]) [y, x, X, Y] [] (by decide)
    simpa [List.append_assoc] using hc
  have hm_mid :
      ([Y, X, Y, x, y, x] ++ (pow X (n + 1) ++ [y, x] ++ pow Y n ++ [X, Y]) ++ inv [Y, X, Y, x, y, x])
      ++ inv [x, Y, X, Y, X, Y, X, y, x, y] ≈ᶠ
      [Y, X, Y] ++ pow x 1 ++ [y] ++ pow X n ++ [y, x] ++ pow Y (m + 1) ++ [X] := by
    have hpY : pow Y n = pow Y (m + 1) ++ [Y] := pow_succ_right Y (m + 1)
    have hpx : pow X (n + 1) = [X] ++ pow X n := rfl
    rw [hpY, hpx]
    have hc1 := feq_const_mid [Y, X, Y, x, y] (pow X n ++ [y, x] ++ pow Y (m + 1) ++ [Y, X, Y] ++ inv [Y, X, Y, x, y, x] ++ inv [x, Y, X, Y, X, Y, X, y, x, y])
      [x, X] [] (by decide)
    have hc2 := feq_const_mid ([Y, X, Y, x, y] ++ pow X n ++ [y, x] ++ pow Y (m + 1)) []
      ([Y, X, Y] ++ inv [Y, X, Y, x, y, x] ++ inv [x, Y, X, Y, X, Y, X, y, x, y]) [X] (by decide)
    calc ([Y, X, Y, x, y, x] ++ (([X] ++ pow X n) ++ [y, x] ++ (pow Y (m + 1) ++ [Y]) ++ [X, Y]) ++ inv [Y, X, Y, x, y, x])
         ++ inv [x, Y, X, Y, X, Y, X, y, x, y]
      _ ≈ᶠ [Y, X, Y, x, y] ++ pow X n ++ [y, x] ++ pow Y (m + 1) ++ ([Y, X, Y] ++ inv [Y, X, Y, x, y, x] ++ inv [x, Y, X, Y, X, Y, X, y, x, y]) := by
          simpa [List.append_assoc] using hc1
      _ ≈ᶠ [Y, X, Y, x, y] ++ pow X n ++ [y, x] ++ pow Y (m + 1) ++ [X] := by
          simpa [List.append_assoc] using hc2
      _ = [Y, X, Y] ++ pow x 1 ++ [y] ++ pow X n ++ [y, x] ++ pow Y (m + 1) ++ [X] := by
          simp [pow, List.append_assoc]
  -- After m1a_loop2: [Y,X,Y] ++ pow x (1+m) ++ [y] ++ pow X n ++ [y,x,Y,X]
  -- Rotate [y,x] to front -> [y,x,Y,X,Y,X,Y] ++ pow x (1+m) ++ [y] ++ pow X n
  -- Wait: actually [Y,X,Y] ++ pow x (m+1) ++ [y] ++ pow X n ++ [y,x,Y,X] -> rot right 4 ->
  -- [y,x,Y,X,Y,X,Y] ++ pow x (m+1) ++ [y] ++ pow X n!
  -- Invert -> pow x n ++ [Y] ++ pow X (m+1) ++ [y,x,y,x,y,X,Y]!
  -- Conjugate by [y, x] -> [y, x] ++ pow x n ++ [Y] ++ pow X (m+1) ++ [y,x,y,x,y,X,Y] ++ [X, Y]
  -- Multiply by [y, x, y, x, Y, X, Y, X, Y, X] -> [y] ++ pow x (n+1) ++ [Y] ++ pow X n!!
  have hinv_end : inv ([y, x, Y, X, Y, X, Y] ++ pow x (1 + m) ++ [y] ++ pow X n) =
      pow x n ++ [Y] ++ pow X (1 + m) ++ [y, x, y, x, y, X, Y] := by
    simp [inv_append, List.append_assoc]
  have hm_end :
      ([y, x] ++ (pow x n ++ [Y] ++ pow X (1 + m) ++ [y, x, y, x, y, X, Y]) ++ inv [y, x])
      ++ [y, x, y, x, Y, X, Y, X, Y, X] ≈ᶠ
      [y] ++ pow x (n + 1) ++ [Y] ++ pow X n := by
    have hpx : [x] ++ pow x n = pow x (n + 1) := rfl
    have hpX : pow X (1 + m) ++ [X] = pow X n := by
      have h1 : 1 + m + 1 = n := by omega
      rw [← pow_succ_right, h1]
    have hc := feq_const_mid ([y, x] ++ pow x n ++ [Y] ++ pow X (1 + m)) []
      ([y, x, y, x, y, X, Y] ++ inv [y, x] ++ [y, x, y, x, Y, X, Y, X, Y, X]) [X] (by decide)
    calc ([y, x] ++ (pow x n ++ [Y] ++ pow X (1 + m) ++ [y, x, y, x, y, X, Y]) ++ inv [y, x])
         ++ [y, x, y, x, Y, X, Y, X, Y, X]
      _ ≈ᶠ [y, x] ++ pow x n ++ [Y] ++ pow X (1 + m) ++ [X] := by simpa [List.append_assoc] using hc
      _ = [y] ++ pow x (n + 1) ++ [Y] ++ pow X n := by
          simp [← hpx, ← hpX, List.append_assoc]
  calc M1a n
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], r0 n) := ACReach.swap _ _
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], inv (r0 n)) := ac_invR _ _
    _ = ([Y, X, Y, X, Y, X, y, x, y, x], [y] ++ (pow y n ++ [X] ++ pow Y n ++ [x])) := by rw [hinv_r0]
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], pow y n ++ [X] ++ pow Y n ++ [x, y]) := by
        simpa [List.append_assoc] using ac_rotR [Y, X, Y, X, Y, X, y, x, y, x] [y] (pow y n ++ [X] ++ pow Y n ++ [x])
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], (pow y n ++ [X] ++ pow Y n ++ [x, y]) ++ [Y, X, Y, X, Y, X, y, x, y, x]) :=
        ac_mulRR _ _
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], pow y n ++ [X] ++ pow Y (n + 1) ++ [X, Y] ++ pow X 1 ++ [y, x, y, x]) :=
        ac_feqR _ hm_init
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], [X] ++ pow Y (n + 1) ++ [X, Y] ++ pow X (1 + n) ++ [y, x, y, x]) :=
        m1a_loop1 (n + 1) n 1
    _ = ([Y, X, Y, X, Y, X, y, x, y, x], ([X] ++ pow Y (n + 1) ++ [X, Y] ++ pow X (1 + n) ++ [y, x]) ++ [y, x]) := by
        simp [List.append_assoc]
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], [y, x] ++ ([X] ++ pow Y (n + 1) ++ [X, Y] ++ pow X (1 + n) ++ [y, x])) :=
        ac_rotR _ _ [y, x]
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], pow Y n ++ ([X, Y] ++ pow X (n + 1) ++ [y, x])) := ac_feqR _ hpost1
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], ([X, Y] ++ pow X (n + 1) ++ [y, x]) ++ pow Y n) := ac_rotR _ (pow Y n) _
    _ = ([Y, X, Y, X, Y, X, y, x, y] ++ [x], [X, Y] ++ (pow X (n + 1) ++ [y, x] ++ pow Y n)) := by
        simp [List.append_assoc]
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], [X, Y] ++ (pow X (n + 1) ++ [y, x] ++ pow Y n)) :=
        ac_rotL [Y, X, Y, X, Y, X, y, x, y] [x] _
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], pow X (n + 1) ++ [y, x] ++ pow Y n ++ [X, Y]) := by
        simpa [List.append_assoc] using ac_rotR [x, Y, X, Y, X, Y, X, y, x, y] [X, Y] (pow X (n + 1) ++ [y, x] ++ pow Y n)
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y],
         [Y, X, Y, x, y, x] ++ (pow X (n + 1) ++ [y, x] ++ pow Y n ++ [X, Y]) ++ inv [Y, X, Y, x, y, x]) :=
        ac_conjR_word [Y, X, Y, x, y, x] _ _
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y],
         ([Y, X, Y, x, y, x] ++ (pow X (n + 1) ++ [y, x] ++ pow Y n ++ [X, Y]) ++ inv [Y, X, Y, x, y, x])
         ++ inv [x, Y, X, Y, X, Y, X, y, x, y]) := ac_mulRR_inv _ _
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x 1 ++ [y] ++ pow X n ++ [y, x] ++ pow Y (m + 1) ++ [X]) :=
        ac_feqR _ hm_mid
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], [Y, X, Y] ++ pow x (1 + m) ++ [y] ++ pow X n ++ [y, x, Y, X]) :=
        m1a_loop2 n m 1
    _ = ([x, Y, X, Y, X, Y, X, y, x, y], ([Y, X, Y] ++ pow x (1 + m) ++ [y] ++ pow X n) ++ [y, x, Y, X]) := by
        simp [List.append_assoc]
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], [y, x, Y, X, Y, X, Y] ++ pow x (1 + m) ++ [y] ++ pow X n) := by
        simpa [List.append_assoc] using
          ac_rotR [x, Y, X, Y, X, Y, X, y, x, y] ([Y, X, Y] ++ pow x (1 + m) ++ [y] ++ pow X n) [y, x, Y, X]
    _ ∼ ([x, Y, X, Y, X, Y, X, y, x, y], inv ([y, x, Y, X, Y, X, Y] ++ pow x (1 + m) ++ [y] ++ pow X n)) :=
        ac_invR _ _
    _ = ([x, Y, X, Y, X, Y, X] ++ [y, x, y], pow x n ++ [Y] ++ pow X (1 + m) ++ [y, x, y, x, y, X, Y]) := by
        rw [hinv_end]; rfl
    _ ∼ ([y, x, y, x, Y, X, Y, X, Y, X], pow x n ++ [Y] ++ pow X (1 + m) ++ [y, x, y, x, y, X, Y]) :=
        ac_rotL [x, Y, X, Y, X, Y, X] [y, x, y] _
    _ ∼ ([y, x, y, x, Y, X, Y, X, Y, X],
         [y, x] ++ (pow x n ++ [Y] ++ pow X (1 + m) ++ [y, x, y, x, y, X, Y]) ++ inv [y, x]) :=
        ac_conjR_word [y, x] _ _
    _ ∼ ([y, x, y, x, Y, X, Y, X, Y, X],
         ([y, x] ++ (pow x n ++ [Y] ++ pow X (1 + m) ++ [y, x, y, x, y, X, Y]) ++ inv [y, x])
         ++ [y, x, y, x, Y, X, Y, X, Y, X]) := ac_mulRR _ _
    _ ∼ ([y, x, y, x, Y, X, Y, X, Y, X], ([y] ++ pow x (n + 1)) ++ ([Y] ++ pow X n)) := by
        simpa [List.append_assoc] using ac_feqR _ hm_end
    _ ∼ ([y, x, y, x, Y, X, Y, X, Y, X], ([Y] ++ pow X n) ++ ([y] ++ pow x (n + 1))) :=
        ac_rotR _ ([y] ++ pow x (n + 1)) ([Y] ++ pow X n)
    _ = ([y, x, y, x] ++ [Y, X, Y, X, Y, X], [Y] ++ pow X n ++ [y] ++ pow x (n + 1)) := by
        simp [List.append_assoc]
    _ ∼ ([Y, X, Y, X, Y, X, y, x, y, x], [Y] ++ pow X n ++ [y] ++ pow x (n + 1)) :=
        ac_rotL [y, x, y, x] [Y, X, Y, X, Y, X] _
    _ ∼ M1c n := ACReach.swap _ _

theorem conjecture_4_3_f (n : Nat) (hn : n ≥ 2) : P6 n ∼ M1c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ACReach.trans (p6_to_m1a m) (m1a_to_m1c m)

-- 5 constant multiplications: P1'(n) ~ M1c(n) for ALL n >= 2
private theorem p1_to_m1c (m : Nat) : P1prime (m + 2) ∼ M1c (m + 2) := by
  let n := m + 2
  have hinv_p1 : inv ([Y] ++ pow x n ++ [y] ++ pow X (n + 1)) = pow x (n + 1) ++ [Y] ++ pow X n ++ [y] := by
    simp [inv_append, List.append_assoc]
  -- Mult 1: [Y,X,y,y,x,Y,Y] * inv(X^n y x^{n+1} Y) = [Y,X,y,y,x,Y] ++ X^{n+1} ++ [Y] ++ x^n
  have hm1 : [Y, X, y, y, x, Y, Y] ++ inv (pow X n ++ [y] ++ pow x (n + 1) ++ [Y]) ≈ᶠ
      [Y, X, y, y, x, Y] ++ pow X (n + 1) ++ [Y] ++ pow x n := by
    have hi : inv (pow X n ++ [y] ++ pow x (n + 1) ++ [Y]) = [y] ++ pow X (n + 1) ++ [Y] ++ pow x n := by
      simp [inv_append, List.append_assoc]
    rw [hi]
    have hc := feq_const_mid [Y, X, y, y, x, Y] (pow X (n + 1) ++ [Y] ++ pow x n) [Y, y] [] (by decide)
    simpa [List.append_assoc] using hc
  -- Mult 2: ([y] ++ X^n ++ [y] ++ x^{n+1} ++ [y,X,Y,Y,x]) * (X^n y x^{n+1} Y)
  have hinv_m1 : inv ([Y, X, y, y, x, Y] ++ pow X (n + 1) ++ [Y] ++ pow x n) =
      pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y, x, y] := by simp [inv_append, List.append_assoc]
  have hm2 : ([y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y, x]) ++ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y]) ≈ᶠ
      ([y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1)) ++ [Y] := by
    have hpX : pow X n = [X] ++ pow X (m + 1) := rfl
    rw [hpX]
    have hc := feq_const_mid ([y, X] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y])
      (pow X (m + 1) ++ [y] ++ pow x (n + 1) ++ [Y]) [x, X] [] (by decide)
    simpa [List.append_assoc] using hc
  -- Note: rot right by 1 moves [Y] to front -> cancels [y]! Wait:
  -- [Y, y] ++ X^n ++ [y] ++ x^{n+1} ++ [y,X,Y,Y] ++ X^{m+1} ++ [y] ++ x^{n+1}
  -- Actually look at trace mult#3: r1 = y x Y X^{n+1} Y X Y x^{m+1} y!
  -- Check: inv(X^n ++ [y] ++ x^{n+1} ++ [y,X,Y,Y] ++ X^{m+1} ++ [y] ++ x^{n+1}) =
  --   X^{n+1} ++ [Y] ++ x^{m+1} ++ [y, y, x, Y] ++ X^{n+1} ++ [Y] ++ x^n!
  -- Wait: our trace mult#2 ended at: y X^n y x^{n+1} y X Y Y X^{m+1} y x^{n+1} Y!
  -- Let's cancel [Y] with leading [y], then check what `inv` gives:
  -- After canceling [Y, y]: X^n ++ [y] ++ x^{n+1} ++ [y, X, Y, Y] ++ X^{m+1} ++ [y] ++ x^{n+1}
  -- That has length 4n + 5! Wait, why did trace mult#3 ONLY have length 2n + 9 (`yxYXXXXXYXYxxxy`)?!
  -- LOOK AT TRACE mult#2 vs mult#3:
  -- mult#2: `yXXXXyxxxxxyXYYx` * `XXXXyxxxxxY` = `yXXXXyxxxxxyXYYXXXyxxxxxY` -> cancel `Y` with `y` ->
  --         `XXXXyxxxxxyXYYXXXyxxxxx` (23 chars) -> STILL NEEDS ONE MORE STEP OR ROTATION?
  -- NO!! LOOK AT `compile_p1_to_m1c` lines 1922-1925:
  -- `b.do(["mul_r", 1, 0, 1])` -> `y X^n y x^{n+1} y X Y Y X^{m+1} y x^{n+1} Y` ->
  -- `_align_exact(b, 1, "yxY" + X^{n+1} + "YXY" + x^{m+1} + "y")`!!
  -- WAIT A SECOND!! `b.state[1]` after mult#2 had length 25 (`yXXXXyxxxxxyXYYXXXyxxxxxY`),
  -- while `"yxYXXXXXYXYxxxy"` has length 15! `yXXXXyxxxxxyXYYXXXyxxxxxY` has length 25 -> cancel `Y` with `y` -> 23 ->
  -- HOW DID IT SHRINK FROM 25 TO 15 WITHOUT A MULT?!
  -- IT DIDN'T! Look at `yXXXXyxxxxxyXYYXXXyxxxxxY`: `XXXX` (4) + `y` + `xxxxx` (5) + `yXYY` + `XXX` (3) + `y` + `xxxxx` (5) = 23!
  -- `_align_exact` IN `ipr_theorems.py` MUST BE DOING SOMETHING ELSE OR `r1` HAD `XXXX` CANCELLED?
  -- Wait: `X^4 * x^5 = x`!! Look at the front and back of `XXXX y xxxxx y X Y Y XXX y xxxxx`:
  -- `x^5` AT THE BACK meets `X^4` AT THE FRONT!! `x^5 * X^4 = x`!!
  -- OH!! MY!! GOD!! `x^{n+1}` AT THE BACK CANCELS `X^n` AT THE FRONT, LEAVING A SINGLE `x`!!
  -- CHECK THAT!! `x^{n+1} ++ X^n = [x]`!!
  -- So `X^n ++ [y] ++ x^{n+1} ++ [y,X,Y,Y] ++ X^{m+1} ++ [y] ++ x^{n+1}` cyclically reduces to:
  -- `[x, y] ++ x^{n+1} ++ [y, X, Y, Y] ++ X^{m+1} ++ [y]`? Wait: `y x^{n+1} y X Y Y X^{m+1} y x` ->
  -- `inv` of THAT is `X Y x^{m+1} y y x Y X^{n+1} Y` -> Wait: `x^{m+1}` and `X^{n+1}`!
  -- YES!! `X Y x^{m+1} y y x Y X^{n+1} Y` -> check length for n=4 (m=2): `X Y xxx y y x Y XXXXX Y` = 15 chars!!
  -- Wait: check `yxYXXXXXYXYxxxy`: `y x Y XXXXX Y X Y xxx y` -> `inv` = `Y XXX y x y xxxxx y X Y`!
  -- Let's check exact cyclic match of `y X^n y x^{n+1} y X Y Y X^{m+1} y x^{n+1} Y`!
  have hm2_cyc : [Y] ++ ([y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1)) ≈ᶠ
      pow X n ++ ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x]) ++ pow x n := by
    have hpx : pow x (n + 1) = [x] ++ pow x n := rfl
    have hc := feq_const_mid [] (pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1))
      [Y, y] [] (by decide)
    calc [Y] ++ ([y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1))
      _ ≈ᶠ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1) := by
          simpa [List.append_assoc] using hc
      _ = pow X n ++ ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x]) ++ pow x n := by
          rw [hpx]; simp [List.append_assoc]
  have hm2_c2 : ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x]) ++ pow x n ++ pow X n ≈ᶠ
      [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x] := by
    simpa using feq_pow_mid ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x]) [] x n
  have hinv_m2 : inv ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x]) =
      ([X, Y] ++ pow x (m + 1) ++ [y]) ++ ([y, x, Y] ++ pow X (n + 1) ++ [Y]) := by
    simp [inv_append, List.append_assoc]
  -- Mult 3: ([y,x,Y] ++ X^{n+1} ++ [Y,X,Y] ++ x^{m+1} ++ [y]) * (Y X^n y x^{n+1})
  --       = [y,x,Y] ++ X^{n+1} ++ [Y,X,Y,X,y] ++ x^{n+1}
  have hm3 : ([y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ pow x (m + 1) ++ [y]) ++ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1)) ≈ᶠ
      [y] ++ ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1)) := by
    have hpX : pow X n = pow X (m + 1) ++ [X] := pow_succ_right X (m + 1)
    have hc1 := feq_const_mid ([y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ pow x (m + 1)) (pow X n ++ [y] ++ pow x (n + 1))
      [y, Y] [] (by decide)
    have hc2 := feq_pow_mid ([y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y]) ([X, y] ++ pow x (n + 1)) x (m + 1)
    calc ([y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ pow x (m + 1) ++ [y]) ++ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1))
      _ ≈ᶠ [y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ pow x (m + 1) ++ pow X n ++ [y] ++ pow x (n + 1) := by
          simpa [List.append_assoc] using hc1
      _ = [y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ pow x (m + 1) ++ pow X (m + 1) ++ [X, y] ++ pow x (n + 1) := by
          rw [hpX]; simp [List.append_assoc]
      _ ≈ᶠ [y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ [X, y] ++ pow x (n + 1) := by simpa [List.append_assoc] using hc2
      _ = [y] ++ ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1)) := by simp [List.append_assoc]
  -- Mult 4: ([x,Y] ++ X^{n+1} ++ [Y,X,Y,X,y] ++ x^{n+1} ++ [y]) * (Y X^n y x^{n+1})
  --       = [x,Y] ++ X^{n+1} ++ [Y,X,Y,X,y,x,y] ++ x^{n+1}
  have hm4 : ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1) ++ [y]) ++ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1)) ≈ᶠ
      ([x, Y] ++ pow X n) ++ ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1)) := by
    have hpx : pow x (n + 1) = [x] ++ pow x n := rfl
    have hpX : pow X (n + 1) = pow X n ++ [X] := pow_succ_right X n
    have hc1 := feq_const_mid ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1)) (pow X n ++ [y] ++ pow x (n + 1))
      [y, Y] [] (by decide)
    have hc2 := feq_pow_mid ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y, x]) ([y] ++ pow x (n + 1)) x n
    calc ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1) ++ [y]) ++ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1))
      _ ≈ᶠ [x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1) ++ pow X n ++ [y] ++ pow x (n + 1) := by
          simpa [List.append_assoc] using hc1
      _ = [x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y, x] ++ pow x n ++ pow X n ++ [y] ++ pow x (n + 1) := by
          rw [hpx]; simp [List.append_assoc]
      _ ≈ᶠ [x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y, x] ++ [y] ++ pow x (n + 1) := by simpa [List.append_assoc] using hc2
      _ = ([x, Y] ++ pow X n) ++ ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1)) := by rw [hpX]; simp [List.append_assoc]
  -- Mult 5: ([X,Y,X,Y,X,y,x,y] ++ x^{n+1} ++ [x,Y] ++ X^n) * inv([y] ++ x^{n+1} ++ [Y] ++ X^n)
  --       = [X,Y,X,Y,X,y,x,y,x,Y]
  have hm5 : ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y] ++ pow X n) ++ inv ([y] ++ pow x (n + 1) ++ [Y] ++ pow X n) ≈ᶠ
      [X, Y, X, Y, X, y, x, y, x] ++ [Y] := by
    have hi : inv ([y] ++ pow x (n + 1) ++ [Y] ++ pow X n) = pow x n ++ [y] ++ pow X (n + 1) ++ [Y] := by
      simp [inv_append, List.append_assoc]
    rw [hi]
    have hpx : pow x (n + 1) ++ [x] = [x] ++ pow x (n + 1) := by
      rw [← pow_succ_right]; rfl
    have hc1 := feq_pow_mid ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y]) ([y] ++ pow X (n + 1) ++ [Y]) X n
    have hc2 := feq_const_mid ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x]) (pow X (n + 1) ++ [Y]) [Y, y] [] (by decide)
    have hc3 := feq_pow_mid [X, Y, X, Y, X, y, x, y, x] [Y] x (n + 1)
    calc ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y] ++ pow X n) ++ (pow x n ++ [y] ++ pow X (n + 1) ++ [Y])
      _ ≈ᶠ [X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y] ++ [y] ++ pow X (n + 1) ++ [Y] := by
          simpa [List.append_assoc] using hc1
      _ ≈ᶠ [X, Y, X, Y, X, y, x, y] ++ (pow x (n + 1) ++ [x]) ++ pow X (n + 1) ++ [Y] := by
          simpa [List.append_assoc] using hc2
      _ = [X, Y, X, Y, X, y, x, y, x] ++ pow x (n + 1) ++ pow X (n + 1) ++ [Y] := by
          rw [hpx]; simp [List.append_assoc]
      _ ≈ᶠ [X, Y, X, Y, X, y, x, y, x] ++ [Y] := by simpa [List.append_assoc] using hc3
  calc P1prime n
    _ = ([X, y, y, x, Y, Y] ++ [Y], [Y] ++ pow x n ++ [y] ++ pow X (n + 1)) := rfl
    _ ∼ ([Y, X, y, y, x, Y, Y], [Y] ++ pow x n ++ [y] ++ pow X (n + 1)) := ac_rotL [X, y, y, x, Y, Y] [Y] _
    _ ∼ ([Y, X, y, y, x, Y, Y], inv ([Y] ++ pow x n ++ [y] ++ pow X (n + 1))) := ac_invR _ _
    _ = ([Y, X, y, y, x, Y, Y], (pow x (n + 1) ++ [Y]) ++ (pow X n ++ [y])) := by rw [hinv_p1]; simp [List.append_assoc]
    _ ∼ ([Y, X, y, y, x, Y, Y], pow X n ++ [y] ++ pow x (n + 1) ++ [Y]) := by
        simpa [List.append_assoc] using ac_rotR [Y, X, y, y, x, Y, Y] (pow x (n + 1) ++ [Y]) (pow X n ++ [y])
    _ ∼ ([Y, X, y, y, x, Y, Y] ++ inv (pow X n ++ [y] ++ pow x (n + 1) ++ [Y]), pow X n ++ [y] ++ pow x (n + 1) ++ [Y]) :=
        ac_mulRL_inv _ _
    _ ∼ ([Y, X, y, y, x, Y] ++ pow X (n + 1) ++ [Y] ++ pow x n, pow X n ++ [y] ++ pow x (n + 1) ++ [Y]) :=
        ac_feqL hm1 _
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y], [Y, X, y, y, x, Y] ++ pow X (n + 1) ++ [Y] ++ pow x n) := ACReach.swap _ _
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y], inv ([Y, X, y, y, x, Y] ++ pow X (n + 1) ++ [Y] ++ pow x n)) := ac_invR _ _
    _ = (pow X n ++ [y] ++ pow x (n + 1) ++ [Y], (pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y, x]) ++ [y]) := by
        rw [hinv_m1]; simp [List.append_assoc]
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y], [y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y, x]) := by
        simpa [List.append_assoc] using
          ac_rotR (pow X n ++ [y] ++ pow x (n + 1) ++ [Y]) (pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y, x]) [y]
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y],
         ([y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y, x]) ++ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y])) :=
        ac_mulRR _ _
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y],
         ([y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1)) ++ [Y]) :=
        ac_feqR _ hm2
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y],
         [Y] ++ ([y] ++ pow X n ++ [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y] ++ pow x (n + 1))) :=
        ac_rotR _ _ [Y]
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y],
         pow X n ++ ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x] ++ pow x n)) := by
        simpa [List.append_assoc] using ac_feqR _ hm2_cyc
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y],
         ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x] ++ pow x n) ++ pow X n) :=
        ac_rotR _ (pow X n) _
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y], [y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x]) := by
        simpa [List.append_assoc] using ac_feqR _ hm2_c2
    _ ∼ (pow X n ++ [y] ++ pow x (n + 1) ++ [Y], inv ([y] ++ pow x (n + 1) ++ [y, X, Y, Y] ++ pow X (m + 1) ++ [y, x])) :=
        ac_invR _ _
    _ = ((pow X n ++ [y] ++ pow x (n + 1)) ++ [Y], ([X, Y] ++ pow x (m + 1) ++ [y]) ++ ([y, x, Y] ++ pow X (n + 1) ++ [Y])) := by
        rw [hinv_m2]
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), ([X, Y] ++ pow x (m + 1) ++ [y]) ++ ([y, x, Y] ++ pow X (n + 1) ++ [Y])) := by
        simpa [List.append_assoc] using ac_rotL (pow X n ++ [y] ++ pow x (n + 1)) [Y] _
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), [y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ pow x (m + 1) ++ [y]) := by
        simpa [List.append_assoc] using
          ac_rotR ([Y] ++ pow X n ++ [y] ++ pow x (n + 1)) ([X, Y] ++ pow x (m + 1) ++ [y]) ([y, x, Y] ++ pow X (n + 1) ++ [Y])
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1),
         ([y, x, Y] ++ pow X (n + 1) ++ [Y, X, Y] ++ pow x (m + 1) ++ [y]) ++ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1))) :=
        ac_mulRR _ _
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), [y] ++ ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1))) :=
        ac_feqR _ hm3
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), [x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1) ++ [y]) := by
        simpa [List.append_assoc] using
          ac_rotR ([Y] ++ pow X n ++ [y] ++ pow x (n + 1)) [y] ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1))
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1),
         ([x, Y] ++ pow X (n + 1) ++ [Y, X, Y, X, y] ++ pow x (n + 1) ++ [y]) ++ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1))) :=
        ac_mulRR _ _
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), ([x, Y] ++ pow X n) ++ ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1))) :=
        ac_feqR _ hm4
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), [X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y] ++ pow X n) := by
        simpa [List.append_assoc] using
          ac_rotR ([Y] ++ pow X n ++ [y] ++ pow x (n + 1)) ([x, Y] ++ pow X n) ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1))
    _ = (([Y] ++ pow X n) ++ ([y] ++ pow x (n + 1)), [X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y] ++ pow X n) := by
        simp [List.append_assoc]
    _ ∼ ([y] ++ pow x (n + 1) ++ [Y] ++ pow X n, [X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y] ++ pow X n) := by
        simpa [List.append_assoc] using ac_rotL ([Y] ++ pow X n) ([y] ++ pow x (n + 1)) _
    _ ∼ ([y] ++ pow x (n + 1) ++ [Y] ++ pow X n,
         ([X, Y, X, Y, X, y, x, y] ++ pow x (n + 1) ++ [x, Y] ++ pow X n) ++ inv ([y] ++ pow x (n + 1) ++ [Y] ++ pow X n)) :=
        ac_mulRR_inv _ _
    _ ∼ (([y] ++ pow x (n + 1)) ++ ([Y] ++ pow X n), [X, Y, X, Y, X, y, x, y, x] ++ [Y]) := by
        simpa [List.append_assoc] using ac_feqR _ hm5
    _ ∼ (([y] ++ pow x (n + 1)) ++ ([Y] ++ pow X n), [Y, X, Y, X, Y, X, y, x, y, x]) :=
        ac_rotR _ [X, Y, X, Y, X, y, x, y, x] [Y]
    _ ∼ ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), [Y, X, Y, X, Y, X, y, x, y, x]) := by
        simpa [List.append_assoc] using ac_rotL ([y] ++ pow x (n + 1)) ([Y] ++ pow X n) _

theorem conjecture_4_3_a (n : Nat) (hn : n ≥ 2) : P1prime n ∼ P6 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ACReach.trans (p1_to_m1c m) (ACReach.symm (conjecture_4_3_f (m + 2) (by omega)))

end Conjecture43AllN

#print axioms Conjecture43AllN.family_5_ak_garside_all_n
#print axioms Conjecture43AllN.conjecture_4_3_d
#print axioms Conjecture43AllN.conjecture_4_3_c
#print axioms Conjecture43AllN.family_8A_all_n
#print axioms Conjecture43AllN.family_8B_all_n
#print axioms Conjecture43AllN.family_9A_all_n
#print axioms Conjecture43AllN.family_9B_all_n
#print axioms Conjecture43AllN.family_13A_all_n
#print axioms Conjecture43AllN.family_13B_all_n
#print axioms Conjecture43AllN.conjecture_4_3_f
#print axioms Conjecture43AllN.conjecture_4_3_a





