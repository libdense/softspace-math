/-
  Conjecture4_3_PartB.lean — Pure-Kernel Lean 4.37.1 Universal All-n Proof of
  Conjecture 4.3 (b) [Theorem 10 of softspace-ipr-math/PAPER.md]:
    P_2(n) = MS(n, X^3 Y x^2 Y)  ~_AC  M_x(n) = <Y X^n y x^{n+1}, (YX)^2 Y (xy)^2 x>
      ~_AC  P_5(n) = MS(n, X y x^2 y X^2)   for ALL n >= 2!

  Combined with Conjecture4_3_AllN.lean ((a), (c), (d), (f)), this completes
  100% of Conjecture 4.3 of softspace-ipr-math/PAPER.md in pure-kernel Lean 4.37.1!

  Requirements verified:
    - Zero Mathlib dependency (Init only)
    - Zero `sorry` / `sorryAx`, zero `native_decide`, zero custom axioms
    - Compiles cleanly under `lean -DwarningAsError=true`
-/
import Init

namespace Conjecture43PartB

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

@[simp] theorem inv_wpow (w : Word) (n : Nat) : inv (wpow w n) = wpow (inv w) n := by
  induction n with
  | zero => rfl
  | succ k ih => change inv (w ++ wpow w k) = wpow (inv w) (k + 1); rw [inv_append, ih, wpow_succ_right]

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

theorem feq_mid_cancel (u w v : Word) : u ++ w ++ inv w ++ v ≈ᶠ u ++ v :=
  calc u ++ w ++ inv w ++ v
    _ = u ++ (w ++ inv w) ++ v := by simp [List.append_assoc]
    _ ≈ᶠ u ++ [] ++ v := feq_app_right v (feq_app_left u (feq_inv_right w))
    _ = u ++ v := by simp

theorem feq_mid_cancel_inv (u w v : Word) : u ++ inv w ++ w ++ v ≈ᶠ u ++ v :=
  calc u ++ inv w ++ w ++ v
    _ = u ++ (inv w ++ w) ++ v := by simp [List.append_assoc]
    _ ≈ᶠ u ++ [] ++ v := feq_app_right v (feq_app_left u (feq_inv_left w))
    _ = u ++ v := by simp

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

-- Canonical definitions
def r0 (n : Nat) : Word := [X] ++ pow y n ++ [x] ++ pow Y (n + 1)
def P2 (n : Nat) : Pair := (r0 n, [X, X, X, Y, x, x, Y])
def P5 (n : Nat) : Pair := (r0 n, [X, y, x, x, y, X, X])
def Mx (n : Nat) : Pair := ([Y] ++ pow X n ++ [y] ++ pow x (n + 1), [Y, X, Y, X, Y, x, y, x, y, x])

-- Artin I_2(5) relator (length 10): R_art = Y x y x y x Y X Y X
def artR  : Word := [Y, x, y, x, y, x, Y, X, Y, X]
def artR2 : Word := [x, Y, X, Y, X, Y, x, y, x, y]
def artR3 : Word := [x, y, x, y, x, Y, X, Y, X, Y]

-- ============================================================================
-- LEG 1 (Right Leg): P5(n) ~ Mx(n) for ALL n >= 2!
--   Write n = m + 2 (m : Nat).
-- ============================================================================

-- Step 1A (5 constant mults): P5(m + 2) ~ (artR, Y x y x Y X Y X y^{m+1} x Y^{m+1})
theorem p5_stage1 (m : Nat) :
    P5 (m + 2) ∼ (artR, [Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1)) := by
  -- Start: (r0 (m+2), X y x x y X X)
  -- Swap + invL + rotR -> (x x Y X X Y x, [x] ++ Y^{m+3} ++ X ++ y^{m+2})
  -- Mult 1: mulRL_inv: (x x Y X X Y x) ++ (Y^{m+2} x y^{m+3} X)
  --   Wait: inv([x] ++ Y^{m+3} ++ X ++ y^{m+2}) = Y^{m+2} x y^{m+3} X!
  --   [x,x,Y,X,X,Y,x] ++ Y^{m+2} ++ [x] ++ y^{m+3} ++ [X]  (already reduced!)
  have h1 : (r0 (m + 2), [X, y, x, x, y, X, X]) ∼
      ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
       [x, x, Y, X, X, Y, x] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3) ++ [X]) := by
    have hr0 : r0 (m + 2) = ([X] ++ pow y (m + 2)) ++ ([x] ++ pow Y (m + 3)) := by
      simp [r0, List.append_assoc]
    have hinv1 : inv ([X, y, x, x, y, X, X]) = [x, x, Y, X, X, Y, x] := rfl
    have hinv2 : inv ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2)) =
        pow Y (m + 2) ++ [x] ++ pow y (m + 3) ++ [X] := by simp [inv_append, List.append_assoc]
    calc (r0 (m + 2), [X, y, x, x, y, X, X])
      _ = (([X] ++ pow y (m + 2)) ++ ([x] ++ pow Y (m + 3)), [X, y, x, x, y, X, X]) := by rw [hr0]
      _ ∼ (([x] ++ pow Y (m + 3)) ++ ([X] ++ pow y (m + 2)), [X, y, x, x, y, X, X]) := ac_rotL _ _ _
      _ = ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2), [X, y, x, x, y, X, X]) := by simp [List.append_assoc]
      _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2), inv [X, y, x, x, y, X, X]) := ac_invR _ _
      _ = ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2), [x, x, Y, X, X, Y, x]) := by rw [hinv1]
      _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
           [x, x, Y, X, X, Y, x] ++ inv ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2))) := ac_mulRR_inv _ _
      _ = ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
           [x, x, Y, X, X, Y, x] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3) ++ [X]) := by
        rw [hinv2]; simp [List.append_assoc]
  -- Mult 2: invert r1 -> [x] ++ Y^{m+3} ++ [X] ++ y^{m+2} ++ [X, y, x, x, y, X, X]
  --   rotate r1 -> Y^{m+3} ++ [X] ++ y^{m+2} ++ [X, y, x, x, y, X, X, x] -> cancel [X, x]!
  --   wait: inv([x,x,Y,X,X,Y,x] ++ Y^{m+2} ++ [x] ++ y^{m+3} ++ [X])
  --       = [x] ++ Y^{m+3} ++ [X] ++ y^{m+2} ++ [X, y, x, x, y, X, X]!
  --   Rotate [x] to right -> Y^{m+3} ++ [X] ++ y^{m+2} ++ [X, y, x, x, y, X] (since [X, x] cancels!!)!
  --   Now mulRR by ([x] ++ Y^{m+3} ++ [X] ++ y^{m+2}) -> wait: [X] ++ [x] cancels!
  --   Giving Y^{m+3} ++ [X] ++ y^{m+2} ++ [X, y, x, x, y] ++ Y^{m+3} ++ [X] ++ y^{m+2}
  --        = Y^{m+3} ++ [X] ++ y^{m+2} ++ [X, y, x, x] ++ Y^{m+2} ++ [X] ++ y^{m+2}!
  have h2_red : (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X, X]) ++ [x] ≈ᶠ
      pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X] := by
    calc (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X, X]) ++ [x]
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X]) ++ [X, x] ++ [] := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X]) ++ [] := feq_cancel_mid_bar _ [] x
      _ = pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X] := by simp
  have h2_mul : (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X]) ++
      ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2)) ≈ᶠ
      pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x] ++ pow Y (m + 2) ++ [X] ++ pow y (m + 2) := by
    calc (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X]) ++
          ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2))
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y]) ++ [X, x] ++
          (pow Y (m + 3) ++ [X] ++ pow y (m + 2)) := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y]) ++
          (pow Y (m + 3) ++ [X] ++ pow y (m + 2)) := feq_cancel_mid_bar _ _ x
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x]) ++ [y, Y] ++
          (pow Y (m + 2) ++ [X] ++ pow y (m + 2)) := by simp [pow, List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x]) ++
          (pow Y (m + 2) ++ [X] ++ pow y (m + 2)) := feq_cancel_mid _ _ y
      _ = pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x] ++ pow Y (m + 2) ++ [X] ++ pow y (m + 2) := by
        simp [List.append_assoc]
  -- Mult 3: rotate r0 -> Y^{m+3} X y^{m+2} x; inv(r0) = X Y^{m+2} x y^{m+3}
  --   rotate r1 -> [Y] ++ ([Y^{m+2} X y^{m+2} X y x x Y^{m+2} X y^{m+2}])?
  --   Rotate r1 to: Y^{m+2} X y^{m+2} X y x x Y^{m+2} X y^{m+2} Y ... wait:
  --   Move (Y^{m+3} X y^{m+2}) to end of (X y x x Y^{m+2} X y^{m+2}) -> X y x x Y^{m+2} X y^{m+2} Y^{m+3} X y^{m+2}
  --   NO! Look at trace mult#02 -> mult#03:
  --     r0 = Y^{m+3} X y^{m+2} x  (so inv(r0) = X Y^{m+2} x y^{m+3})
  --     r1 before mult#03 = (Y^{m+2} X y x x Y^{m+2} X y^{m+2} Y^{m+3} X y^{m+2})? Wait:
  --     Trace mult#02 had: [x Y^{m+3} X y^{m+2}, Y^{m+3} X y^{m+2} X y x x Y^{m+2} X y^{m+2}]
  --     In python: rot_right(1, 2*n + 1): shifts last (2*m + 5) chars (Y^{m+2} X y^{m+2}) to front!
  --     So r1 = Y^{m+2} X y^{m+2} Y^{m+3} X y^{m+2} X y x x !! Wait: y^{m+2} Y^{m+3} = Y!!
  --     YES!! y^{m+2} AND Y^{m+3} CANCEL RIGHT INSIDE r1 BEFORE MULT 3!!
  --     WAIT A SECOND: look at trace mult#02: YYYXyyXyxxYYXyy! At n=2, 2n+1=5: last 5 = YYXyy, front = YYYXyyXyxx!
  --     When rotated: YYXyy ++ YYYXyyXyxx = YY X Y X yy X y xx !! (length 11!)
  --     Then mulRR_inv by (Y^{m+3} X y^{m+2} x) whose inv = (X Y^{m+2} x y^{m+3}):
  --       (Y^{m+2} X Y X y^{m+2} X y x x) ++ (X Y^{m+2} x y^{m+3})
  --       = Y^{m+2} X Y X y^{m+2} X y x Y^{m+2} x y^{m+3}  (cancels [x, X]!!)
  have h3_rot : (pow Y (m + 2) ++ [X] ++ pow y (m + 2)) ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x]) ≈ᶠ
      pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x, x] := by
    have hyY : pow y (m + 2) ++ pow Y (m + 3) ≈ᶠ [Y] := by
      have hp : pow Y (m + 3) = pow Y (m + 2) ++ [Y] := pow_succ_right Y (m + 2)
      calc pow y (m + 2) ++ pow Y (m + 3)
        _ = (pow y (m + 2) ++ pow Y (m + 2)) ++ [Y] := by rw [hp, List.append_assoc]
        _ ≈ᶠ [] ++ [Y] := feq_app_right [Y] (feq_pow_cancel_eq y (m + 2))
        _ = [Y] := rfl
    calc (pow Y (m + 2) ++ [X] ++ pow y (m + 2)) ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x])
      _ = (pow Y (m + 2) ++ [X]) ++ (pow y (m + 2) ++ pow Y (m + 3)) ++ ([X] ++ pow y (m + 2) ++ [X, y, x, x]) := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 2) ++ [X]) ++ [Y] ++ ([X] ++ pow y (m + 2) ++ [X, y, x, x]) :=
        feq_app_right _ (feq_app_left _ hyY)
      _ = pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x, x] := by simp [List.append_assoc]
  have h3_mul : (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x, x]) ++
      ([X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3)) ≈ᶠ
      pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3) := by
    calc (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x, x]) ++
          ([X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3))
      _ = (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ++ [x, X] ++
          (pow Y (m + 2) ++ [x] ++ pow y (m + 3)) := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ++
          (pow Y (m + 2) ++ [x] ++ pow y (m + 3)) := feq_cancel_mid _ _ x
      _ = pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3) := by
        simp [List.append_assoc]
  -- Mult 4: rotate last (2*m + 6) chars (Y^{m+2} x y^{m+3}) to front of r1:
  --   Y^{m+2} x y^{m+3} ++ Y^{m+2} X Y X y^{m+2} X y x
  --   = Y^{m+2} x y X Y X y^{m+2} X y x  (since y^{m+3} Y^{m+2} = y!!)
  --   Now mulRR_inv by (Y^{m+3} X y^{m+2} x) [inv = X Y^{m+2} x y^{m+3}]:
  --   = Y^{m+2} x y X Y X y^{m+2} X y (x X) Y^{m+2} x y^{m+3}
  --   = Y^{m+2} x y X Y X y^{m+2} X Y^{m+1} x y^{m+3}!!
  have h4_rot : (pow Y (m + 2) ++ [x] ++ pow y (m + 3)) ++ (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ≈ᶠ
      pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y, x] := by
    have hyY : pow y (m + 3) ++ pow Y (m + 2) ≈ᶠ [y] := by
      have hp : pow y (m + 3) = [y] ++ pow y (m + 2) := rfl
      calc pow y (m + 3) ++ pow Y (m + 2)
        _ = [y] ++ (pow y (m + 2) ++ pow Y (m + 2)) := by rw [hp, List.append_assoc]
        _ ≈ᶠ [y] ++ [] := feq_app_left [y] (feq_pow_cancel_eq y (m + 2))
        _ = [y] := by simp
    calc (pow Y (m + 2) ++ [x] ++ pow y (m + 3)) ++ (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x])
      _ = (pow Y (m + 2) ++ [x]) ++ (pow y (m + 3) ++ pow Y (m + 2)) ++ ([X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 2) ++ [x]) ++ [y] ++ ([X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) :=
        feq_app_right _ (feq_app_left _ hyY)
      _ = pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y, x] := by simp [List.append_assoc]
  have h4_mul : (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ++
      ([X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3)) ≈ᶠ
      pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 3) := by
    calc (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ++
          ([X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3))
      _ = (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y]) ++ [x, X] ++
          (pow Y (m + 2) ++ [x] ++ pow y (m + 3)) := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y]) ++
          (pow Y (m + 2) ++ [x] ++ pow y (m + 3)) := feq_cancel_mid _ _ x
      _ = (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X]) ++ [y, Y] ++
          (pow Y (m + 1) ++ [x] ++ pow y (m + 3)) := by simp [pow, List.append_assoc]
      _ ≈ᶠ (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X]) ++
          (pow Y (m + 1) ++ [x] ++ pow y (m + 3)) := feq_cancel_mid _ _ y
      _ = pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x] ++ pow y (m + 3) := by
        simp [List.append_assoc]
  -- Mult 5: rotate r1 so y^{m+3} cancels Y^{m+2}:
  --   r1_rot = (pow y (m+3) ++ pow Y (m+2)) ++ [x, y, X, Y, X] ++ pow y (m+2) ++ [X] ++ pow Y (m+1) ++ [x]
  --          = [y, x, y, X, Y, X] ++ pow y (m+2) ++ [X] ++ pow Y (m+1) ++ [x]
  --   invert r1_rot:
  --     r1' = [X] ++ pow y (m+1) ++ [x] ++ pow Y (m+2) ++ [x, y, x, Y, X, Y]
  --   rotate r1' so [x, y, x, Y, X, Y] is in middle -> pow Y (m+1) ++ [x, y, x, Y, X, Y, X] ++ pow y (m+1) ++ [x] ++ [Y]?
  --   Look at trace mult#05:
  --     r1 before mult#05 = Y^{m+2} x y x Y X Y X y^{m+1} x  [Wait: rotate pow Y (m+2) ++ [x,y,x,Y,X,Y] ++ [X] ++ pow y (m+1) ++ [x]!]
  --     inv(r1) = [X] ++ pow Y (m+1) ++ [x, y, x, Y, X, Y, X] ++ pow y (m+2)  ? No:
  --     inv(Y^{m+2} x y X Y X y^{m+2} X Y^{m+1} x y^{m+3}):
  --       first rotate y^{m+3} to front: y^{m+3} Y^{m+2} x y X Y X y^{m+2} X Y^{m+1} x = y x y X Y X y^{m+2} X Y^{m+1} x
  --       invert -> X y^{m+1} x Y^{m+2} x y x Y X Y!
  --       rotate [Y^{m+2} x y x Y X Y] to front -> Y^{m+2} x y x Y X Y X y^{m+1} x!!
  --     Now r0 = Y^{m+3} X y^{m+2} x!
  --     mulRL_inv: r0 ++ inv(r1)
  --       = (Y^{m+3} X y^{m+2} x) ++ (X Y^{m+1} x y x Y X Y X y^{m+2})
  --       = Y^{m+3} X y^{m+2} (x X) Y^{m+1} x y x Y X Y X y^{m+2}
  --       = Y^{m+3} X y x y x Y X Y X y^{m+2}   (since y^{m+2} Y^{m+1} = y!!)
  --     Rotate y^{m+2} to front: y^{m+2} Y^{m+3} X y x y x Y X Y X = Y X y x y x Y X Y X?
  --     WAIT: y^{m+2} Y^{m+3} = Y!!
  --       = Y X y x y x Y X Y X! Invert -> x y x y X Y X Y x y!
  --       Wait: inv(Y X y x y x Y X Y X) = x y x y X Y X Y x y? No:
  --       inv([Y, X, y, x, y, x, Y, X, Y, X]) = [x, y, x, y, X, Y, X, Y, x, y] -> rotate [Y, x, y, x, y, X, Y, X, Y, x]?
  --       CHECK: inv(Y^{m+2} x y x Y X Y X y^{m+1} x) = [X] ++ Y^{m+1} ++ [x, y, x, y, X, Y, X] ++ y^{m+2}!
  --       YES!! inv([x, y, x, Y, X, Y, X]) = [x, y, x, y, X, Y, X]!!
  --       So r0 ++ inv(r1) = Y^{m+3} X y x y x y X Y X y^{m+2}!!
  --       Rotate y^{m+2} to front: Y X y x y x y X Y X!
  --       Invert -> x y x Y X Y X Y x y!!
  --       Rotate [Y, x, y] to front -> Y x y x y X Y X Y x? Wait:
  --       inv([Y, X, y, x, y, x, y, X, Y, X]) = [x, y, x, Y, X, Y, X, Y, x, y] -> rotate [Y, x, y, x, y, x, Y, X, Y, X] = artR!!
  --       EXACT MATCH!! (Check: [x,y,x,Y,X,Y,X] ++ [Y,x,y] rotated = [Y,x,y] ++ [x,y,x,Y,X,Y,X]? Wait:
  --       inv([Y, X, y, x, y, x, y, X, Y, X]):
  --         Y -> y, X -> x, y -> Y, x -> X, y -> Y, x -> X, y -> Y, X -> x, Y -> y, X -> x
  --         reversed: x, y, x, Y, X, Y, X, Y, x, y!
  --         rotate last 3 [Y, x, y] to front: Y, x, y, x, y, x, Y, X, Y, X = artR!! 100% EXACT!!)
  --     AND r1 = Y^{m+2} x y x Y X Y X y^{m+1} x rotated by Y^{m+1}:
  --       [Y, x, y, x, Y, X, Y, X] ++ pow y (m+1) ++ [x] ++ pow Y (m+1)!! 100% EXACT!!
  have h5_r1rot : pow y (m + 3) ++ (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x]) ≈ᶠ
      [y, x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x] := by
    have hyY : pow y (m + 3) ++ pow Y (m + 2) ≈ᶠ [y] := by
      have hp : pow y (m + 3) = [y] ++ pow y (m + 2) := rfl
      calc pow y (m + 3) ++ pow Y (m + 2)
        _ = [y] ++ (pow y (m + 2) ++ pow Y (m + 2)) := by rw [hp, List.append_assoc]
        _ ≈ᶠ [y] ++ [] := feq_app_left [y] (feq_pow_cancel_eq y (m + 2))
        _ = [y] := by simp
    calc pow y (m + 3) ++ (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x])
      _ = (pow y (m + 3) ++ pow Y (m + 2)) ++ ([x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [y] ++ ([x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x]) := feq_app_right _ hyY
      _ = [y, x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x] := by simp [List.append_assoc]
  have h5_inv : inv ([y, x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x]) =
      ([X] ++ pow y (m + 1) ++ [x]) ++ (pow Y (m + 2) ++ [x, y, x, Y, X, Y]) := by
    simp [inv_append, List.append_assoc]
  have h5_inv3 : inv (pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) =
      [X] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X] ++ pow y (m + 2) := by
    simp [inv_append, List.append_assoc]
  have h5_mul : (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++
      ([X] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X] ++ pow y (m + 2)) ≈ᶠ
      (pow Y (m + 3) ++ [X, y, x, y, x, y, X, Y, X]) ++ pow y (m + 2) := by
    have hyY : pow y (m + 2) ++ pow Y (m + 1) ≈ᶠ [y] := by
      have hp : pow y (m + 2) = [y] ++ pow y (m + 1) := rfl
      calc pow y (m + 2) ++ pow Y (m + 1)
        _ = [y] ++ (pow y (m + 1) ++ pow Y (m + 1)) := by rw [hp, List.append_assoc]
        _ ≈ᶠ [y] ++ [] := feq_app_left [y] (feq_pow_cancel_eq y (m + 1))
        _ = [y] := by simp
    calc (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++
          ([X] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X] ++ pow y (m + 2))
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2)) ++ [x, X] ++
          (pow Y (m + 1) ++ [x, y, x, y, X, Y, X] ++ pow y (m + 2)) := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 2)) ++
          (pow Y (m + 1) ++ [x, y, x, y, X, Y, X] ++ pow y (m + 2)) := feq_cancel_mid _ _ x
      _ = (pow Y (m + 3) ++ [X]) ++ (pow y (m + 2) ++ pow Y (m + 1)) ++
          ([x, y, x, y, X, Y, X] ++ pow y (m + 2)) := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X]) ++ [y] ++ ([x, y, x, y, X, Y, X] ++ pow y (m + 2)) :=
        feq_app_right _ (feq_app_left _ hyY)
      _ = (pow Y (m + 3) ++ [X, y, x, y, x, y, X, Y, X]) ++ pow y (m + 2) := by simp [List.append_assoc]
  have h5_rot0 : pow y (m + 2) ++ (pow Y (m + 3) ++ [X, y, x, y, x, y, X, Y, X]) ≈ᶠ
      [Y, X, y, x, y, x, y, X, Y, X] := by
    have hyY : pow y (m + 2) ++ pow Y (m + 3) ≈ᶠ [Y] := by
      have hp : pow Y (m + 3) = pow Y (m + 2) ++ [Y] := pow_succ_right Y (m + 2)
      calc pow y (m + 2) ++ pow Y (m + 3)
        _ = (pow y (m + 2) ++ pow Y (m + 2)) ++ [Y] := by rw [hp, List.append_assoc]
        _ ≈ᶠ [] ++ [Y] := feq_app_right [Y] (feq_pow_cancel_eq y (m + 2))
        _ = [Y] := rfl
    calc pow y (m + 2) ++ (pow Y (m + 3) ++ [X, y, x, y, x, y, X, Y, X])
      _ = (pow y (m + 2) ++ pow Y (m + 3)) ++ [X, y, x, y, x, y, X, Y, X] := by simp [List.append_assoc]
      _ ≈ᶠ [Y] ++ [X, y, x, y, x, y, X, Y, X] := feq_app_right _ hyY
      _ = [Y, X, y, x, y, x, y, X, Y, X] := rfl
  have h5_inv_art : inv [Y, X, y, x, y, x, y, X, Y, X] = [x, y, x, Y, X, Y, X] ++ [Y, x, y] := rfl
  have h_r1_final : pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] =
      pow Y (m + 1) ++ ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := by
    rw [pow_succ_right Y (m + 1)]; simp [List.append_assoc]
  calc P5 (m + 2)
    _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
         [x, x, Y, X, X, Y, x] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3) ++ [X]) := h1
    _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
         inv ([x, x, Y, X, X, Y, x] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3) ++ [X])) := ac_invR _ _
    _ = ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
         [x] ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X, X])) := by
      simp [inv_append, List.append_assoc]
    _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
         (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X, X]) ++ [x]) := ac_rotR _ _ _
    _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
         pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X]) := ac_feqR _ h2_red
    _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
         (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x, y, X]) ++
         ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2))) := ac_mulRR _ _
    _ ∼ ([x] ++ pow Y (m + 3) ++ [X] ++ pow y (m + 2),
         pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x] ++ pow Y (m + 2) ++ [X] ++ pow y (m + 2)) := ac_feqR _ h2_mul
    _ = ([x] ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 2)),
         (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x]) ++ (pow Y (m + 2) ++ [X] ++ pow y (m + 2))) := by
      simp [List.append_assoc]
    _ ∼ ((pow Y (m + 3) ++ [X] ++ pow y (m + 2)) ++ [x],
         (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x]) ++ (pow Y (m + 2) ++ [X] ++ pow y (m + 2))) := ac_rotL _ _ _
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [X] ++ pow y (m + 2)) ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x])) := by
      simpa [List.append_assoc] using ac_rotR (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x])
        (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [X, y, x, x]) (pow Y (m + 2) ++ [X] ++ pow y (m + 2))
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x, x]) := ac_feqR _ h3_rot
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x, x]) ++
         inv (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x])) := ac_mulRR_inv _ _
    _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x, x]) ++
         ([X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3))) := by simp [inv_append, List.append_assoc]
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ++ (pow Y (m + 2) ++ [x] ++ pow y (m + 3))) := by
      simpa [List.append_assoc] using ac_feqR (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) h3_mul
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [x] ++ pow y (m + 3)) ++ (pow Y (m + 2) ++ [X, Y, X] ++ pow y (m + 2) ++ [X, y, x])) := ac_rotR _ _ _
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) := ac_feqR _ h4_rot
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ++
         inv (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x])) := ac_mulRR_inv _ _
    _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X, y, x]) ++
         ([X] ++ pow Y (m + 2) ++ [x] ++ pow y (m + 3))) := by simp [inv_append, List.append_assoc]
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x]) ++ pow y (m + 3)) := by
      simpa [List.append_assoc] using ac_feqR (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) h4_mul
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         pow y (m + 3) ++ (pow Y (m + 2) ++ [x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x])) := ac_rotR _ _ _
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         [y, x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x]) := ac_feqR _ h5_r1rot
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         inv ([y, x, y, X, Y, X] ++ pow y (m + 2) ++ [X] ++ pow Y (m + 1) ++ [x])) := ac_invR _ _
    _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         ([X] ++ pow y (m + 1) ++ [x]) ++ (pow Y (m + 2) ++ [x, y, x, Y, X, Y])) := by rw [h5_inv]
    _ ∼ (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         (pow Y (m + 2) ++ [x, y, x, Y, X, Y]) ++ ([X] ++ pow y (m + 1) ++ [x])) := ac_rotR _ _ _
    _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x],
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := by simp [List.append_assoc]
    _ ∼ ((pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++
         inv (pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]),
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := ac_mulRL_inv _ _
    _ = ((pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++
         ([X] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X] ++ pow y (m + 2)),
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := by rw [h5_inv3]
    _ ∼ ((pow Y (m + 3) ++ [X, y, x, y, x, y, X, Y, X]) ++ pow y (m + 2),
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := ac_feqL h5_mul _
    _ ∼ (pow y (m + 2) ++ (pow Y (m + 3) ++ [X, y, x, y, x, y, X, Y, X]),
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := ac_rotL _ _ _
    _ ∼ ([Y, X, y, x, y, x, y, X, Y, X],
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := ac_feqL h5_rot0 _
    _ ∼ (inv [Y, X, y, x, y, x, y, X, Y, X],
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := ACReach.invL _ _
    _ = ([x, y, x, Y, X, Y, X] ++ [Y, x, y],
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := by rw [h5_inv_art]
    _ ∼ ([Y, x, y] ++ [x, y, x, Y, X, Y, X],
         pow Y (m + 2) ++ [x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) := ac_rotL _ _ _
    _ = (artR, pow Y (m + 1) ++ ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x])) := by rw [h_r1_final]; rfl
    _ ∼ (artR, ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x]) ++ pow Y (m + 1)) := ac_rotR _ _ _
    _ = (artR, [Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1)) := by simp [List.append_assoc]

-- Step 1B (2 setup mults): -> (artR, y^m ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y, x, Y, X, Y, X])
theorem p5_stage2_setup (m : Nat) :
    (artR, [Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1)) ∼
    (artR, pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) := by
  have hinv_art : inv artR = [x, y, x, y, X, Y, X, Y, X, y] := rfl
  -- Mult 6: mulRR_inv artR:
  --   ([Y,x,y,x,Y,X,Y,X] ++ y^{m+1} ++ [x] ++ Y^{m+1}) ++ [x,y,x,y,X,Y,X,Y,X,y]
  --   Rotate [y] to front -> [y, Y] cancels -> [x, y, x, Y, X, Y, X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y, X, Y, X]
  --   Rotate [x, y, x] to end -> [Y, X, Y, X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y, X, Y, X, x, y, x]
  --   Cancel [X, x] -> [Y, X, Y, X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y, X, Y, y, x]
  --   Cancel [Y, y] -> [Y, X, Y, X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y, X, x]
  --   Cancel [X, x] -> [Y, X, Y, X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y]!!
  -- Mult 7: rotate artR -> artR2 = [x, Y, X, Y, X, Y, x, y, x, y]; mulRR artR2:
  --   ([Y, X, Y, X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y]) ++ [x, Y, X, Y, X, Y, x, y, x, y]
  --   Rotate [Y, x, y, x, y] to front -> wait: rotate [Y, X, Y, X] to end?
  --   Look at trace mult#07: [Y,X,Y,X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x,y,x,y,X,Y,x,Y,X,Y,X,Y,x,y,x,y]
  --   rot_right(1, 5): moves [Y, x, y, x, y] to front!
  --     [Y, x, y, x, y] ++ [Y, X, Y, X] ++ y^{m+1} ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y, x, Y, X, Y, X]
  --     Wait: y Y cancels -> [Y, x, y, x, X, Y, X] -> x X cancels -> [Y, x, y, Y, X] -> y Y cancels -> [Y, x, X] -> x X cancels -> [Y]!!
  --     And [Y] ++ y^{m+1} = y^m!!
  --     SO IT COLLAPSES TO: y^m ++ [x] ++ Y^{m+1} ++ [x, y, x, y, X, Y, x, Y, X, Y, X]!! (5 cancellations in a row!!)
  have hm6_rot : [y] ++ ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) ≈ᶠ
      [x, y, x] ++ ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) := by
    calc [y] ++ ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X])
      _ = [] ++ [y, Y] ++ ([x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [] ++ ([x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) :=
        feq_cancel_mid [] _ y
      _ = [x, y, x] ++ ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) := by
        simp [List.append_assoc]
  have hm6_red : ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) ++ [x, y, x] ≈ᶠ
      [Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] := by
    have hc : [X, Y, X] ++ [x, y, x] ≈ᶠ [] := feq_inv_right [X, Y, X]
    calc ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) ++ [x, y, x]
      _ = ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y]) ++ ([X, Y, X] ++ [x, y, x]) := by
        simp [List.append_assoc]
      _ ≈ᶠ ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y]) ++ [] := feq_app_left _ hc
      _ = [Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] := by simp
  have hm7_red : [Y, x, y, x, y] ++ ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) ≈ᶠ
      pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X] := by
    have hc : [x, y, x, y] ++ [Y, X, Y, X] ≈ᶠ [] := feq_inv_right [x, y, x, y]
    calc [Y, x, y, x, y] ++ ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X])
      _ = [Y] ++ ([x, y, x, y] ++ [Y, X, Y, X]) ++ (pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [Y] ++ [] ++ (pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) :=
        feq_app_right _ (feq_app_left [Y] hc)
      _ = [] ++ [Y, y] ++ (pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) := by
        simp [pow, List.append_assoc]
      _ ≈ᶠ [] ++ (pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) :=
        feq_cancel_mid_bar [] _ y
      _ = pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X] := rfl
  have hart12 : artR = [Y, x, y, x, y] ++ [x, Y, X, Y, X] := rfl
  have hart21 : artR2 = [x, Y, X, Y, X] ++ [Y, x, y, x, y] := rfl
  calc (artR, [Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1))
    _ ∼ (artR, ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1)) ++ inv artR) := ac_mulRR_inv _ _
    _ = (artR, ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) ++ [y]) := by
      rw [hinv_art]; simp [List.append_assoc]
    _ ∼ (artR, [y] ++ ([Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X])) :=
      ac_rotR _ _ _
    _ ∼ (artR, [x, y, x] ++ ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X])) :=
      ac_feqR _ hm6_rot
    _ ∼ (artR, ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, X, Y, X]) ++ [x, y, x]) :=
      ac_rotR _ _ _
    _ ∼ (artR, [Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y]) := ac_feqR _ hm6_red
    _ = ([Y, x, y, x, y] ++ [x, Y, X, Y, X], [Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y]) := by
      rw [hart12]
    _ ∼ ([x, Y, X, Y, X] ++ [Y, x, y, x, y], [Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y]) :=
      ac_rotL _ _ _
    _ = (artR2, [Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y]) := by rw [← hart21]
    _ ∼ (artR2, ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y]) ++ artR2) := ac_mulRR _ _
    _ = (artR2, ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) ++ [Y, x, y, x, y]) := by
      simp [artR2, List.append_assoc]
    _ ∼ (artR2, [Y, x, y, x, y] ++ ([Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X])) :=
      ac_rotR _ _ _
    _ ∼ (artR2, pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) := ac_feqR _ hm7_red
    _ = ([x, Y, X, Y, X] ++ [Y, x, y, x, y], pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) := by
      rw [hart21]
    _ ∼ ([Y, x, y, x, y] ++ [x, Y, X, Y, X], pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) :=
      ac_rotL _ _ _
    _ = (artR, pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) := by rw [← hart12]

-- Step 1C (Loop 1 — Artin intertwining (Y X Y X) y = x (Y X Y X), m steps):
theorem p5_loop1_step (m : Nat) (k d : Nat) :
    (artR, pow y (d + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X]) ∼
    (artR, pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (k + 1) ++ [Y, X, Y, X]) := by
  have hm : (pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X, y]) ++ artR ≈ᶠ
      pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (k + 1) ++ [Y, X, Y, X] := by
    have hc : [Y, X, Y, X, y] ++ [Y, x, y, x, y] ≈ᶠ [] := feq_inv_right [Y, X, Y, X, y]
    calc (pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X, y]) ++ artR
      _ = (pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k) ++
          ([Y, X, Y, X, y] ++ [Y, x, y, x, y]) ++ [x, Y, X, Y, X] := by simp [artR, List.append_assoc]
      _ ≈ᶠ (pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k) ++ [] ++ [x, Y, X, Y, X] :=
        feq_app_right _ (feq_app_left _ hc)
      _ = pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (k + 1) ++ [Y, X, Y, X] := by
        rw [pow_succ_right x k]; simp [List.append_assoc]
  calc (artR, pow y (d + 1) ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X])
    _ = (artR, [y] ++ (pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X])) := by
      simp [pow, List.append_assoc]
    _ ∼ (artR, (pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X]) ++ [y]) := ac_rotR _ _ _
    _ = (artR, pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X, y]) := by
      simp [List.append_assoc]
    _ ∼ (artR, (pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X, y]) ++ artR) := ac_mulRR _ _
    _ ∼ (artR, pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (k + 1) ++ [Y, X, Y, X]) := ac_feqR _ hm

theorem p5_loop1 (m : Nat) : ∀ d k,
    (artR, pow y d ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x k ++ [Y, X, Y, X]) ∼
    (artR, [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (k + d) ++ [Y, X, Y, X]) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have h1 := p5_loop1_step m k d'
    have h2 := ih (k + 1)
    have hadd : k + 1 + d' = k + (d' + 1) := by omega
    rw [hadd] at h2
    exact ACReach.trans h1 h2

-- Step 1D (Loop 2 — Convert Y^{m+1} -> X^{m+1} via artR3 = [x,y,x,y,x,Y,X,Y,X,Y], m+2 steps):
--   Invariant: (artR3, pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X])
--   Wait: starting state after loop1 + rot_left 1 ([x] to right):
--     pow Y (m+1) ++ [x, y, x, y, X, Y] ++ pow x (m+1) ++ [Y, X, Y, X, x] -> cancel [X, x] ->
--     pow Y (m+1) ++ [x, y, x, y, X, Y] ++ pow x (m+1) ++ [Y, X, Y]!!
--   First mult (by inv(artR3) = [y, x, y, x, y, X, Y, X, Y, X]):
--     (pow Y (m+1) ++ [x,y,x,y,X,Y] ++ pow x (m+1) ++ [Y, X, Y]) ++ [y, x, y, x, y, X, Y, X, Y, X]
--     Wait: [Y, X, Y] ++ [y, x, y] cancels!! Leaving [x, y, X, Y, X, Y, X]!
--     So after 1st mult:
--     pow Y (m+1) ++ [x, y, x, y, X, Y] ++ pow x (m+2) ++ [y, X, Y, X, Y, X]!
--     Now each of the remaining (m+1) steps rotates [Y] from front to end, giving [X, Y, X, Y, X, Y]:
--       mult by inv(artR3) = [y, x, y, x, y, X, Y, X, Y, X]:
--       [Y, X, Y, X, Y] ++ [y, x, y, x, y] cancels!! Leaving [X, Y, X, Y, X] -> adds ONE [X] before [Y, X, Y, X]!!
--     SO AFTER ALL (m+1) STEPS:
--     [x, y, x, y, X, Y] ++ pow x (m+2) ++ [y] ++ pow X (m+2) ++ [Y, X, Y, X]!!
--     Rotate [Y, X, Y, X] to front -> [Y, X, Y, X, x, y, x, y, X, Y] ++ pow x (m+2) ++ [y] ++ pow X (m+2)!
--     Cancel [Y, X, Y, X] ++ [x, y, x, y] = []!!
--     Leaving [X, Y] ++ pow x (m+2) ++ [y] ++ pow X (m+2)!!
--     Invert -> pow x (m+2) ++ [Y] ++ pow X (m+2) ++ [y, x] -> rotate -> [Y] ++ pow X (m+2) ++ [y] ++ pow x (m+3)!!
--     EXACT MATCH FOR Mx(m + 2)!!
theorem p5_loop2_step (m d k : Nat) :
    (artR3, pow Y (d + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X]) ∼
    (artR3, pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (k + 1) ++ [Y, X, Y, X]) := by
  have hinv3 : inv artR3 = [y, x, y, x, y, X, Y, X, Y, X] := rfl
  have hm : (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X, Y]) ++
      [y, x, y, x, y, X, Y, X, Y, X] ≈ᶠ
      pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (k + 1) ++ [Y, X, Y, X] := by
    have hc : [Y, X, Y, X, Y] ++ [y, x, y, x, y] ≈ᶠ [] := feq_inv_right [Y, X, Y, X, Y]
    calc (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X, Y]) ++
          [y, x, y, x, y, X, Y, X, Y, X]
      _ = (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k) ++
          ([Y, X, Y, X, Y] ++ [y, x, y, x, y]) ++ [X, Y, X, Y, X] := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k) ++ [] ++ [X, Y, X, Y, X] :=
        feq_app_right _ (feq_app_left _ hc)
      _ = pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (k + 1) ++ [Y, X, Y, X] := by
        rw [pow_succ_right X k]; simp [List.append_assoc]
  calc (artR3, pow Y (d + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X])
    _ = (artR3, [Y] ++ (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X])) := by
      simp [pow, List.append_assoc]
    _ ∼ (artR3, (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X]) ++ [Y]) := ac_rotR _ _ _
    _ = (artR3, pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X, Y]) := by
      simp [List.append_assoc]
    _ ∼ (artR3, (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X, Y]) ++ inv artR3) :=
      ac_mulRR_inv _ _
    _ = (artR3, (pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X, Y]) ++
          [y, x, y, x, y, X, Y, X, Y, X]) := by rw [hinv3]
    _ ∼ (artR3, pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (k + 1) ++ [Y, X, Y, X]) := ac_feqR _ hm

theorem p5_loop2 (m : Nat) : ∀ d k,
    (artR3, pow Y d ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X k ++ [Y, X, Y, X]) ∼
    (artR3, [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (k + d) ++ [Y, X, Y, X]) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have h1 := p5_loop2_step m d' k
    have h2 := ih (k + 1)
    have hadd : k + 1 + d' = k + (d' + 1) := by omega
    rw [hadd] at h2
    exact ACReach.trans h1 h2

/-- **Conjecture 4.3 (b) Right Leg (ALL n ≥ 2):**
    P_5(n) = MS(n, X y x^2 y X^2) ∼ M_x(n) = ⟨Y X^n y x^{n+1}, (YX)^2 Y (xy)^2 x⟩ for ALL n ≥ 2! -/
theorem conjecture_4_3_b_p5_mx (n : Nat) (hn : n ≥ 2) : P5 n ∼ Mx n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hinv3 : inv artR3 = [y, x, y, x, y, X, Y, X, Y, X] := rfl
  have hart13 : artR = [Y] ++ [x, y, x, y, x, Y, X, Y, X] := rfl
  have hart31 : artR3 = [x, y, x, y, x, Y, X, Y, X] ++ [Y] := rfl
  have hloop1 := p5_loop1 m m 1
  have h1m : 1 + m = m + 1 := by omega
  rw [h1m] at hloop1
  have hcx : (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y, X]) ++ [x] ≈ᶠ
      pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y] := by
    calc (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y, X]) ++ [x]
      _ = (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y]) ++ [X, x] ++ [] := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y]) ++ [] := feq_cancel_mid_bar _ [] x
      _ = pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y] := by simp
  have hfirst2 : (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y]) ++ [y, x, y, x, y, X, Y, X, Y, X] ≈ᶠ
      pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X 1 ++ [Y, X, Y, X] := by
    have hc : [Y, X, Y] ++ [y, x, y] ≈ᶠ [] := feq_inv_right [Y, X, Y]
    calc (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y]) ++ [y, x, y, x, y, X, Y, X, Y, X]
      _ = (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1)) ++ ([Y, X, Y] ++ [y, x, y]) ++ [x, y, X, Y, X, Y, X] := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1)) ++ [] ++ [x, y, X, Y, X, Y, X] :=
        feq_app_right _ (feq_app_left _ hc)
      _ = pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X 1 ++ [Y, X, Y, X] := by
        rw [pow_succ_right x (m + 1)]; simp [pow, List.append_assoc]
  have hloop2 := p5_loop2 m (m + 1) 1
  have h1m2 : 1 + (m + 1) = m + 2 := by omega
  rw [h1m2] at hloop2
  have hfin_red : [Y, X, Y, X] ++ ([x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2)) ≈ᶠ
      [X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2) := by
    have hc : [Y, X, Y, X] ++ [x, y, x, y] ≈ᶠ [] := feq_inv_right [Y, X, Y, X]
    calc [Y, X, Y, X] ++ ([x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2))
      _ = ([Y, X, Y, X] ++ [x, y, x, y]) ++ ([X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2)) := by
        simp [List.append_assoc]
      _ ≈ᶠ [] ++ ([X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2)) := feq_app_right _ hc
      _ = [X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2) := rfl
  have hfin_inv : inv ([X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2)) =
      pow x (m + 2) ++ ([Y] ++ pow X (m + 2) ++ [y, x]) := by
    simp [inv_append, List.append_assoc]
  have hfin_rot : ([Y] ++ pow X (m + 2) ++ [y, x]) ++ pow x (m + 2) =
      [Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 3) := by
    simp [pow, List.append_assoc]
  have hart3_mx : artR3 = [x, y, x, y, x] ++ [Y, X, Y, X, Y] := rfl
  have hmx_r1 : [Y, X, Y, X, Y] ++ [x, y, x, y, x] = (Mx (m + 2)).2 := rfl
  calc P5 (m + 2)
    _ ∼ (artR, [Y, x, y, x, Y, X, Y, X] ++ pow y (m + 1) ++ [x] ++ pow Y (m + 1)) := p5_stage1 m
    _ ∼ (artR, pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y, x, Y, X, Y, X]) := p5_stage2_setup m
    _ = (artR, pow y m ++ [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x 1 ++ [Y, X, Y, X]) := by
      simp [pow, List.append_assoc]
    _ ∼ (artR, [x] ++ pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y, X]) := hloop1
    _ = ([Y] ++ [x, y, x, y, x, Y, X, Y, X],
         [x] ++ (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y, X])) := by
      rw [hart13]; simp [List.append_assoc]
    _ ∼ ([x, y, x, y, x, Y, X, Y, X] ++ [Y],
         [x] ++ (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y, X])) := ac_rotL _ _ _
    _ = (artR3, [x] ++ (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y, X])) := by rw [← hart31]
    _ ∼ (artR3, (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y, X]) ++ [x]) := ac_rotR _ _ _
    _ ∼ (artR3, pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y]) := ac_feqR _ hcx
    _ ∼ (artR3, (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y]) ++ inv artR3) := ac_mulRR_inv _ _
    _ = (artR3, (pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 1) ++ [Y, X, Y]) ++
         [y, x, y, x, y, X, Y, X, Y, X]) := by rw [hinv3]
    _ ∼ (artR3, pow Y (m + 1) ++ [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X 1 ++ [Y, X, Y, X]) :=
      ac_feqR _ hfirst2
    _ ∼ (artR3, [x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2) ++ [Y, X, Y, X]) := hloop2
    _ = (artR3, ([x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2)) ++ [Y, X, Y, X]) := by
      simp [List.append_assoc]
    _ ∼ (artR3, [Y, X, Y, X] ++ ([x, y, x, y, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2))) := ac_rotR _ _ _
    _ ∼ (artR3, [X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2)) := ac_feqR _ hfin_red
    _ ∼ (artR3, inv ([X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 2))) := ac_invR _ _
    _ = (artR3, pow x (m + 2) ++ ([Y] ++ pow X (m + 2) ++ [y, x])) := by rw [hfin_inv]
    _ ∼ (artR3, ([Y] ++ pow X (m + 2) ++ [y, x]) ++ pow x (m + 2)) := ac_rotR _ _ _
    _ = ([x, y, x, y, x] ++ [Y, X, Y, X, Y], [Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 3)) := by
      rw [hfin_rot, hart3_mx]
    _ ∼ ([Y, X, Y, X, Y] ++ [x, y, x, y, x], [Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 3)) := ac_rotL _ _ _
    _ ∼ ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 3), [Y, X, Y, X, Y] ++ [x, y, x, y, x]) := ACReach.swap _ _
    _ = Mx (m + 2) := by rw [hmx_r1]; rfl

#print axioms conjecture_4_3_b_p5_mx

-- ============================================================================
-- LEG 2 (Left Leg): P2(n) ~ Mx(n) for ALL n >= 2!
--   Write n = m + 2 (m : Nat).
--   Together with conjecture_4_3_b_p5_mx, this proves Conjecture 4.3 (b):
--     P2(n) ~ P5(n) for ALL n >= 2, completing 100% of Conjecture 4.3!
-- ============================================================================

theorem ac_conjR_word (w a b : Word) : (a, b) ∼ (a, w ++ b ++ inv w) :=
  ACReach.trans (ACReach.swap a b)
    (ACReach.trans (ac_conjL_word w b a) (ACReach.swap (w ++ b ++ inv w) a))

theorem feq_wpow_cancel_eq (u : Word) (n : Nat) : wpow u n ++ wpow (inv u) n ≈ᶠ [] := by
  rw [← inv_wpow]; exact feq_inv_right (wpow u n)

theorem feq_wpow_inv_cancel_eq (u : Word) (n : Nat) : wpow (inv u) n ++ wpow u n ≈ᶠ [] := by
  rw [← inv_wpow]; exact feq_inv_left (wpow u n)

def q0 : Word := [X, Y, x, x, Y, X, X]
def q1 : Word := [Y, x, x, Y, X, X, X]
def q2 : Word := [x, Y, X, X, X, Y, x]
def q3 : Word := [Y, X, X, X, Y, x, x]

-- Loop A1a: peel y^d while building (YX)^{k+1} using q3
theorem p2_loopA1a_step (m d k : Nat) :
    (q3, [X, X] ++ pow y (d + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1)) ∼
    (q3, [X, X] ++ pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 2)) := by
  have hred : [X, X, Y, x, x] ++ ([X, X] ++ pow y (d + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X]) ≈ᶠ
      [X, X] ++ pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 2) := by
    have hc : [x, x] ++ [X, X] ≈ᶠ [] := feq_inv_right [x, x]
    calc [X, X, Y, x, x] ++ ([X, X] ++ pow y (d + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X])
      _ = [X, X, Y] ++ ([x, x] ++ [X, X]) ++ ([y] ++ pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X]) := by
        simp [pow, List.append_assoc]
      _ ≈ᶠ [X, X, Y] ++ [] ++ ([y] ++ pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X]) :=
        feq_app_right _ (feq_app_left _ hc)
      _ = [X, X] ++ [Y, y] ++ (pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [X, X] ++ (pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X]) :=
        feq_cancel_mid_bar [X, X] _ y
      _ = [X, X] ++ pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 2) := by
        rw [wpow_succ_right [Y, X] (k + 1)]; simp [List.append_assoc]
  calc (q3, [X, X] ++ pow y (d + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1))
    _ ∼ (q3, ([X, X] ++ pow y (d + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1)) ++ q3) :=
      ac_mulRR _ _
    _ = (q3, ([X, X] ++ pow y (d + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X]) ++ [X, X, Y, x, x]) := by
      simp [q3, List.append_assoc]
    _ ∼ (q3, [X, X, Y, x, x] ++ ([X, X] ++ pow y (d + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1) ++ [Y, X])) :=
      ac_rotR _ _ _
    _ ∼ (q3, [X, X] ++ pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 2)) :=
      ac_feqR _ hred

theorem p2_loopA1a (m : Nat) : ∀ d k,
    (q3, [X, X] ++ pow y d ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + 1)) ∼
    (q3, [X, X] ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (k + d + 1)) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have h1 := p2_loopA1a_step m d' k
    have h2 := ih (k + 1)
    have ha : k + 1 + d' + 1 = k + (d' + 1) + 1 := by omega
    rw [ha] at h2
    exact ACReach.trans h1 h2

-- Loop A1b: peel Y^d while building (xy)^{k+2} using inv q1
theorem p2_loopA1b_step (m d k : Nat) :
    (q1, pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2) ++ [X, X]) ∼
    (q1, pow Y (d + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) := by
  have hinv1 : inv q1 = [x, x, x, y, X, X, y] := rfl
  have hmul : (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2) ++ [X, X]) ++ [x, x, x, y, X, X, y] ≈ᶠ
      (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) ++ [y] := by
    have hc : [X, X] ++ [x, x] ≈ᶠ [] := feq_inv_right [X, X]
    calc (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2) ++ [X, X]) ++ [x, x, x, y, X, X, y]
      _ = (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2)) ++ ([X, X] ++ [x, x]) ++ [x, y, X, X, y] := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2)) ++ [] ++ [x, y, X, X, y] :=
        feq_app_right _ (feq_app_left _ hc)
      _ = (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) ++ [y] := by
        rw [wpow_succ_right [x, y] (k + 2)]; simp [List.append_assoc]
  have hrot : [y] ++ (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) ≈ᶠ
      pow Y (d + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X] := by
    calc [y] ++ (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X])
      _ = [] ++ [y, Y] ++ (pow Y (d + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) := by
        simp [pow, List.append_assoc]
      _ ≈ᶠ [] ++ (pow Y (d + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) :=
        feq_cancel_mid [] _ y
      _ = pow Y (d + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X] := rfl
  calc (q1, pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2) ++ [X, X])
    _ ∼ (q1, (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2) ++ [X, X]) ++ inv q1) := ac_mulRR_inv _ _
    _ = (q1, (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2) ++ [X, X]) ++ [x, x, x, y, X, X, y]) := by
      rw [hinv1]
    _ ∼ (q1, (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) ++ [y]) := ac_feqR _ hmul
    _ ∼ (q1, [y] ++ (pow Y (d + 2) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X])) := ac_rotR _ _ _
    _ ∼ (q1, pow Y (d + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 3) ++ [X, X]) := ac_feqR _ hrot

theorem p2_loopA1b (m : Nat) : ∀ d k,
    (q1, pow Y (d + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + 2) ++ [X, X]) ∼
    (q1, pow Y 1 ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (k + d + 2) ++ [X, X]) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have h1 := p2_loopA1b_step m d' k
    have h2 := ih (k + 1)
    have ha : k + 1 + d' + 2 = k + (d' + 1) + 2 := by omega
    rw [ha] at h2
    exact ACReach.trans h1 h2

-- Station 1 definition
def st1_r0 (m : Nat) : Word := wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 2)
def st1_r1 (m : Nat) : Word := [x] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y, x]

-- Stage A1: P2(m+2) ~ (st1_r0 m, st1_r1 m)
theorem p2_stageA1 (m : Nat) : P2 (m + 2) ∼ (st1_r0 m, st1_r1 m) := by
  have hinv1 : inv q1 = [x, x, x, y, X, X, y] := rfl
  have hm1 : (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++ q0 ≈ᶠ
      pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X] := by
    have hp : pow y (m + 2) = pow y (m + 1) ++ [y] := pow_succ_right y (m + 1)
    calc (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++ q0
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [y]) ++ [x, X] ++ [Y, x, x, Y, X, X] := by
        rw [hp]; simp [q0, List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [y]) ++ [Y, x, x, Y, X, X] := feq_cancel_mid _ _ x
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 1)) ++ [y, Y] ++ [x, x, Y, X, X] := by simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 1)) ++ [x, x, Y, X, X] := feq_cancel_mid _ _ y
      _ = pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X] := by simp [List.append_assoc]
  have hm2 : (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X]) ++ [x, x, x, y, X, X, y] ≈ᶠ
      (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ++ [y] := by
    have hc : [X, X] ++ [x, x] ≈ᶠ [] := feq_inv_right [X, X]
    calc (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X]) ++ [x, x, x, y, X, X, y]
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y]) ++ ([X, X] ++ [x, x]) ++ [x, y, X, X, y] := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y]) ++ [] ++ [x, y, X, X, y] :=
        feq_app_right _ (feq_app_left _ hc)
      _ = (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ++ [y] := by simp [List.append_assoc]
  have hr2 : [y] ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ≈ᶠ
      pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X] := by
    calc [y] ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X])
      _ = [] ++ [y, Y] ++ (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) := by
        simp [pow, List.append_assoc]
      _ ≈ᶠ [] ++ (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) := feq_cancel_mid [] _ y
      _ = pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X] := rfl
  have hm3 : (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ++ [x, x, x, y, X, X, y] ≈ᶠ
      (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) ++ [y] := by
    have hc : [X, X] ++ [x, x] ≈ᶠ [] := feq_inv_right [X, X]
    calc (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ++ [x, x, x, y, X, X, y]
      _ = (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y]) ++ ([X, X] ++ [x, x]) ++ [x, y, X, X, y] := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y]) ++ [] ++ [x, y, X, X, y] :=
        feq_app_right _ (feq_app_left _ hc)
      _ = (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) ++ [y] := by simp [List.append_assoc]
  have hr3 : [y] ++ (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) ≈ᶠ
      pow Y (m + 1) ++ ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) := by
    calc [y] ++ (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X])
      _ = [] ++ [y, Y] ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) := by
        simp [pow, List.append_assoc]
      _ ≈ᶠ [] ++ (pow Y (m + 1) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) := feq_cancel_mid [] _ y
      _ = pow Y (m + 1) ++ ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) := by simp [List.append_assoc]
  have hm4 : [X, X, Y, x] ++ ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X]) ≈ᶠ
      [X, X] ++ pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] 1 := by
    calc [X, X, Y, x] ++ ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X])
      _ = [X, X, Y] ++ [x, X] ++ ([y] ++ pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X]) := by
        simp [pow, List.append_assoc]
      _ ≈ᶠ [X, X, Y] ++ ([y] ++ pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X]) :=
        feq_cancel_mid [X, X, Y] _ x
      _ = [X, X] ++ [Y, y] ++ (pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [X, X] ++ (pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X]) :=
        feq_cancel_mid_bar [X, X] _ y
      _ = [X, X] ++ pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] 1 := by
        simp [wpow]
  have hloopA := p2_loopA1a m m 0
  simp only [Nat.zero_add] at hloopA
  have hcancelXX : [X, X] ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1) ≈ᶠ
      [Y, x, y, x, y, X, X] ++ (pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1)) := by
    have hc : [X, X] ++ [x, x] ≈ᶠ [] := feq_inv_right [X, X]
    calc [X, X] ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1)
      _ = ([X, X] ++ [x, x]) ++ ([Y, x, y, x, y, X, X] ++ (pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1))) := by
        simp [List.append_assoc]
      _ ≈ᶠ [] ++ ([Y, x, y, x, y, X, X] ++ (pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1))) := feq_app_right _ hc
      _ = [Y, x, y, x, y, X, X] ++ (pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1)) := rfl
  have hloopB := p2_loopA1b m m 0
  simp only [Nat.zero_add] at hloopB
  have hinv_st1 : inv (pow Y 1 ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (m + 2) ++ [X, X]) =
      [x] ++ ([x] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y]) := by
    have h1 : inv [x, y] = [Y, X] := rfl
    have h2 : inv [Y, X] = [x, y] := rfl
    simp [pow, inv_append, h1, h2, List.append_assoc]
  have hm5_mul : q0 ++ st1_r1 m ≈ᶠ
      ([X, Y, x, x, Y, X] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1)) ++ [X, y, x] := by
    calc q0 ++ st1_r1 m
      _ = [X, Y, x, x, Y, X] ++ [X, x] ++ (wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y, x]) := by
        simp [q0, st1_r1, List.append_assoc]
      _ ≈ᶠ [X, Y, x, x, Y, X] ++ (wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y, x]) :=
        feq_cancel_mid_bar [X, Y, x, x, Y, X] _ x
      _ = ([X, Y, x, x, Y, X] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1)) ++ [X, y, x] := by
        simp [List.append_assoc]
  have hm5_rot : [X, y, x] ++ ([X, Y, x, x, Y, X] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1)) ≈ᶠ
      [x] ++ (wpow [Y, X] (m + 3) ++ [y] ++ wpow [x, y] (m + 1)) := by
    have hc : [X, y, x] ++ [X, Y, x] ≈ᶠ [] := feq_inv_right [X, y, x]
    calc [X, y, x] ++ ([X, Y, x, x, Y, X] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1))
      _ = ([X, y, x] ++ [X, Y, x]) ++ ([x] ++ ([Y, X] ++ wpow [Y, X] (m + 2)) ++ [y] ++ wpow [x, y] (m + 1)) := by
        simp [List.append_assoc]
      _ ≈ᶠ [] ++ ([x] ++ ([Y, X] ++ wpow [Y, X] (m + 2)) ++ [y] ++ wpow [x, y] (m + 1)) := feq_app_right _ hc
      _ = [x] ++ (wpow [Y, X] (m + 3) ++ [y] ++ wpow [x, y] (m + 1)) := by simp [wpow, List.append_assoc]
  have hyx_shift : ∀ k, [y] ++ wpow [x, y] k ++ [x] = wpow [y, x] (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      calc [y] ++ wpow [x, y] (j + 1) ++ [x]
        _ = [y, x] ++ ([y] ++ wpow [x, y] j ++ [x]) := by simp [wpow]
        _ = [y, x] ++ wpow [y, x] (j + 1) := by rw [ih]
        _ = wpow [y, x] (j + 2) := rfl
  have hst1_r0_eq : (wpow [Y, X] (m + 3) ++ [y] ++ wpow [x, y] (m + 1)) ++ [x] = st1_r0 m := by
    calc (wpow [Y, X] (m + 3) ++ [y] ++ wpow [x, y] (m + 1)) ++ [x]
      _ = wpow [Y, X] (m + 3) ++ ([y] ++ wpow [x, y] (m + 1) ++ [x]) := by simp [List.append_assoc]
      _ = wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 2) := by rw [hyx_shift (m + 1)]
      _ = st1_r0 m := rfl
  have hq0_rot1 : ([X, X] ++ [X, Y, x, x, Y]) = [X, X, X, Y, x, x, Y] := rfl
  have hq0_rot2 : [X, Y, x, x, Y] ++ [X, X] = q0 := rfl
  have hq01_a : [X] ++ [Y, x, x, Y, X, X] = q0 := rfl
  have hq01_b : [Y, x, x, Y, X, X] ++ [X] = q1 := rfl
  have hq12_a : [Y, x] ++ [x, Y, X, X, X] = q1 := rfl
  have hq12_b : [x, Y, X, X, X] ++ [Y, x] = q2 := rfl
  have hq23_a : [x] ++ [Y, X, X, X, Y, x] = q2 := rfl
  have hq23_b : [Y, X, X, X, Y, x] ++ [x] = q3 := rfl
  have hq31_a : [Y, X, X, X] ++ [Y, x, x] = q3 := rfl
  have hq31_b : [Y, x, x] ++ [Y, X, X, X] = q1 := rfl
  have hq10_a : [Y, x, x, Y, X, X] ++ [X] = q1 := rfl
  have hq10_b : [X] ++ [Y, x, x, Y, X, X] = q0 := rfl
  calc P2 (m + 2)
    _ ∼ ([X, X, X, Y, x, x, Y], r0 (m + 2)) := ACReach.swap _ _
    _ = ([X, X] ++ [X, Y, x, x, Y], ([X] ++ pow y (m + 2) ++ [x]) ++ pow Y (m + 3)) := by
      simp [r0, List.append_assoc]
    _ ∼ (q0, ([X] ++ pow y (m + 2) ++ [x]) ++ pow Y (m + 3)) := by
      simpa [hq0_rot2] using ac_rotL [X, X] [X, Y, x, x, Y] (([X] ++ pow y (m + 2) ++ [x]) ++ pow Y (m + 3))
    _ ∼ (q0, pow Y (m + 3) ++ ([X] ++ pow y (m + 2) ++ [x])) := ac_rotR _ _ _
    _ = (q0, pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) := by simp [List.append_assoc]
    _ ∼ (q0, (pow Y (m + 3) ++ [X] ++ pow y (m + 2) ++ [x]) ++ q0) := ac_mulRR _ _
    _ ∼ (q0, pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X]) := ac_feqR _ hm1
    _ ∼ (q1, pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X]) := by
      rw [← hq01_a, ← hq01_b]; exact ac_rotL _ _ _
    _ ∼ (q1, (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X]) ++ inv q1) := ac_mulRR_inv _ _
    _ = (q1, (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, X, X]) ++ [x, x, x, y, X, X, y]) := by rw [hinv1]
    _ ∼ (q1, (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ++ [y]) := ac_feqR _ hm2
    _ ∼ (q1, [y] ++ (pow Y (m + 3) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X])) := ac_rotR _ _ _
    _ ∼ (q1, pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) := ac_feqR _ hr2
    _ ∼ (q1, (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ++ inv q1) := ac_mulRR_inv _ _
    _ = (q1, (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, X, X]) ++ [x, x, x, y, X, X, y]) := by rw [hinv1]
    _ ∼ (q1, (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) ++ [y]) := ac_feqR _ hm3
    _ ∼ (q1, [y] ++ (pow Y (m + 2) ++ [X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X])) := ac_rotR _ _ _
    _ ∼ (q1, pow Y (m + 1) ++ ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X])) := ac_feqR _ hr3
    _ ∼ (q1, ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) ++ pow Y (m + 1)) := ac_rotR _ _ _
    _ ∼ (q2, ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) ++ pow Y (m + 1)) := by
      rw [← hq12_a, ← hq12_b]; exact ac_rotL _ _ _
    _ ∼ (q2, (([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X]) ++ pow Y (m + 1)) ++ q2) := ac_mulRR _ _
    _ = (q2, ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X]) ++ [X, X, Y, x]) := by
      simp [q2, List.append_assoc]
    _ ∼ (q2, [X, X, Y, x] ++ ([X] ++ pow y (m + 1) ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x, Y, X])) := ac_rotR _ _ _
    _ ∼ (q2, [X, X] ++ pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] 1) := ac_feqR _ hm4
    _ ∼ (q3, [X, X] ++ pow y m ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] 1) := by
      rw [← hq23_a, ← hq23_b]; exact ac_rotL _ _ _
    _ ∼ (q3, [X, X] ++ [x, x, Y, x, y, x, y, X, X] ++ pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1)) := hloopA
    _ ∼ (q3, [Y, x, y, x, y, X, X] ++ (pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1))) := ac_feqR _ hcancelXX
    _ ∼ (q3, (pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1)) ++ [Y, x, y, x, y, X, X]) := ac_rotR _ _ _
    _ = (q3, pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] 2 ++ [X, X]) := by
      simp [wpow, List.append_assoc]
    _ ∼ (q1, pow Y (m + 1) ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] 2 ++ [X, X]) := by
      rw [← hq31_a, ← hq31_b]; exact ac_rotL _ _ _
    _ ∼ (q1, pow Y 1 ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (m + 2) ++ [X, X]) := hloopB
    _ ∼ (q1, inv (pow Y 1 ++ [x] ++ wpow [Y, X] (m + 1) ++ [Y] ++ wpow [x, y] (m + 2) ++ [X, X])) := ac_invR _ _
    _ = (q1, [x] ++ ([x] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y])) := by rw [hinv_st1]
    _ ∼ (q1, ([x] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y]) ++ [x]) := ac_rotR _ _ _
    _ = (q1, st1_r1 m) := by simp [st1_r1, List.append_assoc]
    _ ∼ (q0, st1_r1 m) := by rw [← hq10_a, ← hq10_b]; exact ac_rotL _ _ _
    _ ∼ (q0 ++ st1_r1 m, st1_r1 m) := ACReach.mulRL _ _
    _ ∼ (([X, Y, x, x, Y, X] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1)) ++ [X, y, x], st1_r1 m) := ac_feqL hm5_mul _
    _ ∼ ([X, y, x] ++ ([X, Y, x, x, Y, X] ++ wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1)), st1_r1 m) := ac_rotL _ _ _
    _ ∼ ([x] ++ (wpow [Y, X] (m + 3) ++ [y] ++ wpow [x, y] (m + 1)), st1_r1 m) := ac_feqL hm5_rot _
    _ ∼ ((wpow [Y, X] (m + 3) ++ [y] ++ wpow [x, y] (m + 1)) ++ [x], st1_r1 m) := ac_rotL _ _ _
    _ = (st1_r0 m, st1_r1 m) := by rw [hst1_r0_eq]

-- Catalyst length-13 relator and its cyclic rotations
def catR  : Word := [x, y, x, Y, X, X, Y, X, X, Y, x, y, x]
def catR1 : Word := [y, x, Y, X, X, Y, X, X, Y, x, y, x, x]
def catR2 : Word := [X, Y, x, y, x, x, y, x, Y, X, X, Y, X]
def catR3 : Word := [Y, x, y, x, x, y, x, Y, X, X, Y, X, X]
def catR4 : Word := [x, Y, X, X, Y, X, X, Y, x, y, x, x, y]
def catR5 : Word := [y, x, x, y, x, Y, X, X, Y, X, X, Y, x]

theorem wpow_shift_ab (a b : Letter) (k : Nat) : [a] ++ wpow [b, a] k = wpow [a, b] k ++ [a] := by
  induction k with
  | zero => rfl
  | succ j ih =>
    calc [a] ++ wpow [b, a] (j + 1)
      _ = [a, b] ++ ([a] ++ wpow [b, a] j) := by simp [wpow]
      _ = [a, b] ++ (wpow [a, b] j ++ [a]) := by rw [ih]
      _ = wpow [a, b] (j + 1) ++ [a] := by simp [wpow]

theorem wpow_bracket_ab (a b : Letter) (k : Nat) : [a] ++ wpow [b, a] k ++ [b] = wpow [a, b] (k + 1) := by
  rw [wpow_shift_ab a b k, wpow_succ_right [a, b] k]; simp [List.append_assoc]

-- Stage A2a: Station 1 -> (catR, [X, X, Y, X] ++ wpow [y, x] (m+1) ++ wpow [Y, X] (m+1) ++ [Y, x, y, x, Y])
theorem p2_stageA2a (m : Nat) :
    (st1_r0 m, st1_r1 m) ∼
    (catR, [X, X, Y, X] ++ wpow [y, x] (m + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y]) := by
  have hinv_st1_r0 : inv (st1_r0 m) = wpow [X, Y] (m + 2) ++ wpow [x, y] (m + 3) := by
    have h1 : inv [y, x] = [X, Y] := rfl
    have h2 : inv [Y, X] = [x, y] := rfl
    simp [st1_r0, inv_append, h1, h2]
  have h_r1_rot : (wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y, x]) ++ [x] =
      wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x, x] := by
    calc (wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y, x]) ++ [x]
      _ = wpow [Y, X] (m + 2) ++ ([y] ++ wpow [x, y] (m + 1)) ++ [X, y, x, x] := by simp [List.append_assoc]
      _ = wpow [Y, X] (m + 2) ++ (wpow [y, x] (m + 1) ++ [y]) ++ [X, y, x, x] := by rw [wpow_shift_ab y x (m + 1)]
      _ = wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x, x] := by simp [List.append_assoc]
  have hm6 : (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x, x]) ++ (wpow [X, Y] (m + 2) ++ wpow [x, y] (m + 3)) ≈ᶠ
      (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) ++ wpow [x, y] (m + 2) := by
    have h1 : wpow [X, Y] (m + 2) = [X] ++ wpow [Y, X] (m + 1) ++ [Y] := (wpow_bracket_ab X Y (m + 1)).symm
    calc (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x, x]) ++ (wpow [X, Y] (m + 2) ++ wpow [x, y] (m + 3))
      _ = (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x]) ++ [x, X] ++
          (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ wpow [x, y] (m + 2)) := by
        rw [h1]; simp [wpow, List.append_assoc]
      _ ≈ᶠ (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x]) ++
          (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ wpow [x, y] (m + 2)) := feq_cancel_mid _ _ x
      _ = (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) ++ wpow [x, y] (m + 2) := by
        simp [List.append_assoc]
  have hm6_rot : wpow [x, y] (m + 2) ++ (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) ≈ᶠ
      wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y] := by
    have hc : wpow [x, y] (m + 2) ++ wpow [Y, X] (m + 2) ≈ᶠ [] := feq_wpow_inv_cancel_eq [Y, X] (m + 2)
    calc wpow [x, y] (m + 2) ++ (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y])
      _ = (wpow [x, y] (m + 2) ++ wpow [Y, X] (m + 2)) ++ (wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [] ++ (wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) := feq_app_right _ hc
      _ = wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y] := rfl
  have hm6_inv : inv (wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) =
      ([Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++ [Y] := by
    have h1 : inv [y, x] = [X, Y] := rfl
    have h2 : inv [Y, X] = [x, y] := rfl
    have h3 : [Y, X, y] ++ wpow [x, y] (m + 1) ++ [X, Y, x, Y] ++ wpow [X, Y] (m + 1) =
        ([Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++ [Y] := by
      calc [Y, X, y] ++ wpow [x, y] (m + 1) ++ [X, Y, x, Y] ++ wpow [X, Y] (m + 1)
        _ = [Y, X] ++ ([y] ++ wpow [x, y] (m + 1)) ++ [X, Y, x] ++ ([Y] ++ wpow [X, Y] (m + 1)) := by
          simp [List.append_assoc]
        _ = [Y, X] ++ (wpow [y, x] (m + 1) ++ [y]) ++ [X, Y, x] ++ (wpow [Y, X] (m + 1) ++ [Y]) := by
          rw [wpow_shift_ab y x (m + 1), wpow_shift_ab Y X (m + 1)]
        _ = ([Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++ [Y] := by
          simp [List.append_assoc]
    simp only [inv_append, inv_wpow, h1, h2]
    simpa [List.append_assoc] using h3
  have hst1_r0_split : st1_r0 m = wpow [Y, X] (m + 1) ++ ([Y, X, Y, X] ++ wpow [y, x] (m + 2)) := by
    have hsplit : wpow [Y, X] (m + 3) = wpow [Y, X] (m + 1) ++ [Y, X, Y, X] := by
      rw [wpow_succ_right [Y, X] (m + 2), wpow_succ_right [Y, X] (m + 1)]; simp [List.append_assoc]
    simp [st1_r0, hsplit, List.append_assoc]
  have hinv_r0_2 : inv ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1)) =
      wpow [x, y] (m + 1) ++ wpow [X, Y] (m + 2) ++ [x, y, x, y] := by
    have h1 : inv [y, x] = [X, Y] := rfl
    have h2 : inv [Y, X] = [x, y] := rfl
    simp [inv_append, h1, h2, List.append_assoc]
  have hm7 : ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++
      (wpow [x, y] (m + 1) ++ wpow [X, Y] (m + 2) ++ [x, y, x, y]) ≈ᶠ
      ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ++ ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, y]) := by
    have hc1 : wpow [Y, X] (m + 1) ++ wpow [x, y] (m + 1) ≈ᶠ [] := feq_wpow_cancel_eq [Y, X] (m + 1)
    calc ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++
          (wpow [x, y] (m + 1) ++ wpow [X, Y] (m + 2) ++ [x, y, x, y])
      _ = ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x]) ++ (wpow [Y, X] (m + 1) ++ wpow [x, y] (m + 1)) ++
          ([X, Y] ++ wpow [X, Y] (m + 1) ++ [x, y, x, y]) := by simp [wpow, List.append_assoc]
      _ ≈ᶠ ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x]) ++ [] ++
          ([X, Y] ++ wpow [X, Y] (m + 1) ++ [x, y, x, y]) := feq_app_right _ (feq_app_left _ hc1)
      _ = ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y]) ++ [x, X] ++ ([Y] ++ wpow [X, Y] (m + 1) ++ [x, y, x, y]) := by
        simp [List.append_assoc]
      _ ≈ᶠ ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y]) ++ ([Y] ++ wpow [X, Y] (m + 1) ++ [x, y, x, y]) :=
        feq_cancel_mid _ _ x
      _ = ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ++ ([Y] ++ (wpow [Y, X] (m + 1) ++ [Y]) ++ [x, y, x, y]) := by
        rw [wpow_shift_ab Y X (m + 1)]; simp [List.append_assoc]
      _ = ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ++ ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, y]) := by
        simp [List.append_assoc]
  -- Rotate r1 after hm7: move [Y, Y, X] ++ wpow [y, x] (m+1) ++ [y, X] to end!
  -- Wait: ([Y] ++ wpow [Y, X] (m+1) ++ [Y, x, y, x, y]) ++ ([Y, Y, X] ++ wpow [y, x] (m+1) ++ [y, X])
  -- Wait: [y, Y] cancels!! Leaving [Y] ++ wpow [Y, X] (m+1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m+1) ++ [y, X]!!
  have hm7_rot : ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, y]) ++ ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ≈ᶠ
      [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X] := by
    calc ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, y]) ++ ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X])
      _ = ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x]) ++ [y, Y] ++ ([Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x]) ++ ([Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) :=
        feq_cancel_mid _ _ y
      _ = [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X] := by
        simp [List.append_assoc]
  -- A2.3: rotate r0 back to st1_r0 m, then to [x] ++ wpow [Y, X] (m+3) ++ wpow [y, x] (m+1) ++ [y]
  have hst1_r0_x : st1_r0 m = (wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]) ++ [x] := by
    rw [st1_r0, wpow_succ_right [y, x] (m + 1)]; simp [List.append_assoc]
  have hm8 : ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ++
      ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]) ≈ᶠ
      [Y] ++ (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) := by
    have hc : (wpow [y, x] (m + 1) ++ [y]) ++ ([Y] ++ wpow [X, Y] (m + 1)) ≈ᶠ [] := by
      have h1 : wpow [y, x] (m + 1) ++ [y] = [y] ++ wpow [x, y] (m + 1) := (wpow_shift_ab y x (m + 1)).symm
      have h2 : inv ([y] ++ wpow [x, y] (m + 1)) = wpow [Y, X] (m + 1) ++ [Y] := by
        have hi : inv [x, y] = [Y, X] := rfl
        simp [hi]
      have h3 : [Y] ++ wpow [X, Y] (m + 1) = wpow [Y, X] (m + 1) ++ [Y] := wpow_shift_ab Y X (m + 1)
      rw [h1, h3, ← h2]; exact feq_inv_right _
    have hsplit : wpow [Y, X] (m + 3) = ([Y] ++ wpow [X, Y] (m + 1)) ++ [X, Y, X] := by
      have h1 : wpow [Y, X] (m + 3) = (wpow [Y, X] (m + 1) ++ [Y]) ++ [X, Y, X] := by
        rw [wpow_succ_right [Y, X] (m + 2), wpow_succ_right [Y, X] (m + 1)]; simp [List.append_assoc]
      rw [h1, ← wpow_shift_ab Y X (m + 1)]
    calc ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ++
          ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y])
      _ = ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) ++ [X, x] ++
          (wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]) := by simp [List.append_assoc]
      _ ≈ᶠ ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) ++
          (wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]) := feq_cancel_mid_bar _ _ x
      _ = ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X]) ++
          ((wpow [y, x] (m + 1) ++ [y]) ++ ([Y] ++ wpow [X, Y] (m + 1))) ++
          ([X, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) := by rw [hsplit]; simp [List.append_assoc]
      _ ≈ᶠ ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X]) ++ [] ++
          ([X, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) := feq_app_right _ (feq_app_left _ hc)
      _ = [Y] ++ (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) := by
        simp [List.append_assoc]
  have hm8_rot : (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) ++ [Y] ≈ᶠ
      wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) := by
    calc (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) ++ [Y]
      _ = (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) ++ [y, Y] ++ [] := by
        simp [List.append_assoc]
      _ ≈ᶠ (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) ++ [] := feq_cancel_mid _ [] y
      _ = wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) := by simp
  -- A2.4: st1_r0 m ++ inv r1 -> catR!
  have hinv_r1_4 : inv (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) =
      wpow [X, Y] (m + 1) ++ [x, y, x, x, y, X, Y, X, y] ++ wpow [x, y] (m + 1) := by
    have h1 : inv [y, x] = [X, Y] := rfl
    have h2 : inv [Y, X] = [x, y] := rfl
    simp [inv_append, h1, h2, List.append_assoc]
  have hm9 : st1_r0 m ++ (wpow [X, Y] (m + 1) ++ [x, y, x, x, y, X, Y, X, y] ++ wpow [x, y] (m + 1)) ≈ᶠ
      (wpow [Y, X] (m + 3) ++ [y, x, x, y, x, x, y, X, Y, X]) ++ ([y] ++ wpow [x, y] (m + 1)) := by
    have hc : wpow [y, x] (m + 1) ++ wpow [X, Y] (m + 1) ≈ᶠ [] := feq_wpow_cancel_eq [y, x] (m + 1)
    calc st1_r0 m ++ (wpow [X, Y] (m + 1) ++ [x, y, x, x, y, X, Y, X, y] ++ wpow [x, y] (m + 1))
      _ = (wpow [Y, X] (m + 3) ++ [y, x]) ++ (wpow [y, x] (m + 1) ++ wpow [X, Y] (m + 1)) ++
          ([x, y, x, x, y, X, Y, X, y] ++ wpow [x, y] (m + 1)) := by
        simp [st1_r0, wpow, List.append_assoc]
      _ ≈ᶠ (wpow [Y, X] (m + 3) ++ [y, x]) ++ [] ++
          ([x, y, x, x, y, X, Y, X, y] ++ wpow [x, y] (m + 1)) := feq_app_right _ (feq_app_left _ hc)
      _ = (wpow [Y, X] (m + 3) ++ [y, x, x, y, x, x, y, X, Y, X]) ++ ([y] ++ wpow [x, y] (m + 1)) := by
        simp [List.append_assoc]
  have hm9_rot : ([y] ++ wpow [x, y] (m + 1)) ++ (wpow [Y, X] (m + 3) ++ [y, x, x, y, x, x, y, X, Y, X]) ≈ᶠ
      [X, Y, X, y, x, x, y, x, x, y, X, Y, X] := by
    have hc : ([y] ++ wpow [x, y] (m + 1)) ++ (wpow [Y, X] (m + 1) ++ [Y]) ≈ᶠ [] := by
      have h2 : inv ([y] ++ wpow [x, y] (m + 1)) = wpow [Y, X] (m + 1) ++ [Y] := by
        have hi : inv [x, y] = [Y, X] := rfl
        simp [hi]
      rw [← h2]; exact feq_inv_right _
    have hsplit : wpow [Y, X] (m + 3) = (wpow [Y, X] (m + 1) ++ [Y]) ++ [X, Y, X] := by
      rw [wpow_succ_right [Y, X] (m + 2), wpow_succ_right [Y, X] (m + 1)]; simp [List.append_assoc]
    calc ([y] ++ wpow [x, y] (m + 1)) ++ (wpow [Y, X] (m + 3) ++ [y, x, x, y, x, x, y, X, Y, X])
      _ = (([y] ++ wpow [x, y] (m + 1)) ++ (wpow [Y, X] (m + 1) ++ [Y])) ++ [X, Y, X, y, x, x, y, x, x, y, X, Y, X] := by
        rw [hsplit]; simp [List.append_assoc]
      _ ≈ᶠ [] ++ [X, Y, X, y, x, x, y, x, x, y, X, Y, X] := feq_app_right _ hc
      _ = [X, Y, X, y, x, x, y, x, x, y, X, Y, X] := rfl
  have hinv_cat : inv [X, Y, X, y, x, x, y, x, x, y, X, Y, X] = catR := rfl
  -- Rotate r1: (wpow [Y, X] (m+1) ++ [Y, x, y, x, Y]) ++ ([X, X, Y, X] ++ wpow [y, x] (m+1))
  -- -> ([X, X, Y, X] ++ wpow [y, x] (m+1)) ++ (wpow [Y, X] (m+1) ++ [Y, x, y, x, Y])!
  calc (st1_r0 m, st1_r1 m)
    _ = (st1_r0 m, [x] ++ (wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y, x])) := by
      simp [st1_r1, List.append_assoc]
    _ ∼ (st1_r0 m, (wpow [Y, X] (m + 2) ++ [y] ++ wpow [x, y] (m + 1) ++ [X, y, x]) ++ [x]) := ac_rotR _ _ _
    _ = (st1_r0 m, wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x, x]) := by rw [h_r1_rot]
    _ ∼ (st1_r0 m, (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x, x]) ++ inv (st1_r0 m)) := ac_mulRR_inv _ _
    _ = (st1_r0 m, (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x, x]) ++ (wpow [X, Y] (m + 2) ++ wpow [x, y] (m + 3))) := by
      rw [hinv_st1_r0]
    _ ∼ (st1_r0 m, (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) ++ wpow [x, y] (m + 2)) :=
      ac_feqR _ hm6
    _ ∼ (st1_r0 m, wpow [x, y] (m + 2) ++ (wpow [Y, X] (m + 2) ++ wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y])) :=
      ac_rotR _ _ _
    _ ∼ (st1_r0 m, wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y]) := ac_feqR _ hm6_rot
    _ ∼ (st1_r0 m, inv (wpow [y, x] (m + 1) ++ [y, X, y, x] ++ wpow [Y, X] (m + 1) ++ [Y, x, y])) := ac_invR _ _
    _ = (st1_r0 m, ([Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++ [Y]) := by rw [hm6_inv]
    _ ∼ (st1_r0 m, [Y] ++ ([Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1))) := ac_rotR _ _ _
    _ = (wpow [Y, X] (m + 1) ++ ([Y, X, Y, X] ++ wpow [y, x] (m + 2)),
         [Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) := by rw [hst1_r0_split]; simp [List.append_assoc]
    _ ∼ (([Y, X, Y, X] ++ wpow [y, x] (m + 2)) ++ wpow [Y, X] (m + 1),
         [Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) := ac_rotL _ _ _
    _ = ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1),
         [Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) := by simp [List.append_assoc]
    _ ∼ ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1),
         ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++
         inv ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1))) := ac_mulRR_inv _ _
    _ = ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1),
         ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X, Y, x] ++ wpow [Y, X] (m + 1)) ++
         (wpow [x, y] (m + 1) ++ wpow [X, Y] (m + 2) ++ [x, y, x, y])) := by rw [hinv_r0_2]
    _ ∼ ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1),
         ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ++ ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, y])) := ac_feqR _ hm7
    _ ∼ ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1),
         ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, y]) ++ ([Y, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X])) := ac_rotR _ _ _
    _ ∼ ([Y, X, Y, X] ++ wpow [y, x] (m + 2) ++ wpow [Y, X] (m + 1),
         [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) := ac_feqR _ hm7_rot
    _ = (([Y, X, Y, X] ++ wpow [y, x] (m + 2)) ++ wpow [Y, X] (m + 1),
         [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) := by simp [List.append_assoc]
    _ ∼ (wpow [Y, X] (m + 1) ++ ([Y, X, Y, X] ++ wpow [y, x] (m + 2)),
         [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) := ac_rotL _ _ _
    _ = ((wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]) ++ [x],
         [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) := by rw [← hst1_r0_split, hst1_r0_x]
    _ ∼ ([x] ++ (wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]),
         [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) := ac_rotL _ _ _
    _ = ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y],
         [Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) := by simp [List.append_assoc]
    _ ∼ ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y],
         ([Y] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X] ++ wpow [y, x] (m + 1) ++ [y, X]) ++
         ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y])) := ac_mulRR _ _
    _ ∼ ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y],
         [Y] ++ (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) ++ [y])) := ac_feqR _ hm8
    _ ∼ ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y],
         (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1) ++ [y]) ++ [Y]) := ac_rotR _ _ _
    _ ∼ ([x] ++ wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y],
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := ac_feqR _ hm8_rot
    _ = ([x] ++ (wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]),
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := by simp [List.append_assoc]
    _ ∼ ((wpow [Y, X] (m + 3) ++ wpow [y, x] (m + 1) ++ [y]) ++ [x],
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := ac_rotL _ _ _
    _ = (st1_r0 m, wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := by rw [← hst1_r0_x]
    _ ∼ (st1_r0 m ++ inv (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)),
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := ac_mulRL_inv _ _
    _ = (st1_r0 m ++ (wpow [X, Y] (m + 1) ++ [x, y, x, x, y, X, Y, X, y] ++ wpow [x, y] (m + 1)),
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := by rw [hinv_r1_4]
    _ ∼ ((wpow [Y, X] (m + 3) ++ [y, x, x, y, x, x, y, X, Y, X]) ++ ([y] ++ wpow [x, y] (m + 1)),
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := ac_feqL hm9 _
    _ ∼ (([y] ++ wpow [x, y] (m + 1)) ++ (wpow [Y, X] (m + 3) ++ [y, x, x, y, x, x, y, X, Y, X]),
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := ac_rotL _ _ _
    _ ∼ ([X, Y, X, y, x, x, y, x, x, y, X, Y, X],
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := ac_feqL hm9_rot _
    _ ∼ (inv [X, Y, X, y, x, x, y, x, x, y, X, Y, X],
         wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y, X, X, Y, X] ++ wpow [y, x] (m + 1)) := ACReach.invL _ _
    _ = (catR, (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y]) ++ ([X, X, Y, X] ++ wpow [y, x] (m + 1))) := by
      rw [hinv_cat]; simp [List.append_assoc]
    _ ∼ (catR, ([X, X, Y, X] ++ wpow [y, x] (m + 1)) ++ (wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y])) := ac_rotR _ _ _
    _ = (catR, [X, X, Y, X] ++ wpow [y, x] (m + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y]) := by simp [List.append_assoc]

-- Loop A2a: peel wpow [y, x] (d+1) -> pow x (k+1) using catR1
theorem p2_loopA2a_step (m d k : Nat) :
    (catR1, [X, X, Y, X] ++ wpow [y, x] (d + 2) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1) ++ [Y]) ∼
    (catR1, [X, X, Y, X] ++ wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y]) := by
  have hmul : ([X, X, Y, X] ++ wpow [y, x] (d + 2) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1) ++ [Y]) ++ catR1 ≈ᶠ
      [X, X, Y, X, y, x] ++ (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y, x, y, x, x]) := by
    calc ([X, X, Y, X] ++ wpow [y, x] (d + 2) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1) ++ [Y]) ++ catR1
      _ = ([X, X, Y, X] ++ wpow [y, x] (d + 2) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1)) ++ [Y, y] ++
          [x, Y, X, X, Y, X, X, Y, x, y, x, x] := by simp [catR1, List.append_assoc]
      _ ≈ᶠ ([X, X, Y, X] ++ wpow [y, x] (d + 2) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1)) ++
          [x, Y, X, X, Y, X, X, Y, x, y, x, x] := feq_cancel_mid_bar _ _ y
      _ = [X, X, Y, X, y, x] ++ (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y, x, y, x, x]) := by
        rw [pow_succ_right x (k + 1)]; simp [wpow, List.append_assoc]
  have hred : (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y, x, y, x, x]) ++ [X, X, Y, X, y, x] ≈ᶠ
      (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y]) ++ [X, X, Y, X] := by
    have hc : [x, y, x, x] ++ [X, X, Y, X] ≈ᶠ [] := feq_inv_right [x, y, x, x]
    calc (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y, x, y, x, x]) ++ [X, X, Y, X, y, x]
      _ = (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y]) ++
          ([x, y, x, x] ++ [X, X, Y, X]) ++ [y, x] := by simp [List.append_assoc]
      _ ≈ᶠ (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y]) ++
          [] ++ [y, x] := feq_app_right _ (feq_app_left _ hc)
      _ = (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X]) ++ [Y, y] ++ [x] := by
        simp [List.append_assoc]
      _ ≈ᶠ (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X]) ++ [x] :=
        feq_cancel_mid_bar _ _ y
      _ = (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X]) ++ [X, x] ++ [] := by
        simp [List.append_assoc]
      _ ≈ᶠ (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X]) ++ [] :=
        feq_cancel_mid_bar _ [] x
      _ = (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y]) ++ [X, X, Y, X] := by
        simp [List.append_assoc]
  calc (catR1, [X, X, Y, X] ++ wpow [y, x] (d + 2) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1) ++ [Y])
    _ ∼ (catR1, ([X, X, Y, X] ++ wpow [y, x] (d + 2) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1) ++ [Y]) ++ catR1) := ac_mulRR _ _
    _ ∼ (catR1, [X, X, Y, X, y, x] ++ (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y, x, y, x, x])) :=
      ac_feqR _ hmul
    _ ∼ (catR1, (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y, X, X, Y, X, X, Y, x, y, x, x]) ++ [X, X, Y, X, y, x]) :=
      ac_rotR _ _ _
    _ ∼ (catR1, (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y]) ++ [X, X, Y, X]) := ac_feqR _ hred
    _ ∼ (catR1, [X, X, Y, X] ++ (wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y])) := ac_rotR _ _ _
    _ = (catR1, [X, X, Y, X] ++ wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 2) ++ [Y]) := by
      simp [List.append_assoc]

theorem p2_loopA2a (m : Nat) : ∀ d k,
    (catR1, [X, X, Y, X] ++ wpow [y, x] (d + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + 1) ++ [Y]) ∼
    (catR1, [X, X, Y, X] ++ wpow [y, x] 1 ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (k + d + 1) ++ [Y]) := by
  intro d
  induction d with
  | zero => intro k; simp; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have h1 := p2_loopA2a_step m d' k
    have h2 := ih (k + 1)
    have ha : k + 1 + d' + 1 = k + (d' + 1) + 1 := by omega
    rw [ha] at h2
    exact ACReach.trans h1 h2

-- Loop A2b: peel wpow [Y, X] (d+1) -> pow X (k+1) using inv catR4 = [Y, X, X, Y, X, y, x, x, y, x, x, y, X]
theorem p2_loopA2b_step (m d k : Nat) :
    (catR4, pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (d + 1) ++ [Y, x, y, x, x, y]) ∼
    (catR4, pow X (k + 2) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d ++ [Y, x, y, x, x, y]) := by
  have hinv4 : inv catR4 = [Y, X, X, Y, X, y, x, x, y, x, x, y, X] := rfl
  have hmul : (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (d + 1) ++ [Y, x, y, x, x, y]) ++
      [Y, X, X, Y, X, y, x, x, y, x, x, y, X] ≈ᶠ
      (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d ++ [Y, x, y, x, x, y]) ++ [X] := by
    have hsplit : wpow [Y, X] (d + 1) = wpow [Y, X] d ++ [Y, X] := wpow_succ_right [Y, X] d
    have h8 : [Y, X, Y, x, y, x, x, y] ++ [Y, X, X, Y, X, y, x, x, y, x, x, y, X] ≈ᶠ [Y, x, y, x, x, y, X] := by
      have h7 : [x, y, x, x, y] ++ [Y, X, X, Y, X] ≈ᶠ [] := feq_inv_right [x, y, x, x, y]
      calc [Y, X, Y, x, y, x, x, y] ++ [Y, X, X, Y, X, y, x, x, y, x, x, y, X]
        _ = [Y, X, Y] ++ ([x, y, x, x, y] ++ [Y, X, X, Y, X]) ++ [y, x, x, y, x, x, y, X] := by simp
        _ ≈ᶠ [Y, X, Y] ++ [] ++ [y, x, x, y, x, x, y, X] := feq_app_right _ (feq_app_left _ h7)
        _ = [Y, X] ++ [Y, y] ++ [x, x, y, x, x, y, X] := by simp
        _ ≈ᶠ [Y, X] ++ [x, x, y, x, x, y, X] := feq_cancel_mid_bar [Y, X] _ y
        _ = [Y] ++ [X, x] ++ [x, y, x, x, y, X] := by simp
        _ ≈ᶠ [Y] ++ [x, y, x, x, y, X] := feq_cancel_mid_bar [Y] _ x
        _ = [Y, x, y, x, x, y, X] := rfl
    calc (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (d + 1) ++ [Y, x, y, x, x, y]) ++
          [Y, X, X, Y, X, y, x, x, y, x, x, y, X]
      _ = (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d) ++
          ([Y, X, Y, x, y, x, x, y] ++ [Y, X, X, Y, X, y, x, x, y, x, x, y, X]) := by
        rw [hsplit]; simp [List.append_assoc]
      _ ≈ᶠ (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d) ++ [Y, x, y, x, x, y, X] :=
        feq_app_left _ h8
      _ = (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d ++ [Y, x, y, x, x, y]) ++ [X] := by
        simp [List.append_assoc]
  calc (catR4, pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (d + 1) ++ [Y, x, y, x, x, y])
    _ ∼ (catR4, (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (d + 1) ++ [Y, x, y, x, x, y]) ++ inv catR4) :=
      ac_mulRR_inv _ _
    _ = (catR4, (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (d + 1) ++ [Y, x, y, x, x, y]) ++
         [Y, X, X, Y, X, y, x, x, y, x, x, y, X]) := by rw [hinv4]
    _ ∼ (catR4, (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d ++ [Y, x, y, x, x, y]) ++ [X]) :=
      ac_feqR _ hmul
    _ ∼ (catR4, [X] ++ (pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d ++ [Y, x, y, x, x, y])) :=
      ac_rotR _ _ _
    _ = (catR4, pow X (k + 2) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d ++ [Y, x, y, x, x, y]) := by
      simp [pow, List.append_assoc]

theorem p2_loopA2b (m : Nat) : ∀ d k,
    (catR4, pow X (k + 1) ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] d ++ [Y, x, y, x, x, y]) ∼
    (catR4, pow X (k + d + 1) ++ [Y] ++ pow x m ++ [Y, X, X, Y, x, y, x, x, y]) := by
  intro d
  induction d with
  | zero => intro k; simp [List.append_assoc]; exact ACReach.refl _
  | succ d' ih =>
    intro k
    have h1 := p2_loopA2b_step m d' k
    have h2 := ih (k + 1)
    have ha : k + 1 + d' + 1 = k + (d' + 1) + 1 := by omega
    rw [ha] at h2
    exact ACReach.trans h1 h2

-- Stage A2b: (catR, [X,X,Y,X] ++ wpow [y,x] (m+1) ++ wpow [Y,X] (m+1) ++ [Y,x,y,x,Y])
--         ~ (catR5, pow X (m+2) ++ [Y] ++ pow x (m+2) ++ [y, X])
theorem p2_stageA2b (m : Nat) :
    (catR, [X, X, Y, X] ++ wpow [y, x] (m + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y]) ∼
    (catR5, pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X]) := by
  have hcat01_a : [x] ++ [y, x, Y, X, X, Y, X, X, Y, x, y, x] = catR := rfl
  have hcat01_b : [y, x, Y, X, X, Y, X, X, Y, x, y, x] ++ [x] = catR1 := rfl
  have hcat12_a : [y, x, Y, X, X, Y, X] ++ [X, Y, x, y, x, x] = catR1 := rfl
  have hcat12_b : [X, Y, x, y, x, x] ++ [y, x, Y, X, X, Y, X] = catR2 := rfl
  have hcat23_a : [X] ++ [Y, x, y, x, x, y, x, Y, X, X, Y, X] = catR2 := rfl
  have hcat23_b : [Y, x, y, x, x, y, x, Y, X, X, Y, X] ++ [X] = catR3 := rfl
  have hcat34_a : [Y, x, y, x, x, y] ++ [x, Y, X, X, Y, X, X] = catR3 := rfl
  have hcat34_b : [x, Y, X, X, Y, X, X] ++ [Y, x, y, x, x, y] = catR4 := rfl
  have hcat45_a : [x, Y, X, X, Y, X, X, Y, x] ++ [y, x, x, y] = catR4 := rfl
  have hcat45_b : [y, x, x, y] ++ [x, Y, X, X, Y, X, X, Y, x] = catR5 := rfl
  have hinv3 : inv catR3 = [x, x, y, x, x, y, X, Y, X, X, Y, X, y] := rfl
  have hinv4 : inv catR4 = [Y, X, X, Y, X, y, x, x, y, x, x, y, X] := rfl
  have hloopA := p2_loopA2a m m 0
  simp only [Nat.zero_add] at hloopA
  have hm10 : (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y, X, X, Y, X, y, x]) ++ catR2 ≈ᶠ
      wpow [Y, X] (m + 1) ++ ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X, Y, X]) := by
    have hc : [y, x] ++ [X, Y] ≈ᶠ [] := feq_inv_right [y, x]
    have hc2 : [Y, X, X, Y, X] ++ [x, y, x, x, y] ≈ᶠ [] := feq_inv_right [Y, X, X, Y, X]
    calc (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y, X, X, Y, X, y, x]) ++ catR2
      _ = (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y, X, X, Y, X]) ++ ([y, x] ++ [X, Y]) ++
          [x, y, x, x, y, x, Y, X, X, Y, X] := by simp [catR2, List.append_assoc]
      _ ≈ᶠ (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y, X, X, Y, X]) ++ [] ++
          [x, y, x, x, y, x, Y, X, X, Y, X] := feq_app_right _ (feq_app_left _ hc)
      _ = (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1)) ++
          ([Y, X, X, Y, X] ++ [x, y, x, x, y]) ++ [x, Y, X, X, Y, X] := by simp [List.append_assoc]
      _ ≈ᶠ (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1)) ++ [] ++ [x, Y, X, X, Y, X] :=
        feq_app_right _ (feq_app_left _ hc2)
      _ = wpow [Y, X] (m + 1) ++ ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X, Y, X]) := by
        rw [pow_succ_right x (m + 1)]; simp [List.append_assoc]
  have hm11 : ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 2)) ++ [x, x, y, x, x, y, X, Y, X, X, Y, X, y] ≈ᶠ
      ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X]) ++ [y] := by
    have hsplit : wpow [Y, X] (m + 2) = wpow [Y, X] (m + 1) ++ [Y, X] := wpow_succ_right [Y, X] (m + 1)
    calc ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 2)) ++ [x, x, y, x, x, y, X, Y, X, X, Y, X, y]
      _ = ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y]) ++ [X, x] ++
          [x, y, x, x, y, X, Y, X, X, Y, X, y] := by rw [hsplit]; simp [List.append_assoc]
      _ ≈ᶠ ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y]) ++
          [x, y, x, x, y, X, Y, X, X, Y, X, y] := feq_cancel_mid_bar _ _ x
      _ = ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X]) ++ [y] := by
        simp [List.append_assoc]
  have hm11_rot : [y] ++ ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X]) ≈ᶠ
      ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) ++ [X, Y, X, X, Y, X] := by
    calc [y] ++ ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X])
      _ = [] ++ [y, Y] ++ ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [] ++ ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X]) :=
        feq_cancel_mid [] _ y
      _ = ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) ++ [X, Y, X, X, Y, X] := by
        simp [List.append_assoc]
  have hm11_rot2 : [X, Y, X, X, Y, X] ++ ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) ≈ᶠ
      pow X 1 ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y] := by
    have hc : [X, Y, X] ++ [x, y, x] ≈ᶠ [] := feq_inv_right [X, Y, X]
    calc [X, Y, X, X, Y, X] ++ ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y])
      _ = [X, Y, X] ++ ([X, Y, X] ++ [x, y, x]) ++ ([x] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) := by
        simp [pow, List.append_assoc]
      _ ≈ᶠ [X, Y, X] ++ [] ++ ([x] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) :=
        feq_app_right _ (feq_app_left _ hc)
      _ = [X, Y] ++ [X, x] ++ (pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) := by
        simp [List.append_assoc]
      _ ≈ᶠ [X, Y] ++ (pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) := feq_cancel_mid_bar [X, Y] _ x
      _ = pow X 1 ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y] := by
        simp [pow, List.append_assoc]
  have hloopB := p2_loopA2b m (m + 1) 0
  simp only [Nat.zero_add] at hloopB
  have hfinB : (pow X (m + 2) ++ [Y] ++ pow x m ++ [Y, X, X, Y, x, y, x, x, y]) ++
      [Y, X, X, Y, X, y, x, x, y, x, x, y, X] ≈ᶠ
      pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X] := by
    have hc1 : [x, y, x, x, y] ++ [Y, X, X, Y, X] ≈ᶠ [] := feq_inv_right [x, y, x, x, y]
    have hc2 : [Y, X, X, Y] ++ [y, x, x, y] ≈ᶠ [] := feq_inv_right [Y, X, X, Y]
    have hxm : pow x m ++ [x, x] = pow x (m + 2) := by
      rw [pow_succ_right x (m + 1), pow_succ_right x m]; simp [List.append_assoc]
    calc (pow X (m + 2) ++ [Y] ++ pow x m ++ [Y, X, X, Y, x, y, x, x, y]) ++ [Y, X, X, Y, X, y, x, x, y, x, x, y, X]
      _ = (pow X (m + 2) ++ [Y] ++ pow x m ++ [Y, X, X, Y]) ++ ([x, y, x, x, y] ++ [Y, X, X, Y, X]) ++ [y, x, x, y, x, x, y, X] := by
        simp [List.append_assoc]
      _ ≈ᶠ (pow X (m + 2) ++ [Y] ++ pow x m ++ [Y, X, X, Y]) ++ [] ++ [y, x, x, y, x, x, y, X] :=
        feq_app_right _ (feq_app_left _ hc1)
      _ = (pow X (m + 2) ++ [Y] ++ pow x m) ++ ([Y, X, X, Y] ++ [y, x, x, y]) ++ [x, x, y, X] := by simp [List.append_assoc]
      _ ≈ᶠ (pow X (m + 2) ++ [Y] ++ pow x m) ++ [] ++ [x, x, y, X] := feq_app_right _ (feq_app_left _ hc2)
      _ = pow X (m + 2) ++ [Y] ++ (pow x m ++ [x, x]) ++ [y, X] := by simp [List.append_assoc]
      _ = pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X] := by rw [hxm]
  calc (catR, [X, X, Y, X] ++ wpow [y, x] (m + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y])
    _ ∼ (catR1, [X, X, Y, X] ++ wpow [y, x] (m + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, Y]) := by
      rw [← hcat01_a, ← hcat01_b]; exact ac_rotL _ _ _
    _ = (catR1, [X, X, Y, X] ++ wpow [y, x] (m + 1) ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x 1 ++ [Y]) := by
      simp [pow, List.append_assoc]
    _ ∼ (catR1, [X, X, Y, X] ++ wpow [y, x] 1 ++ wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y]) := hloopA
    _ = (catR1, [X, X, Y, X, y, x] ++ (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y])) := by
      simp [wpow, List.append_assoc]
    _ ∼ (catR1, (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y]) ++ [X, X, Y, X, y, x]) := ac_rotR _ _ _
    _ = (catR1, wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y, X, X, Y, X, y, x]) := by simp [List.append_assoc]
    _ ∼ (catR2, wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y, X, X, Y, X, y, x]) := by
      rw [← hcat12_a, ← hcat12_b]; exact ac_rotL _ _ _
    _ ∼ (catR2, (wpow [Y, X] (m + 1) ++ [Y, x, y] ++ pow x (m + 1) ++ [Y, X, X, Y, X, y, x]) ++ catR2) := ac_mulRR _ _
    _ ∼ (catR2, wpow [Y, X] (m + 1) ++ ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X, Y, X])) := ac_feqR _ hm10
    _ ∼ (catR2, ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X, Y, X]) ++ wpow [Y, X] (m + 1)) := ac_rotR _ _ _
    _ = (catR2, [Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 2)) := by simp [wpow, List.append_assoc]
    _ ∼ (catR3, [Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 2)) := by
      rw [← hcat23_a, ← hcat23_b]; exact ac_rotL _ _ _
    _ ∼ (catR3, ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 2)) ++ inv catR3) := ac_mulRR_inv _ _
    _ = (catR3, ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 2)) ++ [x, x, y, x, x, y, X, Y, X, X, Y, X, y]) := by
      rw [hinv3]
    _ ∼ (catR3, ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X]) ++ [y]) :=
      ac_feqR _ hm11
    _ ∼ (catR3, [y] ++ ([Y, x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y, X, Y, X, X, Y, X])) :=
      ac_rotR _ _ _
    _ ∼ (catR3, ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) ++ [X, Y, X, X, Y, X]) :=
      ac_feqR _ hm11_rot
    _ ∼ (catR3, [X, Y, X, X, Y, X] ++ ([x, y] ++ pow x (m + 2) ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y])) :=
      ac_rotR _ _ _
    _ ∼ (catR3, pow X 1 ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) := ac_feqR _ hm11_rot2
    _ ∼ (catR4, pow X 1 ++ [Y] ++ pow x m ++ [Y, X, X] ++ wpow [Y, X] (m + 1) ++ [Y, x, y, x, x, y]) := by
      rw [← hcat34_a, ← hcat34_b]; exact ac_rotL _ _ _
    _ ∼ (catR4, pow X (m + 2) ++ [Y] ++ pow x m ++ [Y, X, X, Y, x, y, x, x, y]) := hloopB
    _ ∼ (catR4, (pow X (m + 2) ++ [Y] ++ pow x m ++ [Y, X, X, Y, x, y, x, x, y]) ++ inv catR4) := ac_mulRR_inv _ _
    _ = (catR4, (pow X (m + 2) ++ [Y] ++ pow x m ++ [Y, X, X, Y, x, y, x, x, y]) ++ [Y, X, X, Y, X, y, x, x, y, x, x, y, X]) := by
      rw [hinv4]
    _ ∼ (catR4, pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X]) := ac_feqR _ hfinB
    _ ∼ (catR5, pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X]) := by
      rw [← hcat45_a, ← hcat45_b]; exact ac_rotL _ _ _

-- Stage A3 (5 constant multiplications): (catR5, X^{m+2} Y x^{m+2} y X) ~ Mx(m + 2)!
theorem p2_stageA3 (m : Nat) :
    (catR5, pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X]) ∼ Mx (m + 2) := by
  let mx0 : Word := [Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 3)
  let r0a : Word := pow x (m + 1) ++ [Y] ++ pow X (m + 2) ++ [y, x, x]
  let r0c : Word := pow X (m + 1) ++ [y] ++ pow x (m + 3) ++ [Y, X]
  have hinv_init : inv (pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X]) =
      [x] ++ ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2)) := by
    simp [inv_append, List.append_assoc]
  have hmx0_eq : ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2)) ++ [x] = mx0 := by
    simp [mx0, pow_succ_right x (m + 2), List.append_assoc]
  have hmx0_split_a : mx0 = ([Y] ++ pow X (m + 2) ++ [y, x, x]) ++ pow x (m + 1) := by
    have hp : pow x (m + 3) = [x, x] ++ pow x (m + 1) := by simp [pow]
    simp [mx0, hp, List.append_assoc]
  have hmx0_split_c : mx0 = [Y, X] ++ (pow X (m + 1) ++ [y] ++ pow x (m + 3)) := by
    simp [mx0, pow, List.append_assoc]
  -- A3.1: conj catR5 by c1 = pow x (m+1) ++ [Y] ++ pow X (m+1), then mulRR r0a
  let c1 : Word := pow x (m + 1) ++ [Y] ++ pow X (m + 1)
  have hinv_c1 : inv c1 = pow x (m + 1) ++ [y] ++ pow X (m + 1) := by simp [c1, inv_append, List.append_assoc]
  have ha31 : (c1 ++ catR5 ++ inv c1) ++ r0a ≈ᶠ
      pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y] := by
    have hinv_r0a : inv r0a = [X, X, Y] ++ pow x (m + 2) ++ [y] ++ pow X (m + 1) := by
      simp [r0a, inv_append, List.append_assoc]
    have hmerge : (c1 ++ catR5 ++ inv c1) =
        (pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) ++ inv r0a := by
      rw [hinv_c1, hinv_r0a]; simp [c1, catR5, pow, List.append_assoc]
    calc (c1 ++ catR5 ++ inv c1) ++ r0a
      _ = (pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) ++ (inv r0a ++ r0a) := by
        rw [hmerge]; simp [List.append_assoc]
      _ ≈ᶠ (pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) ++ [] :=
        feq_app_left _ (feq_inv_left r0a)
      _ = pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y] := by simp
  -- A3.2: conj by c2 = [Y] ++ pow X (m+2), then mulRR mx0
  let c2 : Word := [Y] ++ pow X (m + 2)
  have hinv_c2 : inv c2 = pow x (m + 2) ++ [y] := by simp [c2]
  have ha32 : (c2 ++ (pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) ++ inv c2) ++ mx0 ≈ᶠ
      [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y] ++ pow x (m + 1) := by
    have hXx : pow X (m + 2) ++ pow x (m + 1) ≈ᶠ [X] := by
      calc pow X (m + 2) ++ pow x (m + 1)
        _ = [X] ++ (pow X (m + 1) ++ pow x (m + 1)) := by simp [pow]
        _ ≈ᶠ [X] ++ [] := feq_app_left [X] (feq_pow_cancel_eq X (m + 1))
        _ = [X] := by simp
    have htail : ([X, X, Y] ++ pow x (m + 2) ++ [y]) ++ mx0 ≈ᶠ pow x (m + 1) := by
      have hmx_inv : inv ([Y] ++ pow X (m + 2) ++ [y, x, x]) = [X, X, Y] ++ pow x (m + 2) ++ [y] := by
        simp [inv_append]
      calc ([X, X, Y] ++ pow x (m + 2) ++ [y]) ++ mx0
        _ = (inv ([Y] ++ pow X (m + 2) ++ [y, x, x]) ++ ([Y] ++ pow X (m + 2) ++ [y, x, x])) ++ pow x (m + 1) := by
          rw [hmx_inv, hmx0_split_a]; simp [List.append_assoc]
        _ ≈ᶠ [] ++ pow x (m + 1) := feq_app_right _ (feq_inv_left _)
        _ = pow x (m + 1) := rfl
    calc (c2 ++ (pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) ++ inv c2) ++ mx0
      _ = ([Y] ++ (pow X (m + 2) ++ pow x (m + 1)) ++ ([Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y])) ++
          (([X, X, Y] ++ pow x (m + 2) ++ [y]) ++ mx0) := by rw [hinv_c2]; simp [c2, List.append_assoc]
      _ ≈ᶠ ([Y] ++ [X] ++ ([Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y])) ++ pow x (m + 1) :=
        FEq.app (feq_app_right _ (feq_app_left [Y] hXx)) htail
      _ = [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y] ++ pow x (m + 1) := by simp [List.append_assoc]
  -- A3.3: rotate r1 to [y, x, Y] ++ pow x (m+1) ++ [Y, X, Y] ++ pow X (m+1) ++ [y, x, x],
  --       conj by c3 = [x, y] ++ pow X (m+1), then mulRR_inv r0c
  let c3 : Word := [x, y] ++ pow X (m + 1)
  have hinv_c3 : inv c3 = pow x (m + 1) ++ [Y, X] := by simp [c3, List.append_assoc]
  have ha33 : (c3 ++ ([y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) ++ inv c3) ++ inv r0c ≈ᶠ
      [x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y]) := by
    have hpx : [y, x, x] ++ pow x (m + 1) = [y] ++ pow x (m + 3) := by simp [pow]
    calc (c3 ++ ([y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) ++ inv c3) ++ inv r0c
      _ = ([x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y])) ++ (r0c ++ inv r0c) := by
        rw [hinv_c3]; simp only [c3, r0c, List.append_assoc]
        have h2 : [y, x, x] ++ (pow x (m + 1) ++ ([Y, X] ++ inv (pow X (m + 1) ++ [y] ++ pow x (m + 3) ++ [Y, X]))) =
            [y] ++ (pow x (m + 3) ++ ([Y, X] ++ inv (pow X (m + 1) ++ [y] ++ pow x (m + 3) ++ [Y, X]))) := by
          have := congrArg (· ++ ([Y, X] ++ inv (pow X (m + 1) ++ [y] ++ pow x (m + 3) ++ [Y, X]))) hpx
          simpa [List.append_assoc] using this
        simpa [List.append_assoc] using congrArg (([x, y] ++ pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y] ++ pow X (m + 1)) ++ ·) h2
      _ ≈ᶠ ([x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y])) ++ [] :=
        feq_app_left _ (feq_inv_right r0c)
      _ = [x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y]) := by simp
  -- A3.4: inv -> conj by [Y, X] -> mulRR mx0
  have ha34_inv : inv (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y, x, y]) =
      [Y, X, y, x, y] ++ pow X (m + 1) ++ [y, X, Y] ++ pow x (m + 1) := by
    simp [inv_append, List.append_assoc]
  have ha34 : ([Y, X] ++ ([Y, X, y, x, y] ++ pow X (m + 1) ++ [y, X, Y] ++ pow x (m + 1)) ++ inv [Y, X]) ++ mx0 ≈ᶠ
      [Y, X, Y, X, y, x, y] ++ (pow X (m + 1) ++ [y] ++ pow x (m + 2)) := by
    have htail : ([X, Y] ++ pow x (m + 2) ++ [y]) ++ mx0 ≈ᶠ pow x (m + 2) := by
      have hmx_s : mx0 = ([Y] ++ pow X (m + 2) ++ [y, x]) ++ pow x (m + 2) := by
        have hp : pow x (m + 3) = [x] ++ pow x (m + 2) := rfl
        simp [mx0, hp, List.append_assoc]
      have hmi : inv ([Y] ++ pow X (m + 2) ++ [y, x]) = [X, Y] ++ pow x (m + 2) ++ [y] := by
        simp [inv_append]
      calc ([X, Y] ++ pow x (m + 2) ++ [y]) ++ mx0
        _ = (inv ([Y] ++ pow X (m + 2) ++ [y, x]) ++ ([Y] ++ pow X (m + 2) ++ [y, x])) ++ pow x (m + 2) := by
          rw [hmi, hmx_s]; simp [List.append_assoc]
        _ ≈ᶠ [] ++ pow x (m + 2) := feq_app_right _ (feq_inv_left _)
        _ = pow x (m + 2) := rfl
    have hpx : pow x (m + 1) ++ [x] = pow x (m + 2) := (pow_succ_right x (m + 1)).symm
    calc ([Y, X] ++ ([Y, X, y, x, y] ++ pow X (m + 1) ++ [y, X, Y] ++ pow x (m + 1)) ++ inv [Y, X]) ++ mx0
      _ = ([Y, X, Y, X, y, x, y] ++ pow X (m + 1) ++ [y]) ++ (([X, Y] ++ (pow x (m + 1) ++ [x]) ++ [y]) ++ mx0) := by
        simp [List.append_assoc]
      _ = ([Y, X, Y, X, y, x, y] ++ pow X (m + 1) ++ [y]) ++ (([X, Y] ++ pow x (m + 2) ++ [y]) ++ mx0) := by rw [hpx]
      _ ≈ᶠ ([Y, X, Y, X, y, x, y] ++ pow X (m + 1) ++ [y]) ++ pow x (m + 2) := feq_app_left _ htail
      _ = [Y, X, Y, X, y, x, y] ++ (pow X (m + 1) ++ [y] ++ pow x (m + 2)) := by simp [List.append_assoc]
  -- A3.5: rotate -> inv -> conj by [Y, X] -> mulRR mx0 -> Mx.2!
  have ha35_inv : inv (pow X (m + 1) ++ [y] ++ pow x (m + 2) ++ [Y, X, Y, X, y, x, y]) =
      [Y, X, Y, x, y, x, y] ++ pow X (m + 2) ++ [Y] ++ pow x (m + 1) := by
    simp [inv_append, List.append_assoc]
  have ha35 : ([Y, X] ++ ([Y, X, Y, x, y, x, y] ++ pow X (m + 2) ++ [Y] ++ pow x (m + 1)) ++ inv [Y, X]) ++ mx0 ≈ᶠ
      [Y, X, Y, X, Y, x, y, x, y, x] := by
    have htail : (pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y]) ++ mx0 ≈ᶠ [x] := by
      have hmx_s : mx0 = ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2)) ++ [x] := hmx0_eq.symm
      have hmi : inv ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2)) = pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y] := by
        simp [inv_append, List.append_assoc]
      calc (pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y]) ++ mx0
        _ = (inv ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2)) ++ ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2))) ++ [x] := by
          rw [hmi, hmx_s]; simp [List.append_assoc]
        _ ≈ᶠ [] ++ [x] := feq_app_right [x] (feq_inv_left _)
        _ = [x] := rfl
    have hpx : pow x (m + 1) ++ [x] = pow x (m + 2) := (pow_succ_right x (m + 1)).symm
    calc ([Y, X] ++ ([Y, X, Y, x, y, x, y] ++ pow X (m + 2) ++ [Y] ++ pow x (m + 1)) ++ inv [Y, X]) ++ mx0
      _ = [Y, X, Y, X, Y, x, y, x, y] ++ ((pow X (m + 2) ++ [Y] ++ (pow x (m + 1) ++ [x]) ++ [y]) ++ mx0) := by
        simp [List.append_assoc]
      _ = [Y, X, Y, X, Y, x, y, x, y] ++ ((pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y]) ++ mx0) := by rw [hpx]
      _ ≈ᶠ [Y, X, Y, X, Y, x, y, x, y] ++ [x] := feq_app_left _ htail
      _ = [Y, X, Y, X, Y, x, y, x, y, x] := rfl
  calc (catR5, pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X])
    _ ∼ (pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X], catR5) := ACReach.swap _ _
    _ ∼ (inv (pow X (m + 2) ++ [Y] ++ pow x (m + 2) ++ [y, X]), catR5) := ACReach.invL _ _
    _ = ([x] ++ ([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2)), catR5) := by rw [hinv_init]
    _ ∼ (([Y] ++ pow X (m + 2) ++ [y] ++ pow x (m + 2)) ++ [x], catR5) := ac_rotL _ _ _
    _ = (([Y] ++ pow X (m + 2) ++ [y, x, x]) ++ pow x (m + 1), catR5) := by rw [hmx0_eq, hmx0_split_a]
    _ ∼ (pow x (m + 1) ++ ([Y] ++ pow X (m + 2) ++ [y, x, x]), catR5) := ac_rotL _ _ _
    _ = (r0a, catR5) := by simp [r0a, List.append_assoc]
    _ ∼ (r0a, c1 ++ catR5 ++ inv c1) := ac_conjR_word c1 r0a catR5
    _ ∼ (r0a, (c1 ++ catR5 ++ inv c1) ++ r0a) := ac_mulRR _ _
    _ ∼ (r0a, pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) := ac_feqR _ ha31
    _ = (pow x (m + 1) ++ ([Y] ++ pow X (m + 2) ++ [y, x, x]),
         pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) := by simp [r0a, List.append_assoc]
    _ ∼ (([Y] ++ pow X (m + 2) ++ [y, x, x]) ++ pow x (m + 1),
         pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) := ac_rotL _ _ _
    _ = (mx0, pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) := by rw [← hmx0_split_a]
    _ ∼ (mx0, c2 ++ (pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) ++ inv c2) := ac_conjR_word c2 _ _
    _ ∼ (mx0, (c2 ++ (pow x (m + 1) ++ [Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y, X, X, Y]) ++ inv c2) ++ mx0) := ac_mulRR _ _
    _ ∼ (mx0, [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x, y, x, Y] ++ pow x (m + 1)) := ac_feqR _ ha32
    _ = ([Y, X] ++ (pow X (m + 1) ++ [y] ++ pow x (m + 3)),
         ([Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) ++ ([y, x, Y] ++ pow x (m + 1))) := by
      rw [hmx0_split_c]; simp [List.append_assoc]
    _ ∼ ((pow X (m + 1) ++ [y] ++ pow x (m + 3)) ++ [Y, X],
         ([Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) ++ ([y, x, Y] ++ pow x (m + 1))) := ac_rotL _ _ _
    _ = (r0c, ([Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) ++ ([y, x, Y] ++ pow x (m + 1))) := by simp [r0c, List.append_assoc]
    _ ∼ (r0c, ([y, x, Y] ++ pow x (m + 1)) ++ ([Y, X, Y] ++ pow X (m + 1) ++ [y, x, x])) := ac_rotR _ _ _
    _ = (r0c, [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) := by simp [List.append_assoc]
    _ ∼ (r0c, c3 ++ ([y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) ++ inv c3) := ac_conjR_word c3 _ _
    _ ∼ (r0c, (c3 ++ ([y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y] ++ pow X (m + 1) ++ [y, x, x]) ++ inv c3) ++ inv r0c) := ac_mulRR_inv _ _
    _ ∼ (r0c, [x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y])) := ac_feqR _ ha33
    _ = ((pow X (m + 1) ++ [y] ++ pow x (m + 3)) ++ [Y, X],
         [x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y])) := by simp [r0c, List.append_assoc]
    _ ∼ ([Y, X] ++ (pow X (m + 1) ++ [y] ++ pow x (m + 3)),
         [x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y])) := ac_rotL _ _ _
    _ = (mx0, [x, y] ++ (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y])) := by rw [← hmx0_split_c]
    _ ∼ (mx0, (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y]) ++ [x, y]) := ac_rotR _ _ _
    _ = (mx0, pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y, x, y]) := by simp [List.append_assoc]
    _ ∼ (mx0, inv (pow X (m + 1) ++ [y, x, Y] ++ pow x (m + 1) ++ [Y, X, Y, x, y])) := ac_invR _ _
    _ = (mx0, [Y, X, y, x, y] ++ pow X (m + 1) ++ [y, X, Y] ++ pow x (m + 1)) := by rw [ha34_inv]
    _ ∼ (mx0, [Y, X] ++ ([Y, X, y, x, y] ++ pow X (m + 1) ++ [y, X, Y] ++ pow x (m + 1)) ++ inv [Y, X]) := ac_conjR_word [Y, X] _ _
    _ ∼ (mx0, ([Y, X] ++ ([Y, X, y, x, y] ++ pow X (m + 1) ++ [y, X, Y] ++ pow x (m + 1)) ++ inv [Y, X]) ++ mx0) := ac_mulRR _ _
    _ ∼ (mx0, [Y, X, Y, X, y, x, y] ++ (pow X (m + 1) ++ [y] ++ pow x (m + 2))) := ac_feqR _ ha34
    _ ∼ (mx0, (pow X (m + 1) ++ [y] ++ pow x (m + 2)) ++ [Y, X, Y, X, y, x, y]) := ac_rotR _ _ _
    _ = (mx0, pow X (m + 1) ++ [y] ++ pow x (m + 2) ++ [Y, X, Y, X, y, x, y]) := by simp [List.append_assoc]
    _ ∼ (mx0, inv (pow X (m + 1) ++ [y] ++ pow x (m + 2) ++ [Y, X, Y, X, y, x, y])) := ac_invR _ _
    _ = (mx0, [Y, X, Y, x, y, x, y] ++ pow X (m + 2) ++ [Y] ++ pow x (m + 1)) := by rw [ha35_inv]
    _ ∼ (mx0, [Y, X] ++ ([Y, X, Y, x, y, x, y] ++ pow X (m + 2) ++ [Y] ++ pow x (m + 1)) ++ inv [Y, X]) := ac_conjR_word [Y, X] _ _
    _ ∼ (mx0, ([Y, X] ++ ([Y, X, Y, x, y, x, y] ++ pow X (m + 2) ++ [Y] ++ pow x (m + 1)) ++ inv [Y, X]) ++ mx0) := ac_mulRR _ _
    _ ∼ (mx0, [Y, X, Y, X, Y, x, y, x, y, x]) := ac_feqR _ ha35
    _ = Mx (m + 2) := rfl

/-- **Conjecture 4.3 (b) Left Leg (ALL n ≥ 2):**
    P_2(n) = MS(n, X^3 Y x^2 Y) ∼ M_x(n) = ⟨Y X^n y x^{n+1}, (YX)^2 Y (xy)^2 x⟩ for ALL n ≥ 2! -/
theorem conjecture_4_3_b_p2_mx (n : Nat) (hn : n ≥ 2) : P2 n ∼ Mx n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ACReach.trans (p2_stageA1 m) (ACReach.trans (p2_stageA2a m) (ACReach.trans (p2_stageA2b m) (p2_stageA3 m)))

/-- **Conjecture 4.3 (b) COMPLETE (ALL n ≥ 2):**
    P_2(n) = MS(n, X^3 Y x^2 Y) ∼_AC P_5(n) = MS(n, X y x^2 y X^2) for ALL n ≥ 2!
    Together with Conjecture4_3_AllN.lean, 100% of Conjecture 4.3 is now machine-proved! -/
theorem conjecture_4_3_b (n : Nat) (hn : n ≥ 2) : P2 n ∼ P5 n :=
  ACReach.trans (conjecture_4_3_b_p2_mx n hn) (ACReach.symm (conjecture_4_3_b_p5_mx n hn))

#print axioms conjecture_4_3_b_p2_mx
#print axioms conjecture_4_3_b

end Conjecture43PartB
