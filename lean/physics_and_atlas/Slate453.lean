/-
  Slate #453 (exceptional Jordan algebra h3(O) over Z), pure Lean 4.37.1 core.
  No Mathlib, no sorry, no native_decide. Polynomial identities closed by `grind`
  (core commutative-ring normalizer over Int).
  Octonion table: e_i e_(i+1) = e_(i+3), indices 1..7 mod 7, e_i^2 = -1 (same as the
  Python verifier albert_identities.py, from which this file is generated).
-/
namespace Slate453

structure Oct where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  deriving DecidableEq

def Oct.mul (x y : Oct) : Oct :=
  { c0 := x.c0 * y.c0 - x.c1 * y.c1 - x.c2 * y.c2 - x.c3 * y.c3 - x.c4 * y.c4 - x.c5 * y.c5 - x.c6 * y.c6 - x.c7 * y.c7,
    c1 := x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c4 + x.c3 * y.c7 - x.c4 * y.c2 + x.c5 * y.c6 - x.c6 * y.c5 - x.c7 * y.c3,
    c2 := x.c0 * y.c2 - x.c1 * y.c4 + x.c2 * y.c0 + x.c3 * y.c5 + x.c4 * y.c1 - x.c5 * y.c3 + x.c6 * y.c7 - x.c7 * y.c6,
    c3 := x.c0 * y.c3 - x.c1 * y.c7 - x.c2 * y.c5 + x.c3 * y.c0 + x.c4 * y.c6 + x.c5 * y.c2 - x.c6 * y.c4 + x.c7 * y.c1,
    c4 := x.c0 * y.c4 + x.c1 * y.c2 - x.c2 * y.c1 - x.c3 * y.c6 + x.c4 * y.c0 + x.c5 * y.c7 + x.c6 * y.c3 - x.c7 * y.c5,
    c5 := x.c0 * y.c5 - x.c1 * y.c6 + x.c2 * y.c3 - x.c3 * y.c2 - x.c4 * y.c7 + x.c5 * y.c0 + x.c6 * y.c1 + x.c7 * y.c4,
    c6 := x.c0 * y.c6 + x.c1 * y.c5 - x.c2 * y.c7 + x.c3 * y.c4 - x.c4 * y.c3 - x.c5 * y.c1 + x.c6 * y.c0 + x.c7 * y.c2,
    c7 := x.c0 * y.c7 + x.c1 * y.c3 + x.c2 * y.c6 - x.c3 * y.c1 + x.c4 * y.c5 - x.c5 * y.c4 - x.c6 * y.c2 + x.c7 * y.c0 }

def Oct.nrm (x : Oct) : Int := x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3 + x.c4 * x.c4 + x.c5 * x.c5 + x.c6 * x.c6 + x.c7 * x.c7

def Oct.conj (x : Oct) : Oct := { c0 := x.c0, c1 := -x.c1, c2 := -x.c2, c3 := -x.c3, c4 := -x.c4, c5 := -x.c5, c6 := -x.c6, c7 := -x.c7 }

def Oct.add (x y : Oct) : Oct := { c0 := x.c0 + y.c0, c1 := x.c1 + y.c1, c2 := x.c2 + y.c2, c3 := x.c3 + y.c3, c4 := x.c4 + y.c4, c5 := x.c5 + y.c5, c6 := x.c6 + y.c6, c7 := x.c7 + y.c7 }

def Oct.smul (s : Int) (x : Oct) : Oct := { c0 := s * x.c0, c1 := s * x.c1, c2 := s * x.c2, c3 := s * x.c3, c4 := s * x.c4, c5 := s * x.c5, c6 := s * x.c6, c7 := s * x.c7 }

def Oct.dot (x y : Oct) : Int := x.c0 * y.c0 + x.c1 * y.c1 + x.c2 * y.c2 + x.c3 * y.c3 + x.c4 * y.c4 + x.c5 * y.c5 + x.c6 * y.c6 + x.c7 * y.c7


/-- P1: the octonion norm is multiplicative (composition algebra). -/
theorem composition (x y : Oct) : (x.mul y).nrm = x.nrm * y.nrm := by
  cases x; cases y; simp only [Oct.mul, Oct.nrm]; grind

/-- P3: left alternativity (aa)b = a(ab). -/
theorem alternative_left (a b : Oct) : (a.mul a).mul b = a.mul (a.mul b) := by
  cases a; cases b; simp only [Oct.mul, Oct.mk.injEq]; grind

/-- P2: middle Moufang identity (ca)(bc) = (c(ab))c, i.e. (L_c R_c, L_c, R_c) is a
    related triple (local triality) for every c. -/
theorem moufang_middle (a b c : Oct) :
    (c.mul a).mul (b.mul c) = (c.mul (a.mul b)).mul c := by
  cases a; cases b; cases c; simp only [Oct.mul, Oct.mk.injEq]; grind

/-- negative control: octonions are not associative (explicit witness, kernel decided) -/
def e (i : Nat) : Oct :=
  { c0 := if i == 0 then 1 else 0, c1 := if i == 1 then 1 else 0, c2 := if i == 2 then 1 else 0,
    c3 := if i == 3 then 1 else 0, c4 := if i == 4 then 1 else 0, c5 := if i == 5 then 1 else 0,
    c6 := if i == 6 then 1 else 0, c7 := if i == 7 then 1 else 0 }

theorem not_associative :
    Not (((e 1).mul (e 2)).mul (e 3) = (e 1).mul ((e 2).mul (e 3))) := by decide +kernel

/-! ## Albert algebra h3(O): X = (a, b, c; x, y, z) with X_23 = x, X_31 = y, X_12 = z -/

structure Alb where
  a : Int
  b : Int
  c : Int
  x : Oct
  y : Oct
  z : Oct

/-- t(u) = 2 Re(u) -/
def tr2 (u : Oct) : Int := 2 * u.c0

def Alb.norm (X : Alb) : Int :=
  X.a * X.b * X.c - X.a * X.x.nrm - X.b * X.y.nrm - X.c * X.z.nrm + tr2 ((X.x.mul X.y).mul X.z)

def Alb.sharp (X : Alb) : Alb :=
  { a := X.b * X.c - X.x.nrm, b := X.c * X.a - X.y.nrm, c := X.a * X.b - X.z.nrm,
    x := ((X.y.mul X.z).conj).add (Oct.smul (-X.a) X.x),
    y := ((X.z.mul X.x).conj).add (Oct.smul (-X.b) X.y),
    z := ((X.x.mul X.y).conj).add (Oct.smul (-X.c) X.z) }

def Alb.tform (X Y : Alb) : Int :=
  X.a * Y.a + X.b * Y.b + X.c * Y.c + 2 * (X.x.dot Y.x + X.y.dot Y.y + X.z.dot Y.z)

/-- Euler-type identity T(X#, X) = 3 N(X) (cubic norm is recovered from the adjoint). -/
theorem tform_sharp_self (X : Alb) : X.sharp.tform X = 3 * X.norm := by
  cases X with
  | mk a b c x y z =>
  cases x; cases y; cases z
  simp only [Alb.sharp, Alb.tform, Alb.norm, tr2, Oct.mul, Oct.nrm, Oct.conj, Oct.add, Oct.smul, Oct.dot]
  grind

/-- Adjoint identity (X#)# = N(X) X, a-component and x-component. -/
theorem sharp_sharp_a (X : Alb) : X.sharp.sharp.a = X.norm * X.a := by
  cases X with
  | mk a b c x y z =>
  cases x; cases y; cases z
  simp only [Alb.sharp, Alb.norm, tr2, Oct.mul, Oct.nrm, Oct.conj, Oct.add, Oct.smul]
  grind

theorem sharp_sharp_x (X : Alb) : X.sharp.sharp.x = Oct.smul X.norm X.x := by
  cases X with
  | mk a b c x y z =>
  cases x; cases y; cases z
  simp only [Alb.sharp, Alb.norm, tr2, Oct.mul, Oct.nrm, Oct.conj, Oct.add, Oct.smul, Oct.mk.injEq]
  grind

theorem sharp_sharp_b (X : Alb) : X.sharp.sharp.b = X.norm * X.b := by
  cases X with
  | mk a b c x y z =>
  cases x; cases y; cases z
  simp only [Alb.sharp, Alb.norm, tr2, Oct.mul, Oct.nrm, Oct.conj, Oct.add, Oct.smul]
  grind

theorem sharp_sharp_c (X : Alb) : X.sharp.sharp.c = X.norm * X.c := by
  cases X with
  | mk a b c x y z =>
  cases x; cases y; cases z
  simp only [Alb.sharp, Alb.norm, tr2, Oct.mul, Oct.nrm, Oct.conj, Oct.add, Oct.smul]
  grind

theorem sharp_sharp_y (X : Alb) : X.sharp.sharp.y = Oct.smul X.norm X.y := by
  cases X with
  | mk a b c x y z =>
  cases x; cases y; cases z
  simp only [Alb.sharp, Alb.norm, tr2, Oct.mul, Oct.nrm, Oct.conj, Oct.add, Oct.smul, Oct.mk.injEq]
  grind

theorem sharp_sharp_z (X : Alb) : X.sharp.sharp.z = Oct.smul X.norm X.z := by
  cases X with
  | mk a b c x y z =>
  cases x; cases y; cases z
  simp only [Alb.sharp, Alb.norm, tr2, Oct.mul, Oct.nrm, Oct.conj, Oct.add, Oct.smul, Oct.mk.injEq]
  grind

def Alb.scale (s : Int) (X : Alb) : Alb :=
  { a := s * X.a, b := s * X.b, c := s * X.c, x := Oct.smul s X.x, y := Oct.smul s X.y, z := Oct.smul s X.z }

theorem alb_ext (P Q : Alb) (ha : P.a = Q.a) (hb : P.b = Q.b) (hc : P.c = Q.c)
    (hx : P.x = Q.x) (hy : P.y = Q.y) (hz : P.z = Q.z) : P = Q := by
  cases P; cases Q; simp only at ha hb hc hx hy hz; subst ha hb hc hx hy hz; rfl

/-- Freudenthal adjoint identity (X#)# = N(X) X as an equality in h3(O). -/
theorem sharp_sharp (X : Alb) : X.sharp.sharp = X.scale X.norm :=
  alb_ext _ _ (sharp_sharp_a X) (sharp_sharp_b X) (sharp_sharp_c X)
    (sharp_sharp_x X) (sharp_sharp_y X) (sharp_sharp_z X)

theorem tform_scale (s : Int) (X Y : Alb) : (X.scale s).tform Y = s * X.tform Y := by
  cases X with
  | mk a b c x y z =>
  cases Y with
  | mk a2 b2 c2 x2 y2 z2 =>
  cases x; cases y; cases z; cases x2; cases y2; cases z2
  simp only [Alb.scale, Alb.tform, Oct.smul, Oct.dot]
  grind

theorem tform_comm (X Y : Alb) : X.tform Y = Y.tform X := by
  cases X with
  | mk a b c x y z =>
  cases Y with
  | mk a2 b2 c2 x2 y2 z2 =>
  cases x; cases y; cases z; cases x2; cases y2; cases z2
  simp only [Alb.tform, Oct.dot]
  grind

/-- N(X#) = N(X)^2, derived from T(Y#, Y) = 3 N(Y) at Y = X# and (X#)# = N(X) X. -/
theorem norm_sharp (X : Alb) : X.sharp.norm = X.norm * X.norm := by
  have h1 := tform_sharp_self X.sharp
  rw [sharp_sharp X, tform_scale, tform_comm, tform_sharp_self] at h1
  grind

end Slate453

#print axioms Slate453.composition
#print axioms Slate453.alternative_left
#print axioms Slate453.moufang_middle
#print axioms Slate453.not_associative
#print axioms Slate453.tform_sharp_self
#print axioms Slate453.sharp_sharp_a
#print axioms Slate453.sharp_sharp_x
#print axioms Slate453.sharp_sharp_b
#print axioms Slate453.sharp_sharp_c
#print axioms Slate453.sharp_sharp_y
#print axioms Slate453.sharp_sharp_z
#print axioms Slate453.sharp_sharp
#print axioms Slate453.norm_sharp
