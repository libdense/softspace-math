/-
Item 462: what an integer cocycle can and cannot certify about a pod of beliefs.
Part A (positive): offset beliefs c i j ("j minus i equals c i j") are contradictory exactly when
their class in C1/B1 is nonzero, exactly when one of the based triangle sums is nonzero.
Part B (negative): the unrestricted claim is false, in two independent ways.
-/
namespace Item462

section A
variable {V : Type}

abbrev Cochain (V : Type) := V -> V -> Int

/-- c is a coboundary: some global assignment f explains every belief. -/
def Coboundary (c : Cochain V) : Prop := exists f : V -> Int, forall i j, c i j = f j - f i

def Contradictory (c : Cochain V) : Prop := Not (Coboundary c)

/-- H1 of the pod graph = 1-cochains modulo coboundaries (a graph has no 2-cells). -/
def cohom : Setoid (Cochain V) where
  r a b := Coboundary (fun i j => a i j - b i j)
  iseqv := {
    refl := fun a => Exists.intro (fun _ => 0) (by intro i j; dsimp only; omega)
    symm := by
      intro a b h
      have .intro f hf := h
      exact Exists.intro (fun i => - f i) (by intro i j; have := hf i j; dsimp only at *; omega)
    trans := by
      intro a b c h1 h2
      have .intro f hf := h1
      have .intro g hg := h2
      exact Exists.intro (fun i => f i + g i) (by intro i j; have := hf i j; have := hg i j; dsimp only at *; omega) }

def H1 (V : Type) := Quotient (cohom (V := V))
def cls (c : Cochain V) : H1 V := Quotient.mk cohom c
def zeroClass : H1 V := Quotient.mk cohom (fun _ _ => 0)

theorem cls_zero_iff (c : Cochain V) : cls c = zeroClass <-> Coboundary c := by
  constructor
  . intro h
    have .intro f hf := (Quotient.exact h : Coboundary (fun i j => c i j - 0))
    exact Exists.intro f (by intro i j; have := hf i j; dsimp only at *; omega)
  . intro h
    have .intro f hf := h
    exact Quotient.sound (Exists.intro f (by intro i j; have := hf i j; show c i j - 0 = _; omega))

theorem contradictory_iff_class_nonzero (c : Cochain V) :
    Contradictory c <-> Not (cls c = zeroClass) := by
  unfold Contradictory; rw [cls_zero_iff]

/-- Only triangles through one base vertex need to be checked. -/
theorem coboundary_iff_based (o : V) (c : Cochain V) :
    Coboundary c <-> forall i j, c o i + c i j - c o j = 0 := by
  constructor
  . intro h i j
    have .intro f hf := h
    have h1 := hf o i; have h2 := hf i j; have h3 := hf o j; omega
  . intro h
    exact Exists.intro (fun i => c o i) (by intro i j; have := h i j; dsimp only; omega)
end A

/-- Pod of four agents, six antisymmetric integer beliefs, three triangle sums. -/
structure Pod4 where
  c01 : Int
  c02 : Int
  c03 : Int
  c12 : Int
  c13 : Int
  c23 : Int

def Pod4.consistent (p : Pod4) : Prop := exists f0 f1 f2 f3 : Int,
  p.c01 = f1 - f0 /\ p.c02 = f2 - f0 /\ p.c03 = f3 - f0 /\
  p.c12 = f2 - f1 /\ p.c13 = f3 - f1 /\ p.c23 = f3 - f2

/-- Constant work: 3 sums, 3 comparisons. -/
def Pod4.alarm (p : Pod4) : Bool :=
  Not (p.c01 + p.c12 - p.c02 = 0 /\ p.c01 + p.c13 - p.c03 = 0 /\ p.c02 + p.c23 - p.c03 = 0)

theorem pod4_alarm_iff (p : Pod4) : p.alarm = true <-> Not p.consistent := by
  unfold Pod4.alarm
  rw [decide_eq_true_iff]
  constructor
  . intro h hc
    have .intro f0 (.intro f1 (.intro f2 (.intro f3 (.intro a (.intro b (.intro c (.intro d (.intro e f)))))))) := hc
    exact h (And.intro (by omega) (And.intro (by omega) (by omega)))
  . intro h hc
    have .intro a (.intro b c) := hc
    refine h (Exists.intro 0 (Exists.intro p.c01 (Exists.intro p.c02 (Exists.intro p.c03 ?_))))
    exact And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (by omega) (And.intro (by omega) (by omega)))))

/-- One edge changes one belief: the triangle sums update by adding the change, O(1). -/
theorem triangle_update (a b c d : Int) : (a + (b + d) - c) = (a + b - c) + d := by omega

section B
/-- B1. Agreement is not truth: for any true offsets that the pod gets wrong,
    a pod can agree on wrong values and the class is still zero. -/
theorem consistent_but_false (truth : Bool -> Int) :
    exists belief : Bool -> Int,
      Not (belief true - belief false = truth true - truth false) /\
      Coboundary (fun i j => belief j - belief i) := by
  refine Exists.intro (fun b => if b then truth true + 1 else truth false) (And.intro ?_ ?_)
  . simp; omega
  . exact Exists.intro _ (fun _ _ => rfl)

/-
B2. A contradictory pod whose integer obstruction vanishes for every local section.
Three agents; agent 1 relates (x,y), agent 2 relates (y,z), agent 3 relates (z,x),
all variables three-valued. Supports:
  R1 = {0-0, 1-1, 2-2}, R2 = {0-0, 0-1, 1-0, 1-2, 2-2}, R3 = {0-2, 1-1, 2-0}.
-/
def R1 (x y : Fin 3) : Bool := x == y
def R2 (y z : Fin 3) : Bool :=
  (y == 0 && z == 0) || (y == 0 && z == 1) || (y == 1 && z == 0) || (y == 1 && z == 2) || (y == 2 && z == 2)
def R3 (z x : Fin 3) : Bool := (z == 0 && x == 2) || (z == 1 && x == 1) || (z == 2 && x == 0)

/-- No joint assignment satisfies the three agents. -/
theorem pod_contradictory :
    Not (exists x y z : Fin 3, R1 x y = true /\ R2 y z = true /\ R3 z x = true) := by decide

/-- Neighbouring agents never notice: every allowed local pair extends to both neighbours. -/
theorem pod_locally_consistent :
    (forall y : Fin 3, (exists x, R1 x y = true) /\ (exists z, R2 y z = true)) /\
    (forall z : Fin 3, (exists y, R2 y z = true) /\ (exists x, R3 z x = true)) /\
    (forall x : Fin 3, (exists z, R3 z x = true) /\ (exists y, R1 x y = true)) := by decide

def sum3 (f : Fin 3 -> Int) : Int := f 0 + f 1 + f 2

/-- An integer-linear gluing that starts from the single local section (s, s) of agent 1. -/
structure Gluing (s : Fin 3) where
  b : Fin 3 -> Fin 3 -> Int
  c : Fin 3 -> Fin 3 -> Int
  suppB : forall y z, R2 y z = false -> b y z = 0
  suppC : forall z x, R3 z x = false -> c z x = 0
  margY : forall y, sum3 (b y) = if y = s then 1 else 0
  margZ : forall z, sum3 (fun y => b y z) = sum3 (c z)
  margX : forall x, sum3 (fun z => c z x) = if x = s then 1 else 0

def tab (l : List Int) (i j : Fin 3) : Int := l.getD (3 * i.val + j.val) 0

def glue0 : Gluing 0 :=
  { b := tab [1,0,0, -1,0,1, 0,0,0], c := tab [0,0,0, 0,0,0, 1,0,0],
    suppB := by decide, suppC := by decide, margY := by decide, margZ := by decide, margX := by decide }
def glue1 : Gluing 1 :=
  { b := tab [-1,1,0, 1,0,0, 0,0,0], c := tab [0,0,0, 0,1,0, 0,0,0],
    suppB := by decide, suppC := by decide, margY := by decide, margZ := by decide, margX := by decide }
def glue2 : Gluing 2 :=
  { b := tab [0,0,0, 1,0,-1, 0,0,1], c := tab [0,0,1, 0,0,0, 0,0,0],
    suppB := by decide, suppC := by decide, margY := by decide, margZ := by decide, margX := by decide }

/-- Every local section glues over the integers, so no integer cocycle built from the
    linearised belief sheaf can see the contradiction. -/
theorem integer_obstruction_blind : forall s : Fin 3, Nonempty (Gluing s)
  | 0 => Nonempty.intro glue0
  | 1 => Nonempty.intro glue1
  | 2 => Nonempty.intro glue2
end B

end Item462
#print axioms Item462.contradictory_iff_class_nonzero
#print axioms Item462.coboundary_iff_based
#print axioms Item462.pod4_alarm_iff
#print axioms Item462.consistent_but_false
#print axioms Item462.pod_contradictory
#print axioms Item462.integer_obstruction_blind
