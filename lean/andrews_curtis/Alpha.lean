import Init

namespace Alpha

-- Rewriting a factor by left multiplication with a conjugated relator.
structure Laws (G : Type) where
  mul : G -> G -> G
  iv : G -> G
  one : G
  assoc : forall x y z, mul (mul x y) z = mul x (mul y z)
  cancel : forall x, mul (iv x) x = one
  idl : forall x, mul one x = x

section Group
variable {G : Type} (g : Laws G)
local infixl:70 " ** " => g.mul

theorem substitution (p u v s : G) :
    (p ** (v ** g.iv u) ** g.iv p) ** (p ** (u ** s)) = p ** (v ** s) := by
  rw [g.assoc, g.assoc (g.iv p) p (u ** s) |>.symm, g.cancel, g.idl]
  rw [g.assoc, g.assoc, g.assoc (g.iv u) u s |>.symm, g.cancel, g.idl]

theorem undoNielsen (a b : G) : g.iv b ** (b ** a) = a := by
  rw [<- g.assoc, g.cancel, g.idl]
end Group

inductive Letter where
  | x | y | X | Y
  deriving DecidableEq
open Letter
abbrev Word := List Letter
abbrev Pair := Word × Word

def bar : Letter -> Letter
  | x => X
  | X => x
  | y => Y
  | Y => y

theorem barTwice (a : Letter) : bar (bar a) = a := by cases a <;> rfl

def push (left : Word) (a : Letter) : Word :=
  match left with
  | [] => [a]
  | b :: tail => if bar b = a then tail else a :: left

def red (w : Word) : Word := (w.foldl push []).reverse
def inv (w : Word) := w.reverse.map bar

inductive Action where
  | invert
  | conj (c : Letter)
  | append (negative : Bool)
  | prepend (negative : Bool)

def change (a b : Word) : Action -> Word
  | .invert => inv a
  | .conj c => red ([c] ++ a ++ [bar c])
  | .append s => red (a ++ (if s then inv b else b))
  | .prepend s => red ((if s then inv b else b) ++ a)

inductive Move where
  | swap
  | left (op : Action)
  | right (op : Action)

def step (p : Pair) : Move -> Pair
  | .swap => (p.2,p.1)
  | .left op => (change p.1 p.2 op,p.2)
  | .right op => (p.1,change p.2 p.1 op)

inductive Reach : Pair -> Pair -> Prop where
  | done (p) : Reach p p
  | next (p m q) : Reach (step p m) q -> Reach p q

theorem replay (p : Pair) (ops : List Move) : Reach p (ops.foldl step p) := by
  induction ops generalizing p with
  | nil => exact Reach.done p
  | cons m tail ih => exact Reach.next p m _ (ih (step p m))

def cc (a b t : Bool) := Bool.xor t (a && b)

theorem ccTwice (a b t : Bool) : cc a b (cc a b t) = t := by
  cases a <;> cases b <;> cases t <;> rfl

def cross (c a b : Bool) : Bool × Bool :=
  let d := Bool.xor b a
  let e := cc c d a
  (e, Bool.xor d e)

theorem crossSpec (c a b : Bool) :
    cross c a b = if c then (b,a) else (a,b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem crossTwice (c a b : Bool) :
    cross c (cross c a b).1 (cross c a b).2 = (a,b) := by
  cases a <;> cases b <;> cases c <;> rfl

def adder (a b c d e f : Bool) : Bool × Bool × Bool × Bool × Bool × Bool :=
  let u := Bool.xor c d
  let v := cc a b c
  let h := cc v u (Bool.xor (Bool.xor e f) c)
  let w := Bool.xor u v
  let z := cc a b v
  (a,Bool.xor a b,z,Bool.xor z w,e,h)

def majority (u v t : Bool) := (u && v) || ((u || v) && t)

theorem adderSpec (a b c d e f : Bool) :
    adder a b c d e f =
      (a,Bool.xor a b,c,Bool.xor (Bool.xor c d) (a && b),e,
        Bool.xor (Bool.xor e f) (majority c d (a && b))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

#print axioms substitution
#print axioms undoNielsen
#print axioms barTwice
#print axioms replay
#print axioms ccTwice
#print axioms crossSpec
#print axioms crossTwice
#print axioms adderSpec

def height (p : Pair) : List Move -> Nat
  | [] => p.1.length + p.2.length
  | m :: ms => max (p.1.length + p.2.length) (height (step p m) ms)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def akChartMoves : List Move := [
  .swap,
  .left .invert,
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .right .invert,
  .right (.conj Y),
  .right (.conj X),
  .right (.conj Y),
  .right .invert,
  .left (.append false),
  .left (.conj x),
  .right .invert,
  .right .invert,
  .left (.append false),
  .swap,
  .left .invert,
  .right (.conj x),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj Y),
  .right (.conj Y),
  .left .invert,
  .right (.append false),
  .left .invert,
  .right (.conj x),
  .right (.conj y),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj X),
  .left .invert,
  .right (.append false),
  .swap,
  .left (.conj x),
  .left (.conj y),
  .left .invert,
  .left (.conj X),
  .right .invert,
  .left (.conj x),
  .left (.conj x),
  .right (.conj x),
  .right (.conj y),
  .left (.append false),
  .left (.conj Y),
  .left (.conj X),
  .left (.conj y),
  .left (.conj X),
  .left (.conj y),
  .left (.conj x),
  .left (.conj Y),
  .right (.conj Y),
  .right (.conj X),
  .left (.conj y),
  .left (.conj X),
  .left (.conj Y),
  .left (.conj x),
  .right (.conj x),
  .left (.append false),
  .left (.conj X),
  .left (.conj y),
  .left (.conj x),
  .left (.conj Y),
  .right (.conj X),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .right (.conj x),
  .right (.conj y),
  .left (.append false),
  .left (.conj Y),
  .left (.conj X),
  .left (.conj y),
  .left (.conj x),
  .left (.conj Y),
  .left (.conj Y),
  .right (.conj Y),
  .right (.conj X)]
theorem akChart : Reach ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) ([X,X,X,X,y,y,y],[X,Y,X,y,x,y]) := by
  exact replay ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) akChartMoves
#print axioms akChart
def akChartShort : List Move := [
  .right (.conj X),
  .right (.conj X),
  .left .invert,
  .left (.conj X),
  .left (.conj Y),
  .right (.prepend false),
  .right (.conj x),
  .right (.prepend false),
  .right (.conj y),
  .right (.conj x),
  .right (.conj Y),
  .left (.conj y),
  .right (.prepend false),
  .right (.conj x),
  .right (.prepend false),
  .right (.conj x),
  .right (.prepend false),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj X),
  .left (.conj Y),
  .right (.prepend false),
  .right (.conj x),
  .right (.prepend false),
  .right (.conj y),
  .swap,
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .right (.conj X)]
theorem akChartCompact : Reach ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) ([X,X,X,X,y,y,y],[X,Y,X,y,x,y]) := by
  exact replay ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) akChartShort
theorem akChartPeak : height ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) akChartShort = 15 := by rfl
#print axioms akChartCompact
#print axioms akChartPeak

def akEscapeMoves : List Move := [
  .swap,
  .left .invert,
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .right .invert,
  .right (.conj Y),
  .right (.conj X),
  .right (.conj Y),
  .left .invert,
  .right (.append false),
  .left .invert,
  .right (.conj x),
  .right .invert,
  .right .invert,
  .right (.conj y),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj X),
  .left (.append false),
  .left (.conj x),
  .left .invert,
  .left (.conj y),
  .left (.conj X),
  .left (.conj Y),
  .right .invert,
  .right (.conj x),
  .right (.conj y),
  .right (.conj X),
  .right (.conj Y),
  .left (.conj y),
  .left (.conj x),
  .left (.conj Y),
  .right (.append false),
  .left (.conj y),
  .left (.conj X),
  .left (.conj Y),
  .right (.conj x),
  .right (.conj x),
  .right (.conj Y),
  .right .invert,
  .right (.conj X),
  .right (.conj X),
  .right (.conj y),
  .left .invert,
  .left (.conj y),
  .left (.conj x),
  .right (.append false),
  .swap,
  .left (.conj X),
  .right .invert,
  .right (.conj X),
  .right (.conj Y),
  .right .invert,
  .right (.conj y),
  .right (.conj x),
  .left (.append false),
  .left (.conj X),
  .right .invert,
  .right (.conj X),
  .right (.conj Y),
  .left (.conj Y),
  .left (.conj x),
  .right (.append false),
  .left (.conj X),
  .left (.conj y),
  .right (.conj x),
  .right (.conj x),
  .right (.conj y),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .left (.conj Y),
  .left (.conj x),
  .right (.append false),
  .left (.conj X),
  .left (.conj y),
  .right (.conj x),
  .right (.conj x),
  .right (.conj y),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .left .invert,
  .left (.conj x),
  .right (.append false),
  .left .invert,
  .left (.conj X),
  .right (.conj x),
  .right (.conj x),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .left (.conj Y),
  .left (.conj x),
  .right (.append false),
  .left (.conj X),
  .left (.conj y),
  .right (.conj x),
  .right (.conj x),
  .right (.conj y),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .left (.conj Y),
  .right (.append false),
  .left (.conj y),
  .right (.conj x),
  .right (.conj x),
  .right (.conj x),
  .right (.conj y),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .left (.conj x),
  .right .invert,
  .left (.append false),
  .swap,
  .left .invert,
  .right (.conj x),
  .right (.conj x),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj X),
  .right .invert,
  .right (.conj X),
  .right (.conj X)]
theorem akEscape : Reach ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) ([X,X,X,y,x,Y,Y],[X,X,Y,Y,x,y]) := by
  exact replay ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) akEscapeMoves
#print axioms akEscape
def akEscapeShort : List Move := [
  .left (.conj X),
  .left (.conj Y),
  .right .invert,
  .right (.conj X),
  .right (.conj X),
  .left (.prepend false),
  .left .invert,
  .left (.conj y),
  .left (.conj x),
  .left (.conj Y),
  .right (.append false),
  .left (.conj y),
  .left (.conj X),
  .right (.conj y),
  .left (.append false),
  .left (.conj X),
  .left (.append false),
  .left (.conj X),
  .left (.append false),
  .right (.conj Y),
  .left .invert,
  .left (.conj x),
  .right (.prepend false),
  .right (.conj y),
  .right (.conj X),
  .left (.conj x),
  .right (.prepend false),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .left .invert,
  .left (.conj X),
  .left (.conj X),
  .right (.append false),
  .right (.conj Y),
  .left .invert,
  .left (.conj x),
  .left (.conj x),
  .right (.prepend false),
  .right (.conj y),
  .right (.conj X),
  .right (.prepend false),
  .right .invert,
  .right (.conj X),
  .left (.append false),
  .left (.conj X),
  .left (.conj X),
  .swap,
  .left (.conj X),
  .left (.conj X),
  .right (.conj X),
  .right (.conj Y)]
theorem akEscapeCompact : Reach ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) ([X,X,X,y,x,Y,Y],[X,X,Y,Y,x,y]) := by
  exact replay ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) akEscapeShort
theorem akEscapePeak : height ([x,y,x,Y,X,Y],[x,x,x,Y,Y,Y,Y]) akEscapeShort = 17 := by rfl
#print axioms akEscapeCompact
#print axioms akEscapePeak

def divisorFiveMoves : List Move := [
  .right .invert,
  .right (.conj x),
  .right (.conj x),
  .right (.conj y),
  .right (.conj y),
  .right (.conj y),
  .right (.conj Y),
  .right (.conj X),
  .left (.prepend false),
  .right (.conj x),
  .right (.conj y),
  .right (.conj Y),
  .right (.conj Y),
  .right (.conj Y),
  .right (.conj X),
  .right (.conj X),
  .right .invert,
  .right .invert,
  .right (.conj x),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj X),
  .left (.prepend false),
  .right (.conj x),
  .right (.conj y),
  .right (.conj X),
  .right (.conj X),
  .right .invert,
  .right .invert,
  .right (.conj x),
  .right (.conj x),
  .right (.conj x),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj X),
  .left (.prepend false),
  .right (.conj x),
  .right (.conj y),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .right (.conj X),
  .right .invert,
  .left (.conj x),
  .left (.conj y),
  .left (.conj X),
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left (.conj x),
  .left (.conj Y),
  .left (.conj y),
  .left (.conj x),
  .right (.prepend false),
  .left (.conj X),
  .left (.conj Y),
  .left (.conj y),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .right (.prepend false),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj Y),
  .left .invert,
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .right (.prepend false),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left .invert,
  .left .invert,
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .left (.conj x),
  .right (.prepend false),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left (.conj X),
  .left .invert,
  .left .invert,
  .left (.conj x),
  .left (.conj x),
  .right (.prepend false),
  .left (.conj X),
  .left (.conj X),
  .left .invert,
  .right .invert,
  .right .invert,
  .right (.conj Y),
  .left (.prepend false),
  .right (.conj y),
  .right .invert,
  .right .invert,
  .right (.conj Y),
  .left (.prepend false),
  .right (.conj y),
  .right .invert,
  .right .invert,
  .right (.conj Y),
  .left (.prepend false),
  .right (.conj y),
  .right .invert,
  .swap,
  .right .invert]
theorem divisorFive : Reach ([X,y,y,y,y,y,x,Y,Y,Y,Y,Y,Y],[X,X,y,y,y,x,Y,Y,Y]) ([x],[y]) := by
  exact replay ([X,y,y,y,y,y,x,Y,Y,Y,Y,Y,Y],[X,X,y,y,y,x,Y,Y,Y]) divisorFiveMoves
#print axioms divisorFive

def stairTwoMoves : List Move := [
  .right (.conj x),
  .right (.conj x),
  .left .invert,
  .right (.prepend false),
  .left .invert,
  .left .invert,
  .left (.conj y),
  .left (.conj y),
  .left (.conj y),
  .right (.prepend false),
  .left (.conj Y),
  .left (.conj Y),
  .left (.conj Y),
  .left .invert,
  .right (.conj X),
  .left .invert,
  .right (.prepend false),
  .left .invert,
  .left .invert,
  .left (.conj y),
  .left (.conj y),
  .left (.conj y),
  .right (.prepend false),
  .left (.conj Y),
  .left (.conj Y),
  .left (.conj Y),
  .left .invert,
  .left .invert,
  .left (.conj y),
  .left (.conj y),
  .left (.conj y),
  .left (.conj y),
  .left (.conj y),
  .left (.conj y),
  .right (.prepend false),
  .left (.conj Y),
  .left (.conj Y),
  .left (.conj Y),
  .left (.conj Y),
  .left (.conj Y),
  .left (.conj Y),
  .left .invert,
  .right (.conj X),
  .right (.conj x),
  .right (.conj y),
  .right (.conj y),
  .right (.conj X),
  .left (.prepend false),
  .right (.conj x),
  .right (.conj Y),
  .right (.conj Y),
  .right (.conj X),
  .right .invert,
  .left (.prepend false),
  .right .invert,
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .left .invert,
  .left (.conj X),
  .right (.prepend false),
  .left (.conj x),
  .left .invert,
  .swap,
  .left .invert]
theorem stairTwo : Reach ([X,y,y,x,Y,Y,Y],[X,X,X,y,y,y,y,x,x,y]) ([x],[y]) := by
  exact replay ([X,y,y,x,Y,Y,Y],[X,X,X,y,y,y,y,x,x,y]) stairTwoMoves
#print axioms stairTwo
end Alpha
