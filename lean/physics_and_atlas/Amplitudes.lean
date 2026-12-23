import Std
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

namespace Amplitudes

/- Labels are 1-based. A face mask uses bit k to record vertex k.
   The five signs are precisely (-1)^r for the omitted vertex. -/
def pairs (n gap : Nat) : List (Nat × Nat) :=
  let l := (List.range (n - 2)).map (· + 2)
  l.flatMap fun i => (l.filter (i + gap ≤ ·)).map fun j => (i,j)

def faces (ij : Nat × Nat) : List (Nat × Bool) :=
  let a := 2 ^ ij.1
  let b := 2 ^ ij.2
  let total := 2 + 3 * a + 3 * b
  [(total - 2, true), (total - a, false), (total - 2*a, true),
   (total - b, false), (total - 2*b, true)]

def physical (n : Nat) : List Nat :=
  let edge := fun i => 2^i + 2^(i%n+1)
  let starts := (List.range n).map (· + 1)
  starts.flatMap fun i =>
    (starts.filter fun j => i+1 < j && !(i == 1 && j == n)).map fun j => edge i + edge j

def treeOK (n nCell nExt nInt : Nat) : Bool :=
  let t := pairs n 2
  let fs := t.flatMap faces
  let ext := physical n
  let hits := fun f => (fs.filter fun p => p.1 == f).map Prod.snd
  t.length == nCell && ext.length == nExt && fs.length == nExt + 2*nInt &&
    ext.all (fun f => (hits f).length == 1) &&
    fs.all fun p =>
      ext.contains p.1 ||
        (hits p.1 == [true, false] || hits p.1 == [false, true])

def ordered (i j : Nat) := (min i j, max i j)

def loopOK (n nCell nDouble nSimplePairs : Nat) : Bool :=
  let t := pairs n 1
  let poles := (List.range (n-3)).map (· + 3)
  t.length == nCell && poles.length == nDouble &&
    poles.length * (n-4) == nSimplePairs &&
    poles.all fun r =>
      let incident := t.filter fun (i,j) =>
        i == r-1 || i == r || j == r-1 || j == r
      let others := ((List.range (n-2)).map (· + 2)).filter fun k => k != r-1 && k != r
      incident.length == 1 + 2*others.length && incident.contains (r-1,r) &&
        others.length == n-4 && others.all fun k =>
          incident.contains (ordered (r-1) k) && incident.contains (ordered r k)

-- nonzero ordered pairs in the exterior product of the two Kermit rows
def support (i j : Nat) : List (Nat × Nat) :=
  ([(1,i),(1,i+1),(1,j),(1,j+1),(i,j),(i,j+1),(i+1,j),(i+1,j+1)] :
    List (Nat × Nat)).filter fun (a,b) => a != b

-- parity of the inversions across two sorted pairs
def oddTerm (a b c d : Nat) : Bool :=
  xor (xor (a > c) (a > d)) (xor (b > c) (b > d))

def signOK (i j c d : Nat) (odd : Bool) : Bool :=
  let ts := (support i j).filter fun (a,b) => a != c && a != d && b != c && b != d
  !ts.isEmpty && ts.all fun (a,b) => oddTerm a b c d == odd

def orientations (n : Nat) : Bool :=
  (pairs n 2).all (fun (i,j) => 1 < i && i+1 < j && j+1 ≤ n) &&
  (pairs n 1).all fun (i,j) =>
    (support i j).all (fun (a,b) => a < b) &&
    ((List.range (n-1)).map (· + 2)).all fun k =>
      signOK i j (k-1) k false && signOK i j 1 k (i < k && k ≤ j)

theorem signs6 : orientations 6 = true := by decide
theorem signs7 : orientations 7 = true := by decide
#print axioms signs6
#print axioms signs7

theorem tree6 : treeOK 6 3 9 3 = true := by decide
theorem tree7 : treeOK 7 6 14 8 = true := by decide
theorem loop6 : loopOK 6 6 3 6 = true := by decide
theorem loop7 : loopOK 7 10 4 12 = true := by decide

#print axioms tree6
#print axioms tree7
#print axioms loop6
#print axioms loop7

open Lean.Grind
open Semiring (mul_assoc mul_one zero_mul left_distrib right_distrib pow_two)
open CommRing (mul_comm)
open Ring (sub_eq_add_neg)

section RingLemmas
variable {F : Type} [CommRing F]

private theorem regroup (a b c d : F) : a*b*(c*d) = a*c*(b*d) := by
  rw [mul_assoc, ← mul_assoc b, mul_comm b c, mul_assoc c, ← mul_assoc]

private theorem sq (a b : F) : (a*b)^2 = a^2*b^2 := by
  rw [pow_two, pow_two, pow_two, regroup]

private theorem inverseNeg (a b : F) (h : a + b = 0) : a = -b := by
  calc
    a = a + 0 := (Semiring.add_zero a).symm
    _ = a + (b + -b) := by rw [Semiring.add_comm b, Ring.neg_add_cancel]
    _ = -b := by rw [← Semiring.add_assoc, h, Semiring.add_comm, Semiring.add_zero]

private theorem neg_mul (a b : F) : -a * b = -(a*b) := by
  apply inverseNeg
  rw [← right_distrib, Ring.neg_add_cancel, zero_mul]

private theorem mul_neg (a b : F) : a * -b = -(a*b) := by
  rw [mul_comm, neg_mul, mul_comm b a]

private theorem negNeg (a : F) : - -a = a := by
  symm
  apply inverseNeg
  rw [Semiring.add_comm, Ring.neg_add_cancel]

private theorem twoNeg (a b : F) : -a * -b = a*b := by
  rw [neg_mul, mul_neg, negNeg]

private theorem den (u a w : F) : u*a*a*w = a^2*(u*w) := by
  rw [mul_assoc u, mul_comm u, mul_assoc, pow_two]

private theorem num (t a v : F) : t*(a*v)^2 = t*v^2*a^2 := by
  rw [sq, mul_comm (a^2), mul_assoc]

/- The common factor t includes the Parke-Taylor prefactor.
   Work over an arbitrary commutative ring, before any division. -/
theorem opposite (t a b x : F) :
    t*a*(-(b*x)) + t*b*(a*x) = 0 := by
  rw [mul_neg, regroup t a b x, Ring.neg_add_cancel]

theorem loopCleared (a b u v w t : F) :
    t*(a*v)^2*(-u*b*b*w) + t*(b*v)^2*(u*a*a*w) = 0 := by
  rw [num, num, den, den, neg_mul, mul_neg]
  exact opposite _ _ _ _

theorem treeCleared (a b x t : F) :
    t*a^4*(-b^4*x) + t*b^4*(a^4*x) = 0 := by
  rw [neg_mul]
  exact opposite _ _ _ _

/- On adjacent Kermits, coordinates of A and B in the quotient
   basis (r-1,r,r+1) have outer entries (u,w) and (y,v).
   The reference four-minor is s and the spurious bracket is s*(w*y-u*v). -/
theorem adjacent (s u v w y : F) :
    ((-(s*w))*(-(s*y)) - (-(s*v))*(-(s*u)))^2 =
    (s*(w*y-u*v))^2 * s^2 := by
  rw [twoNeg, twoNeg, regroup s w s y, regroup s v s u, mul_comm v u,
      sub_eq_add_neg, ← mul_neg, ← left_distrib, ← sub_eq_add_neg,
      mul_assoc, sq s (s*(w*y-u*v)), mul_comm]

-- The other four alternating cofactors after one vertex is omitted.
private theorem treeProduct (a u v w z : F) :
    u*a*(v*a)*(w*a)*(z*a) = a^4*(u*v*w*z) := by
  rw [mul_assoc (u*a*(v*a)), regroup u a v a, regroup w a z a,
      regroup (u*v) (a*a), mul_comm (u*v*(w*z)), ← mul_assoc (u*v),
      ← mul_assoc (a*a) a a, ← pow_two a, ← Semiring.pow_succ a 2, ← Semiring.pow_succ a 3]

theorem treeRestrictions (a u v w z : F) :
    let p := a^4*(u*v*w*z)
    (-(u*a))*(v*a)*(-(w*a))*(z*a) = p ∧
    (u*a)*(v*a)*(-(w*a))*(z*a) = -p ∧
    (u*a)*(-(v*a))*(-(w*a))*(z*a) = p ∧
    (u*a)*(-(v*a))*(w*a)*(z*a) = -p ∧
    (u*a)*(-(v*a))*(w*a)*(-(z*a)) = p := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [neg_mul, twoNeg, treeProduct]
  · rw [mul_neg, neg_mul, treeProduct]
  · rw [mul_neg (u*a), twoNeg, treeProduct]
  · rw [mul_neg, neg_mul, neg_mul, treeProduct]
  · rw [mul_neg (u*a), neg_mul, twoNeg, treeProduct]

private theorem triple (a w x : F) : w*a*(-(x*a))*a = -((x*w)*(a*a*a)) := by
  rw [mul_neg, neg_mul, regroup w a x a, mul_comm w x, mul_assoc (x*w)]

theorem dlog (x w y z a b : F) :
    (w*a*(-(x*a))*a) * ((-(z*b))*(y*b)*b) =
    (-(a*b))^2 * (a*b) * (x*w*y*z) := by
  rw [mul_comm (-(z*b)), triple, triple, twoNeg, regroup (x*w),
      regroup (a*a) a (b*b) b, regroup a a b b, mul_comm z y,
      ← mul_assoc (x*w), mul_comm (x*w*y*z), pow_two, twoNeg]

-- affine spinors, with u=x-a, v=b-x and d=r-x
theorem parkeTaylor (u v d : F) :
    (u+v)*d = (u+d)*v + (d-v)*u := by
  rw [sub_eq_add_neg, right_distrib, right_distrib, right_distrib,
      neg_mul, mul_comm v u, Semiring.add_comm (u*v), Semiring.add_assoc,
      Semiring.add_comm (d*u), ← Semiring.add_assoc (u*v), Semiring.add_comm (u*v),
      Ring.neg_add_cancel, Semiring.add_comm (0:F), Semiring.add_zero,
      mul_comm u d, mul_comm v d, Semiring.add_comm (d*u)]

end RingLemmas
#print axioms treeRestrictions
#print axioms dlog
#print axioms parkeTaylor

section FieldLemmas
variable {F : Type} [Field F]

private theorem removeFactor (x y : F) (h : x*y = 0) (hy : y ≠ 0) : x = 0 := by
  have he : x*y*y⁻¹ = 0 := by rw [h, zero_mul]
  rw [mul_assoc, Field.mul_inv_cancel hy, mul_one] at he
  exact he

private theorem sumZero (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a*d + c*b = 0) : a/b + c/d = 0 := by
  apply removeFactor _ b _ hb
  apply removeFactor _ d _ hd
  rw [right_distrib, right_distrib, Field.div_mul_cancel hb,
      mul_assoc (c/d), mul_comm b d, ← mul_assoc (c/d), Field.div_mul_cancel hd]
  exact h

theorem treeResidue (a b x t : F) (ha : a^4*x ≠ 0) (hb : -b^4*x ≠ 0) :
    t*a^4/(a^4*x) + t*b^4/(-b^4*x) = 0 :=
  sumZero _ _ _ _ ha hb (treeCleared _ _ _ _)

theorem loopResidue (a b u v w t : F) (ha : u*a*a*w ≠ 0) (hb : -u*b*b*w ≠ 0) :
    t*(a*v)^2/(u*a*a*w) + t*(b*v)^2/(-u*b*b*w) = 0 :=
  sumZero _ _ _ _ ha hb (loopCleared _ _ _ _ _ _)

end FieldLemmas
#print axioms opposite
#print axioms treeCleared
#print axioms loopCleared
#print axioms adjacent
#print axioms treeResidue
#print axioms loopResidue
end Amplitudes
