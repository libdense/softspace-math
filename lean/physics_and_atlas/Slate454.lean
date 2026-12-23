/-
  Slate #454 (fake monster Lie algebra), kernel-checked. Pure Lean 4.37.1 core, no Mathlib,
  no sorry, no native_decide.
  (1) c(k) := sum_j r_Leech(j) p_24(1 + k - j) (root multiplicities p_24(1 - lambda^2/2)
      summed over Leech fibers, with theta_Leech = E4^3 - 720 Delta) equals the coefficient
      of q^k in j(q) - 720 for k = -1 .. 24.
  (2) The specialized denominator identity
        (q - p) prod_n (1-q^n)^24 prod_m (1-p^m)^24 prod_{m,n>=1} (1 - p^m q^n)^c(mn)
          = E4(p)^3 Delta(q) - Delta(p) E4(q)^3
      holds for every coefficient p^a q^b with a, b <= 5.
-/
namespace Slate454

def cf (a : List Int) (i : Nat) : Int := a.getD i 0
def conv (a b : List Int) (k : Nat) : Int :=
  (List.range (k+1)).foldl (fun acc i => acc + cf a i * cf b (k - i)) 0
def mulT (n : Nat) (a b : List Int) : List Int := (List.range n).map (conv a b)

def mulOneMinus (n k : Nat) (a : List Int) : List Int :=
  (List.range n).map (fun i => cf a i - (if k <= i then cf a (i - k) else 0))

def unit (n : Nat) : List Int := (List.range n).map (fun i => if i == 0 then 1 else 0)
def iterN (f : List Int -> List Int) : Nat -> List Int -> List Int
  | 0, a => a
  | t+1, a => iterN f t (f a)

/-- prod_{k>=1} (1 - q^k)^24 -/
def eta24 (n : Nat) : List Int :=
  (List.range (n - 1)).foldl (fun acc k => iterN (mulOneMinus n (k+1)) 24 acc) (unit n)
/-- inverse of a series with constant term 1 -/
def invStep (a : List Int) (out : List Int) (k : Nat) : List Int :=
  out ++ [-( (List.range k).foldl (fun acc j => acc + cf a (j+1) * cf out (k - 1 - j)) 0 )]
def invT (n : Nat) (a : List Int) : List Int :=
  (List.range (n - 1)).foldl (fun out k => invStep a out (k+1)) [1]

/-- prod_{k>=1} (1 - q^k)^-24 : p_24 -/
def p24 (n : Nat) : List Int := invT n (eta24 n)

def sigma3 (m : Nat) : Int :=
  (List.range (m+1)).foldl (fun acc d => if d > 0 && m % d == 0 then acc + ((d : Int)^3) else acc) 0
def e4 (n : Nat) : List Int := (List.range n).map (fun m => if m == 0 then 1 else 240 * sigma3 m)
def delta (n : Nat) : List Int := (List.range n).map (fun i => if i == 0 then 0 else cf (eta24 n) (i - 1))
def e43 (n : Nat) : List Int := mulT n (mulT n (e4 n) (e4 n)) (e4 n)
def thetaLeech (n : Nat) : List Int := List.zipWith (fun x y => x - 720 * y) (e43 n) (delta n)

/-- c(k) for k = -1 .. : stored at index k + 1 -/
def cFib (n : Nat) : List Int :=
  let th := thetaLeech (n + 2)
  let pp := p24 (n + 2)
  (List.range n).map (fun i => (List.range (i+1)).foldl (fun acc j => acc + cf th j * cf pp (i - j)) 0)

/-- j(q) - 720 = E4^3 / (q prod (1-q^k)^24): coefficient of q^(i-1) at index i -/
def jMinus720 (n : Nat) : List Int :=
  let s := mulT n (e43 n) (p24 n)
  (List.range n).map (fun i => cf s i - (if i == 1 then 720 else 0))

theorem fiber_sums_are_j_minus_720 : cFib 26 = jMinus720 26 := by decide +kernel

theorem leech_theta_head : (thetaLeech 4).take 3 = [1, 0, 196560] := by decide +kernel

/-! bivariate series as List (List Int), index [a][b] = coefficient of p^a q^b -/

def bf (g : List (List Int)) (a b : Nat) : Int := (g.getD a []).getD b 0

def fromFn (n : Nat) (f : Nat -> Nat -> Int) : List (List Int) :=
  (List.range (n+1)).map (fun a => (List.range (n+1)).map (fun b => f a b))

def binom (e : Int) (k : Nat) : Int :=
  ((List.range k).foldl (fun (acc : Int) (i : Nat) => acc * (e - (i : Int))) 1) /
    ((List.range k).foldl (fun (acc : Int) (i : Nat) => acc * ((i : Int) + 1)) 1)

/-- multiply by (1 - p^m q^n)^e, truncated at degree n0 in each variable -/
def mulFactor (n0 m n : Nat) (e : Int) (g : List (List Int)) : List (List Int) :=
  fromFn n0 (fun a b =>
    (List.range (n0 + 1)).foldl (fun acc k =>
      if k * m <= a && k * n <= b then
        acc + bf g (a - k * m) (b - k * n) * (if k % 2 == 0 then binom e k else -binom e k)
      else acc) 0)

def lhsG (n0 : Nat) : List (List Int) :=
  let eq := eta24 (n0 + 1)
  let c := cFib (n0 * n0 + 2)
  let g0 := fromFn n0 (fun a b => cf eq a * cf eq b)
  (List.range n0).foldl (fun g m =>
    (List.range n0).foldl (fun g2 n => mulFactor n0 (m+1) (n+1) (cf c ((m+1) * (n+1) + 1)) g2) g) g0

def lhsF (n0 : Nat) : List (List Int) :=
  let g := lhsG n0
  fromFn n0 (fun a b => (if b >= 1 then bf g a (b - 1) else 0) - (if a >= 1 then bf g (a - 1) b else 0))

def rhs (n0 : Nat) : List (List Int) :=
  let e := e43 (n0 + 1)
  let d := delta (n0 + 1)
  fromFn n0 (fun a b => cf e a * cf d b - cf d a * cf e b)

theorem specialized_denominator_order5 : lhsF 5 = rhs 5 := by decide +kernel

end Slate454

#print axioms Slate454.fiber_sums_are_j_minus_720
#print axioms Slate454.leech_theta_head
#print axioms Slate454.specialized_denominator_order5
