import Init

/- Direct finite certificates. Low bit first, ordered local legs 0..4,
   bulk reference at bit 5. No external evaluator. -/
namespace Happy
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

def bits (n : Nat) := List.range n
def bit (x i : Nat) := (x >>> i) &&& 1
def ones6 (x : Nat) :=
  bit x 0 + bit x 1 + bit x 2 + bit x 3 + bit x 4 + bit x 5

-- Signed local Pauli (-1)^s X^x Z^z packed as x + 64*z + 4096*s.
def xpart (p : Nat) := p &&& 63
def zpart (p : Nat) := (p >>> 6) &&& 63
def times (p q : Nat) :=
  p ^^^ q ^^^ ((ones6 (zpart p &&& xpart q) % 2) <<< 12)
def generators : List Nat := [393,786,1541,1098,63,4032]
def localOp (n : Nat) :=
  (generators.zip (bits 6)).foldl
    (fun p g => if bit n g.2 == 1 then times p g.1 else p) 0

-- Entries are 0, 1 or -1, represented by separate positive and negative masks.
def pos : Nat := 0x8460280000140621
def neg : Nat := 0x1209419669829048
def coeff (i : Nat) : Int := Int.ofNat (bit pos i) - Int.ofNat (bit neg i)
def subbits (m : Nat) := (bits 64).filter fun b => b &&& m == b
def gram (m u v : Nat) : Int :=
  (subbits (63 ^^^ m)).foldl (fun t c => t + coeff (u ||| c) * coeff (v ||| c)) 0
def gramOK (m : Nat) :=
  (subbits m).all fun u => (subbits m).all fun v =>
    gram m u v == if u == v then 4 else 0

theorem perfect_20 : ((bits 64).filter (fun m => ones6 m == 3)).all gramOK = true := by
  decide +kernel
#print axioms perfect_20

def action (p : Nat) :=
  (bits 64).all fun i =>
    let odd := (ones6 (i &&& zpart p) + bit p 12) % 2
    coeff (i ^^^ xpart p) == if odd == 0 then coeff i else -coeff i

theorem signed_stabilizers : (bits 64).all (fun k => action (localOp k)) = true := by
  decide +kernel
#print axioms signed_stabilizers

def weight (k : Nat) :=
  let p := localOp k
  ones6 (xpart p ||| zpart p)
theorem nonzero_weights :
    ((bits 64).filter (fun k => weight k == 0)).length = 1 /\
    ((bits 64).filter (fun k => weight k == 4)).length = 45 /\
    ((bits 64).filter (fun k => weight k == 6)).length = 18 := by decide +kernel
#print axioms nonzero_weights

-- Shared indices 76..100 denote the 25 identity Bell contractions.
def legs (f : Nat) : List Nat :=
  let i := (f + 4) % 5
  let r := 11 * i
  (if f == 0 then [76,77,78,79,80]
   else if f <= 5 then [76+i,81+i,86+i,91+i,96+i]
   else if f <= 10 then [86+i,r,r+1,r+2,r+3]
   else if f <= 15 then [91+i,r+4,r+5,r+6,r+7]
   else [81+(i+1)%5,96+i,r+8,r+9,r+10]) ++ [55+f]

def scatter (f v : Nat) :=
  ((legs f).zip (bits 6)).foldl (fun w e => w ||| (bit v e.2 <<< e.1)) 0
def put (x z s : Nat) := x ||| (z <<< 101) ||| (s <<< 202)
def label (f p : Nat) :=
  put (scatter f (xpart p)) (scatter f (zpart p)) (bit p 12)
def wire (indices : List Nat) :=
  ((bits 21).zip indices).foldl (fun w e => w ^^^ label e.1 (localOp e.2)) 0

-- The equality includes all 50 internal X/Z bits and the product sign.
def wx := [30,10,6,13,0,0,10,9,9,0,0,9,0,13,0,0,3,9,0,0,0]
def wz := [36,14,8,12,0,0,14,0,1,0,0,1,1,12,0,0,6,1,0,0,0]
theorem reconstruct_X : wire wx = put ((1 <<< 55) ||| 0xc400e1c) 0x1ee85abe 1 := by
  decide +kernel
theorem reconstruct_Z : wire wz = put 0x1d12054e ((1 <<< 55) ||| 0x10c98532) 1 := by
  decide +kernel
#print axioms reconstruct_X
#print axioms reconstruct_Z


-- Gaussian elimination of Pauli labels over F2. A row is one packed Nat.
-- Recursive bound on elimination is the number of columns in this slab.
def eliminate (v b : Nat) :=
  if v >= (1 <<< Nat.log2 b) then v ^^^ b else v

def insert : List Nat -> Nat -> List Nat
  | [], x => if x == 0 then [] else [x]
  | b :: bs, x =>
      if x == 0 then b :: bs else
      if Nat.log2 x > Nat.log2 b then x :: b :: bs
      else b :: insert bs (eliminate x b)

def rank (rows : List Nat) := (rows.foldl insert []).length

-- Each restriction of the six rows to three selected local legs has
-- rank six. Thus every X/Z assignment on those three legs has a lift.
theorem every_triple_lifts :
    ((bits 64).filter (fun m => ones6 m == 3)).all (fun m =>
      rank (generators.map fun g => g &&& (65*m)) == 6) = true := by
  decide +kernel
#print axioms every_triple_lifts

def allRows := (bits 21).flatMap fun f => generators.map (label f)
def bonds : Nat := ((1 <<< 25) - 1) <<< 76
def exterior : Nat := (1 <<< 55) - 1

def restrict (m : Nat) :=
  allRows.map fun r => r &&& put m m 0

theorem internal_rank : rank (restrict bonds) = 50 := by decide +kernel
theorem no_bulk_kernel : rank (restrict (bonds ||| exterior)) = 126 := by decide +kernel
#print axioms internal_rank
#print axioms no_bulk_kernel

-- Pack all 55 starts x 56 lengths, one base-4096 digit per interval.
-- A digit index is 56 * start + length. The top bit of every digit is a
-- comparison guard. Bounds on all digits below are <= 96 before guards.
def rep (n : Nat) := ((1 <<< (12*n)) - 1) / 4095
def lanes := rep 3080
def dims := 12 * 3080
def initial : Nat := (bits 55).foldl (fun v s =>
  v + ((rep 56 - rep ((55-s)%55 + 1)) <<< (672*s))) 0
def boundary (i : Nat) :=
  ((initial <<< (672*i)) ||| (initial >>> (dims - 672*i))) &&& lanes

def threshold (v k : Nat) := ((v + (2048-k)*lanes) >>> 11) &&& lanes
def tally (f : Nat -> Nat) := (bits 5).foldl (fun total i => total + f i) 0
def atFace (a : List Nat) (i : Nat) := a.getD (i+1) 0
def root (a : List Nat) := a.getD 0 0

-- Physical incidence counts at leaf and bridge tensors.
def adjacent (a : List Nat) (i kind : Nat) :=
  let b := i*11 + 4*kind
  let t := boundary b + boundary (b+1) + boundary (b+2) + atFace a i
  t + if kind == 2 then atFace a ((i+1)%5) else boundary (b+3)

def outer (a : List Nat) (i k : Nat) := threshold (adjacent a i k) 3

-- Each step first absorbs all possible L, R, B and then updates C, A.
def step (a : List Nat) : List Nat :=
  threshold (tally (atFace a)) 3 ::
  (bits 5).map (fun i => threshold (root a + outer a i 0 + outer a i 1 +
    outer a i 2 + outer a ((i+4)%5) 2) 3)
def iterate : Nat -> List Nat
  | 0 => List.replicate 6 0
  | n+1 => step (iterate n)

-- For each of 6 center and inner face labels the remaining 15 labels
-- minimize independently. For t known legs, min(t,6-t) equals this digit.
def optimalOuter (t : Nat) := t - 2*(threshold t 4 + threshold t 5)
def capacity (a : List Nat) :=
  root a + tally (fun i =>
    atFace a i + (root a ^^^ atFace a i) +
    optimalOuter (adjacent a i 0) + optimalOuter (adjacent a i 1) +
    optimalOuter (adjacent a i 2))

def other (k : Nat) := (bits 6).map fun i => bit k i * lanes

def leDigits (x y : Nat) := threshold (y + 128*lanes - x) 128 == lanes

theorem greedy_fixed_point : iterate 5 = iterate 6 := by decide +kernel
theorem center_intervals : root (iterate 5) % 4095 = 1265 := by decide +kernel
theorem minimum_for_all_intervals :
    (bits 64).all (fun k => leDigits (capacity (iterate 5)) (capacity (other k))) = true := by
  decide +kernel
#print axioms greedy_fixed_point
#print axioms center_intervals
#print axioms minimum_for_all_intervals

-- Certify an isometry on the other side of every greedy cut, including
-- all reference legs there. Never cross back into the already chosen side.
def primal := iterate 5
def backOuter (a : List Nat) (i k : Nat) :=
  let b := 11*i + 4*k
  let t := 4*lanes - boundary b - boundary (b+1) - boundary (b+2)
  let v := if k == 2 then t - lanes + atFace a ((i+1)%5) else t - boundary (b+3)
  (lanes ^^^ outer primal i k) &&& threshold (v + atFace a i) 2

def backStep (a : List Nat) : List Nat :=
  ((lanes ^^^ root primal) &&& threshold (tally (atFace a)) 2) ::
  (bits 5).map (fun i => (lanes ^^^ atFace primal i) &&&
    threshold (root a + backOuter a i 0 + backOuter a i 1 +
      backOuter a i 2 + backOuter a ((i+4)%5) 2) 2)
def back : Nat -> List Nat
  | 0 => List.replicate 6 0
  | n+1 => backStep (back n)

theorem complementary_isometry_schedule :
    back 5 = primal.map (fun x => lanes ^^^ x) /\
    (bits 5).all (fun i => (bits 3).all (fun k =>
      (outer primal i k ^^^ backOuter (back 5) i k) == lanes)) = true := by
  decide +kernel
#print axioms complementary_isometry_schedule

def nabs (a : List Nat) := root a % 4095 + tally fun i =>
  atFace a i % 4095 + outer a i 0 % 4095 + outer a i 1 % 4095 + outer a i 2 % 4095
theorem all_logical_pairs : nabs primal = 31140 := by decide +kernel
#print axioms all_logical_pairs
end Happy
