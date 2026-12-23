/-
  Quintic471.lean - core Lean 4 only (no Mathlib), target toolchain 4.37.1.
  STATUS: written in a sandbox without a Lean toolchain; NOT kernel-checked yet.
  Promotion check:  lean Quintic471.lean
  Expected axioms:  none for every theorem below (no sorryAx, no
  Lean.ofReduceBool).

  Content:
  (1) The whole mirror-map pipeline (periods -> mirror map -> Yukawa ->
      Moebius inversion) evaluated over Z/65521 by the kernel, giving
      n_d mod 65521 for d = 1..6.
  (2) Exact integer layer: K_d = sum_{k | d} k^3 n_k for d = 1..10 with the
      exact n_d and K_d produced by verify_471.py and quintic_471.c.
  (3) The exact n_d reduce mod 65521 to the residues computed in (1).
-/

namespace Quintic471

def P : Nat := 65521

/-- number of series terms; results are exact up to degree L - 2 = 6 -/
def L : Nat := 8

def powModAux (m : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, _, _ => 1
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else
      let r := powModAux m fuel (b * b % m) (e / 2)
      if e % 2 = 1 then b % m * r % m else r

def inv (x : Nat) : Nat := powModAux P 20 (x % P) (P - 2)

def coef (f : List Nat) (i : Nat) : Nat := f.getD i 0

def smul (f g : List Nat) : List Nat :=
  (List.range L).map fun n =>
    (List.range (n + 1)).foldl (fun acc i => (acc + coef f i * coef g (n - i)) % P) 0

def sinvAux (f : List Nat) (c0 : Nat) : Nat -> List Nat -> List Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    let n := acc.length
    let s := (List.range n).foldl
      (fun s k => (s + coef f (k + 1) * coef acc (n - 1 - k)) % P) 0
    sinvAux f c0 fuel (acc ++ [(P - s) % P * c0 % P])

def sinv (f : List Nat) : List Nat :=
  let c0 := inv (coef f 0)
  sinvAux f c0 (L - 1) [c0]

def sexpAux (f : List Nat) : Nat -> List Nat -> List Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    let n := acc.length
    let s := (List.range n).foldl
      (fun s k => (s + (k + 1) * coef f (k + 1) % P * coef acc (n - 1 - k)) % P) 0
    sexpAux f fuel (acc ++ [s * inv n % P])

def sexp (f : List Nat) : List Nat := sexpAux f (L - 1) [1]

def addConst (f : List Nat) (c : Nat) : List Nat :=
  match f with
  | [] => [c % P]
  | x :: xs => ((x + c) % P) :: xs

def scompose (f g : List Nat) : List Nat :=
  (List.range L).reverse.foldl (fun acc k => addConst (smul acc g) (coef f k))
    (List.replicate L 0)

/-- a_n = (5n)!/(n!)^5 mod P via a_{n+1} = a_n (5n+1)...(5n+5)/(n+1)^5 -/
def aSeqAux : Nat -> Nat -> List Nat -> List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let num := (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) * (5 * n + 5) % P
    let nxt := coef acc n * num % P * inv ((n + 1) ^ 5 % P) % P
    aSeqAux fuel (n + 1) (acc ++ [nxt])

def A : List Nat := aSeqAux (L - 1) 0 [1]

def hAux : Nat -> Nat -> Nat -> List Nat -> List Nat
  | 0, _, _, acc => acc
  | fuel + 1, k, h, acc =>
    let h' := (h + inv k) % P
    hAux fuel (k + 1) h' (acc ++ [h'])

/-- harmonic numbers H_0 .. H_{5L} mod P -/
def H : List Nat := hAux (5 * L) 1 0 [0]

def B : List Nat :=
  (List.range L).map fun n =>
    coef A n * 5 % P * ((coef H (5 * n) + P - coef H n) % P) % P

def F : List Nat := smul B (sinv A)

def E : List Nat := sexp F

def shiftUp (w : List Nat) : List Nat := 0 :: w.take (L - 1)

def zIter : Nat -> List Nat -> List Nat
  | 0, z => z
  | fuel + 1, z => zIter fuel (shiftUp (sinv (scompose E z)))

/-- mirror map z(q) mod P -/
def Z : List Nat := zIter (L + 1) (0 :: 1 :: List.replicate (L - 2) 0)

def Wd : List Nat := (List.range L).map fun k => coef Z (k + 1)

def qWp : List Nat := (List.range L).map fun k => k * coef Wd k % P

def ratio : List Nat := addConst (smul qWp (sinv Wd)) 1

def r3 : List Nat := smul (smul ratio ratio) ratio

def Az : List Nat := scompose A Z

def oneMinus : List Nat :=
  (List.range L).map fun k => ((if k = 0 then 1 else 0) + P - 3125 * coef Z k % P) % P

/-- Yukawa coupling K(q) mod P -/
def K : List Nat := (smul r3 (sinv (smul oneMinus (smul Az Az)))).map fun x => 5 * x % P

def nRes : List Nat :=
  let k := fun i => coef K i
  [ k 1,
    (k 2 + P - k 1) % P * inv 8 % P,
    (k 3 + P - k 1) % P * inv 27 % P,
    (k 4 + P - k 2) % P * inv 64 % P,
    (k 5 + P - k 1) % P * inv 125 % P,
    (k 6 + 2 * P - k 3 - k 2 + k 1) % P * inv 216 % P ]

/-- mirror map z = q - 770 q^2 + 171525 q^3 - 81623000 q^4 - ... mod P -/
theorem mirror_map_mod_65521 :
    Z.take 5 = [0, 1, (P - 770 % P) % P, 171525 % P, (P - 81623000 % P) % P] := by
  decide +kernel

theorem yukawa_constant_term : coef K 0 = 5 := by
  decide +kernel

/-- (1) kernel-evaluated pipeline: n_1..n_6 mod 65521 -/
theorem instantons_mod_65521 :
    nRes = [2875, 19561, 19214, 58753, 15131, 4626] := by
  decide +kernel

/-- exact instanton numbers n_1 .. n_10 (from verify_471.py / quintic_471.c) -/
def nExact : List Nat :=
  [2875, 609250, 317206375, 242467530000, 229305888887625,
   248249742118022000, 295091050570845659250,
   375632160937476603550000, 503840510416985243645106250,
   704288164978454686113488249750]

/-- exact Yukawa coefficients K_1 .. K_10 -/
def KExact : List Nat :=
  [2875, 4876875, 8564575000, 15517926796875, 28663236110956000,
   53621944306062201000, 101216230345800061125625,
   192323666400003538944396875, 367299732093982242625847031250,
   704288164978454714776724365580000]

def divisorSum (d : Nat) : Nat :=
  (List.range (d + 1)).foldl
    (fun acc k => if k != 0 && d % k == 0 then acc + k ^ 3 * nExact.getD (k - 1) 0 else acc) 0

/-- (2) exact multiple-cover (Aspinwall-Morrison) identity, d = 1..10 -/
theorem multiple_cover_exact :
    (List.range 10).map (fun i => divisorSum (i + 1)) = KExact := by
  decide +kernel

/-- (3) exact values reduce to the kernel-computed residues -/
theorem exact_matches_residues :
    (nExact.take 6).map (fun x => x % P) = nRes := by
  decide +kernel

end Quintic471

#print axioms Quintic471.instantons_mod_65521
#print axioms Quintic471.multiple_cover_exact
#print axioms Quintic471.exact_matches_residues
