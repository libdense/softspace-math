/-
Item 485, part 2: Paris-Harrington numbers for pairs and two colours.
PH(k) = least n such that every 2-colouring of the pairs of [k..n] has a homogeneous set H
with |H| >= 3 and |H| > min H. Vertex sets are bit masks. The upper bounds are case-split
trees checked by the kernel; the lower bounds are explicit colourings.
-/
namespace Item485PH

abbrev Col := Nat -> Nat -> Bool

def size (n H : Nat) : Nat := ((List.range (n+1)).filter (fun i => H.testBit i)).length
/-- H is a subset of [k..n] with at least 3 elements and more elements than its least one -/
def large (k n H : Nat) : Bool :=
  (List.range (n+1)).all (fun i => !(H.testBit i) || decide (k <= i)) && decide (3 <= size n H) &&
  (List.range (n+1)).any (fun i => H.testBit i && decide (i < size n H) && (List.range i).all (fun j => !(H.testBit j)))
/-- all pairs inside H satisfy p -/
def allPairs (n H : Nat) (p : Nat -> Nat -> Bool) : Bool :=
  (List.range (n+1)).all (fun j => !(H.testBit j) || (List.range j).all (fun i => !(H.testBit i) || p i j))
def Hom (n H : Nat) (c : Bool) (col : Col) : Prop :=
  forall i j, i < j -> j <= n -> H.testBit i = true -> H.testBit j = true -> col i j = c

theorem allPairs_sound {n H : Nat} {p : Nat -> Nat -> Bool} (h : allPairs n H p = true) :
    forall i j, i < j -> j <= n -> H.testBit i = true -> H.testBit j = true -> p i j = true := by
  intro i j hij hj h1 h2
  have a := (List.all_eq_true.mp h) j (List.mem_range.mpr (by omega))
  rw [h2] at a
  simp only [Bool.not_true, Bool.false_or] at a
  have b := (List.all_eq_true.mp a) i (List.mem_range.mpr hij)
  rw [h1] at b; simpa using b

inductive Tree where
  | split (i j : Nat) (t f : Tree)     -- colour of the pair i j: true branch, false branch
  | leaf (H : Nat) (c : Bool)          -- H is large and already homogeneous in colour c

def bit (i j : Nat) : Nat := 16 * i + j
/-- r, b: masks of the pairs known to be true / false on this branch -/
def Tree.ok (k n : Nat) : Tree -> Nat -> Nat -> Bool
  | .split i j t f, r, b => t.ok k n (r ||| 2^(bit i j)) b && f.ok k n r (b ||| 2^(bit i j)) && decide (j < 16)
  | .leaf H c, r, b => large k n H && allPairs n H (fun i j => decide (j < 16) && (if c then r else b).testBit (bit i j))

def Agrees (col : Col) (m : Nat) (c : Bool) : Prop := forall i j, j < 16 -> m.testBit (bit i j) = true -> col i j = c

theorem agrees_set {col m c i j} (h : Agrees col m c) (hj : j < 16) (e : col i j = c) :
    Agrees col (m ||| 2^(bit i j)) c := by
  intro x y hy hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  . exact h x y hy hb
  . rw [Nat.testBit_two_pow] at hb
    have hb' := of_decide_eq_true hb
    unfold bit at hb'
    have h1 : x = i := by omega
    have h2 : y = j := by omega
    rw [h1, h2]; exact e

theorem tree_sound {k n : Nat} (col : Col) : forall (t : Tree) (r b : Nat), t.ok k n r b = true ->
    Agrees col r true -> Agrees col b false -> exists H c, large k n H = true /\ Hom n H c col
  | .split i j t f, r, b, h, hr, hb => by
    simp only [Tree.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    cases e : col i j with
    | true => exact tree_sound col t _ _ h.1.1 (agrees_set hr h.2 e) hb
    | false => exact tree_sound col f _ _ h.1.2 hr (agrees_set hb h.2 e)
  | .leaf H c, r, b, h, hr, hb => by
    simp only [Tree.ok, Bool.and_eq_true] at h
    refine Exists.intro H (Exists.intro c (And.intro h.1 ?_))
    intro i j hij hj h1 h2
    have p := allPairs_sound h.2 i j hij hj h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at p
    cases c with
    | true => exact hr i j p.1 (by simpa using p.2)
    | false => exact hb i j p.1 (by simpa using p.2)

theorem upper {k n : Nat} (t : Tree) (h : t.ok k n 0 0 = true) :
    forall col : Col, exists H c, large k n H = true /\ Hom n H c col := by
  intro col
  exact tree_sound col t 0 0 h (fun i j _ hb => by simp at hb) (fun i j _ hb => by simp at hb)

def pairsOf (col : Col) (n H : Nat) (c : Bool) : Bool := allPairs n H (fun i j => col i j == c)
theorem hom_pairs {col n H c} (h : Hom n H c col) : pairsOf col n H c = true := by
  unfold pairsOf allPairs
  apply List.all_eq_true.mpr; intro j hj
  have hj := List.mem_range.mp hj
  cases e : H.testBit j with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    apply List.all_eq_true.mpr; intro i hi
    have hi := List.mem_range.mp hi
    cases e2 : H.testBit i with
    | false => simp
    | true => simp [h i j hi (by omega) e2 e]

/-- no large homogeneous set, over all vertex masks -/
def goodB (k n : Nat) (col : Col) : Bool :=
  (List.range (2^(n+1))).all (fun H => !(large k n H) || (!(pairsOf col n H true) && !(pairsOf col n H false)))
theorem lower {k n : Nat} {col : Col} (h : goodB k n col = true) :
    forall H c, H < 2^(n+1) -> large k n H = true -> Not (Hom n H c col) := by
  intro H c hH hl hh
  have a := (List.all_eq_true.mp h) H (List.mem_range.mpr hH)
  rw [hl] at a
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at a
  have p := hom_pairs hh
  cases c with
  | true => rw [a.1] at p; cases p
  | false => rw [a.2] at p; cases p

def t1_0 : Tree := .split 3 4 (.split 3 5 (.split 3 6 (.leaf 120 true) (.split 2 6 (.split 2 5 (.leaf 100 true) (.split 2 7 (.leaf 196 true) (.split 3 7 (.leaf 184 true) (.leaf 140 false)))) (.leaf 76 false))) (.split 2 5 (.split 2 6 (.leaf 100 true) (.split 3 6 (.split 2 7 (.leaf 164 true) (.split 3 7 (.leaf 216 true) (.leaf 140 false))) (.leaf 76 false))) (.leaf 44 false))) (.leaf 28 false)
def t1_1 : Tree := .split 1 7 (.split 2 7 (.leaf 134 true) (.split 3 7 (.leaf 138 true) (.leaf 140 false))) (.split 4 7 (.split 5 7 (.split 6 7 (.split 2 4 (.split 2 5 (.leaf 52 true) (.split 3 5 (.split 2 6 (.leaf 84 true) (.split 3 6 (.split 2 7 (.leaf 148 true) (.split 3 7 (.leaf 232 true) (.leaf 140 false))) (.leaf 76 false))) (.leaf 44 false))) (t1_0)) (.leaf 194 false)) (.leaf 162 false)) (.leaf 146 false))
def t1_2 : Tree := .split 1 4 (.split 2 4 (.leaf 22 true) (.split 3 4 (.leaf 26 true) (.leaf 28 false))) (.split 1 5 (.split 2 5 (.leaf 38 true) (.split 3 5 (.leaf 42 true) (.leaf 44 false))) (.split 4 5 (.split 1 6 (.split 2 6 (.leaf 70 true) (.split 3 6 (.leaf 74 true) (.leaf 76 false))) (.split 4 6 (.split 5 6 (t1_1) (.leaf 98 false)) (.leaf 82 false))) (.leaf 50 false)))
def t1_3 : Tree := .split 3 5 (.split 1 6 (.split 2 6 (.leaf 70 true) (.split 4 6 (.leaf 82 true) (.leaf 84 false))) (.split 3 6 (.split 5 6 (.split 1 7 (.split 2 7 (.leaf 134 true) (.split 4 7 (.leaf 146 true) (.leaf 148 false))) (.split 3 7 (.split 5 7 (.split 6 7 (.leaf 232 true) (.leaf 194 false)) (.leaf 162 false)) (.leaf 138 false))) (.leaf 98 false)) (.leaf 74 false))) (.leaf 42 false)
def t1_4 : Tree := .split 2 5 (.leaf 38 true) (.split 1 6 (.split 2 6 (.leaf 70 true) (.split 5 6 (.leaf 98 true) (.leaf 100 false))) (.split 3 6 (.split 4 6 (.split 1 7 (.split 2 7 (.leaf 134 true) (.split 5 7 (.leaf 162 true) (.leaf 164 false))) (.split 3 7 (.split 4 7 (.split 6 7 (.leaf 216 true) (.leaf 194 false)) (.leaf 146 false)) (.leaf 138 false))) (.leaf 82 false)) (.leaf 74 false)))
def t1_5 : Tree := .split 4 5 (.split 1 6 (.split 2 6 (.leaf 70 true) (.split 1 7 (.split 2 7 (.leaf 134 true) (.split 6 7 (.leaf 194 true) (.leaf 196 false))) (.split 3 7 (.split 4 7 (.split 5 7 (.leaf 184 true) (.leaf 162 false)) (.leaf 146 false)) (.leaf 138 false)))) (.split 3 6 (.split 4 6 (.split 5 6 (.leaf 120 true) (.leaf 98 false)) (.leaf 82 false)) (.leaf 74 false))) (.leaf 50 false)
def t1_6 : Tree := .split 4 5 (.leaf 50 true) (.split 1 6 (.split 3 6 (.leaf 74 true) (.split 4 6 (.leaf 82 true) (.split 5 6 (.leaf 98 true) (.leaf 120 false)))) (.split 2 6 (.split 1 7 (.split 3 7 (.leaf 138 true) (.split 4 7 (.leaf 146 true) (.split 5 7 (.leaf 162 true) (.leaf 184 false)))) (.split 2 7 (.split 6 7 (.leaf 196 true) (.leaf 194 false)) (.leaf 134 false))) (.leaf 70 false)))
def t1_7 : Tree := .split 2 5 (.split 1 6 (.split 3 6 (.leaf 74 true) (.split 4 6 (.leaf 82 true) (.split 1 7 (.split 3 7 (.leaf 138 true) (.split 4 7 (.leaf 146 true) (.split 6 7 (.leaf 194 true) (.leaf 216 false)))) (.split 2 7 (.split 5 7 (.leaf 164 true) (.leaf 162 false)) (.leaf 134 false))))) (.split 2 6 (.split 5 6 (.leaf 100 true) (.leaf 98 false)) (.leaf 70 false))) (.leaf 38 false)
def t1_8 : Tree := .split 3 5 (.leaf 42 true) (.split 1 6 (.split 3 6 (.leaf 74 true) (.split 5 6 (.leaf 98 true) (.split 1 7 (.split 3 7 (.leaf 138 true) (.split 5 7 (.leaf 162 true) (.split 6 7 (.leaf 194 true) (.leaf 232 false)))) (.split 2 7 (.split 4 7 (.leaf 148 true) (.leaf 146 false)) (.leaf 134 false))))) (.split 2 6 (.split 4 6 (.leaf 84 true) (.leaf 82 false)) (.leaf 70 false)))
def t1_9 : Tree := .split 3 4 (.leaf 28 true) (.split 3 5 (.split 2 5 (.leaf 44 true) (.split 2 6 (.split 3 6 (.leaf 76 true) (.split 2 7 (.split 3 7 (.leaf 140 true) (.leaf 216 false)) (.leaf 164 false))) (.leaf 100 false))) (.split 3 6 (.split 2 6 (.leaf 76 true) (.split 2 5 (.split 2 7 (.split 3 7 (.leaf 140 true) (.leaf 184 false)) (.leaf 196 false)) (.leaf 100 false))) (.leaf 120 false)))
def t1_10 : Tree := .split 1 7 (.split 4 7 (.leaf 146 true) (.split 5 7 (.leaf 162 true) (.split 6 7 (.leaf 194 true) (.split 2 4 (t1_9) (.split 2 5 (.split 3 5 (.leaf 44 true) (.split 2 6 (.split 3 6 (.leaf 76 true) (.split 2 7 (.split 3 7 (.leaf 140 true) (.leaf 232 false)) (.leaf 148 false))) (.leaf 84 false))) (.leaf 52 false)))))) (.split 2 7 (.split 3 7 (.leaf 140 true) (.leaf 138 false)) (.leaf 134 false))
def t1_11 : Tree := .split 1 4 (.split 1 5 (.split 4 5 (.leaf 50 true) (.split 1 6 (.split 4 6 (.leaf 82 true) (.split 5 6 (.leaf 98 true) (t1_10))) (.split 2 6 (.split 3 6 (.leaf 76 true) (.leaf 74 false)) (.leaf 70 false)))) (.split 2 5 (.split 3 5 (.leaf 44 true) (.leaf 42 false)) (.leaf 38 false))) (.split 2 4 (.split 3 4 (.leaf 28 true) (.leaf 26 false)) (.leaf 22 false))
def t1_12 : Tree := .split 1 2 (.split 1 3 (.split 2 3 (.leaf 14 true) (t1_2)) (.split 1 4 (.split 2 4 (.leaf 22 true) (.split 1 5 (.split 2 5 (.leaf 38 true) (.split 4 5 (.leaf 50 true) (.leaf 52 false))) (t1_3))) (.split 3 4 (.split 1 5 (t1_4) (.split 3 5 (t1_5) (.leaf 42 false))) (.leaf 26 false)))) (.split 1 3 (.split 1 4 (.split 3 4 (.leaf 26 true) (.split 1 5 (.split 3 5 (.leaf 42 true) (t1_6)) (t1_7))) (.split 2 4 (.split 1 5 (t1_8) (.split 2 5 (.split 4 5 (.leaf 52 true) (.leaf 50 false)) (.leaf 38 false))) (.leaf 22 false))) (.split 2 3 (t1_11) (.leaf 14 false)))
def tree1 : Tree := t1_12
def col1 : Col := fun i j => (77373023369788975423422464 : Nat).testBit (bit i j)
/-- PH(1) = 7 -/
theorem ph1_exact :
    (forall col : Col, exists H c, large 1 7 H = true /\ Hom 7 H c col) /\
    (forall H c, H < 2^7 -> large 1 6 H = true -> Not (Hom 6 H c col1)) :=
  And.intro (upper tree1 (by decide +kernel)) (lower (by decide +kernel))

def t2_0 : Tree := .split 9 11 (.split 10 11 (.split 2 12 (.split 3 12 (.leaf 4108 true) (.split 4 12 (.leaf 4116 true) (.split 5 12 (.leaf 4132 true) (.leaf 4152 false)))) (.split 6 12 (.split 7 12 (.split 8 12 (.split 9 12 (.split 10 12 (.split 11 12 (.leaf 8128 true) (.leaf 6148 false)) (.leaf 5124 false)) (.leaf 4612 false)) (.leaf 4356 false)) (.leaf 4228 false)) (.leaf 4164 false))) (.leaf 3076 false)) (.leaf 2564 false)
def t2_1 : Tree := .split 2 10 (.split 3 10 (.leaf 1036 true) (.split 4 10 (.leaf 1044 true) (.split 5 10 (.leaf 1060 true) (.leaf 1080 false)))) (.split 6 10 (.split 7 10 (.split 8 10 (.split 9 10 (.split 2 11 (.split 3 11 (.leaf 2060 true) (.split 4 11 (.leaf 2068 true) (.split 5 11 (.leaf 2084 true) (.leaf 2104 false)))) (.split 6 11 (.split 7 11 (.split 8 11 (t2_0) (.leaf 2308 false)) (.leaf 2180 false)) (.leaf 2116 false))) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1156 false)) (.leaf 1092 false))
def t2_2 : Tree := .split 2 8 (.split 3 8 (.leaf 268 true) (.split 4 8 (.leaf 276 true) (.split 5 8 (.leaf 292 true) (.leaf 312 false)))) (.split 6 8 (.split 7 8 (.split 2 9 (.split 3 9 (.leaf 524 true) (.split 4 9 (.leaf 532 true) (.split 5 9 (.leaf 548 true) (.leaf 568 false)))) (.split 6 9 (.split 7 9 (.split 8 9 (t2_1) (.leaf 772 false)) (.leaf 644 false)) (.leaf 580 false))) (.leaf 388 false)) (.leaf 324 false))
def t2_3 : Tree := .split 7 10 (.split 8 10 (.split 9 10 (.split 2 11 (.split 3 11 (.leaf 2060 true) (.split 4 11 (.leaf 2068 true) (.split 6 11 (.leaf 2116 true) (.leaf 2136 false)))) (.split 5 11 (.split 7 11 (.split 8 11 (.split 9 11 (.split 10 11 (.leaf 4000 true) (.leaf 3076 false)) (.leaf 2564 false)) (.leaf 2308 false)) (.leaf 2180 false)) (.leaf 2084 false))) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1156 false)
def t2_4 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 4 9 (.leaf 532 true) (.split 6 9 (.leaf 580 true) (.leaf 600 false)))) (.split 5 9 (.split 7 9 (.split 8 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 4 10 (.leaf 1044 true) (.split 6 10 (.leaf 1092 true) (.leaf 1112 false)))) (.split 5 10 (t2_3) (.leaf 1060 false))) (.leaf 772 false)) (.leaf 644 false)) (.leaf 548 false))
def t2_5 : Tree := .split 4 6 (.leaf 84 true) (.split 2 7 (.split 3 7 (.leaf 140 true) (.split 4 7 (.leaf 148 true) (.split 6 7 (.leaf 196 true) (.leaf 216 false)))) (.split 5 7 (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 4 8 (.leaf 276 true) (.split 6 8 (.leaf 324 true) (.leaf 344 false)))) (.split 5 8 (.split 7 8 (t2_4) (.leaf 388 false)) (.leaf 292 false))) (.leaf 164 false)))
def t2_6 : Tree := .split 6 10 (.split 8 10 (.split 9 10 (.split 2 11 (.split 3 11 (.leaf 2060 true) (.split 4 11 (.leaf 2068 true) (.split 7 11 (.leaf 2180 true) (.leaf 2200 false)))) (.split 5 11 (.split 6 11 (.split 8 11 (.split 9 11 (.split 10 11 (.leaf 3936 true) (.leaf 3076 false)) (.leaf 2564 false)) (.leaf 2308 false)) (.leaf 2116 false)) (.leaf 2084 false))) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1092 false)
def t2_7 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 4 9 (.leaf 532 true) (.split 7 9 (.leaf 644 true) (.leaf 664 false)))) (.split 5 9 (.split 6 9 (.split 8 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 4 10 (.leaf 1044 true) (.split 7 10 (.leaf 1156 true) (.leaf 1176 false)))) (.split 5 10 (t2_6) (.leaf 1060 false))) (.leaf 772 false)) (.leaf 580 false)) (.leaf 548 false))
def t2_8 : Tree := .split 6 10 (.split 7 10 (.split 9 10 (.split 2 11 (.split 3 11 (.leaf 2060 true) (.split 4 11 (.leaf 2068 true) (.split 8 11 (.leaf 2308 true) (.leaf 2328 false)))) (.split 5 11 (.split 6 11 (.split 7 11 (.split 9 11 (.split 10 11 (.leaf 3808 true) (.leaf 3076 false)) (.leaf 2564 false)) (.leaf 2180 false)) (.leaf 2116 false)) (.leaf 2084 false))) (.leaf 1540 false)) (.leaf 1156 false)) (.leaf 1092 false)
def t2_9 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 4 9 (.leaf 532 true) (.split 8 9 (.leaf 772 true) (.leaf 792 false)))) (.split 5 9 (.split 6 9 (.split 7 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 4 10 (.leaf 1044 true) (.split 8 10 (.leaf 1284 true) (.leaf 1304 false)))) (.split 5 10 (t2_8) (.leaf 1060 false))) (.leaf 644 false)) (.leaf 580 false)) (.leaf 548 false))
def t2_10 : Tree := .split 6 10 (.split 7 10 (.split 8 10 (.split 2 11 (.split 3 11 (.leaf 2060 true) (.split 4 11 (.leaf 2068 true) (.split 9 11 (.leaf 2564 true) (.leaf 2584 false)))) (.split 5 11 (.split 6 11 (.split 7 11 (.split 8 11 (.split 10 11 (.leaf 3552 true) (.leaf 3076 false)) (.leaf 2308 false)) (.leaf 2180 false)) (.leaf 2116 false)) (.leaf 2084 false))) (.leaf 1284 false)) (.leaf 1156 false)) (.leaf 1092 false)
def t2_11 : Tree := .split 2 10 (.split 3 10 (.leaf 1036 true) (.split 4 10 (.leaf 1044 true) (.split 2 11 (.split 3 11 (.leaf 2060 true) (.split 4 11 (.leaf 2068 true) (.split 10 11 (.leaf 3076 true) (.leaf 3096 false)))) (.split 5 11 (.split 6 11 (.split 7 11 (.split 8 11 (.split 9 11 (.leaf 3040 true) (.leaf 2564 false)) (.leaf 2308 false)) (.leaf 2180 false)) (.leaf 2116 false)) (.leaf 2084 false))))) (.split 5 10 (.split 6 10 (.split 7 10 (.split 8 10 (.split 9 10 (.leaf 2016 true) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1156 false)) (.leaf 1092 false)) (.leaf 1060 false))
def t2_12 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 4 9 (.leaf 532 true) (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 4 10 (.leaf 1044 true) (.split 9 10 (.leaf 1540 true) (.leaf 1560 false)))) (.split 5 10 (t2_10) (.leaf 1060 false))))) (.split 5 9 (.split 6 9 (.split 7 9 (.split 8 9 (t2_11) (.leaf 772 false)) (.leaf 644 false)) (.leaf 580 false)) (.leaf 548 false))
def t2_13 : Tree := .split 2 7 (.split 3 7 (.leaf 140 true) (.split 4 7 (.leaf 148 true) (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 4 8 (.leaf 276 true) (.split 7 8 (.leaf 388 true) (.leaf 408 false)))) (.split 5 8 (.split 6 8 (t2_7) (.leaf 324 false)) (.leaf 292 false))))) (.split 5 7 (.split 6 7 (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 4 8 (.leaf 276 true) (t2_9))) (.split 5 8 (.split 6 8 (.split 7 8 (t2_12) (.leaf 388 false)) (.leaf 324 false)) (.leaf 292 false))) (.leaf 196 false)) (.leaf 164 false))
def t2_14 : Tree := .split 2 5 (.split 3 5 (.leaf 44 true) (.split 4 5 (.leaf 52 true) (.split 2 6 (.split 3 6 (.leaf 76 true) (.split 4 6 (.leaf 84 true) (.split 5 6 (.leaf 100 true) (.leaf 120 false)))) (.split 2 7 (.split 3 7 (.leaf 140 true) (.split 4 7 (.leaf 148 true) (.split 5 7 (.leaf 164 true) (.leaf 184 false)))) (.split 6 7 (t2_2) (.leaf 196 false)))))) (.split 2 6 (.split 3 6 (.leaf 76 true) (t2_5)) (.split 5 6 (t2_13) (.leaf 100 false)))
def t2_15 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 5 9 (.leaf 548 true) (.split 6 9 (.leaf 580 true) (.leaf 616 false)))) (.split 4 9 (.split 7 9 (.split 8 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 5 10 (.leaf 1060 true) (.split 6 10 (.leaf 1092 true) (.leaf 1128 false)))) (.split 4 10 (.split 7 10 (.split 8 10 (.split 9 10 (.leaf 1936 true) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1156 false)) (.leaf 1044 false))) (.leaf 772 false)) (.leaf 644 false)) (.leaf 532 false))
def t2_16 : Tree := .split 5 6 (.leaf 100 true) (.split 2 7 (.split 3 7 (.leaf 140 true) (.split 5 7 (.leaf 164 true) (.split 6 7 (.leaf 196 true) (.leaf 232 false)))) (.split 4 7 (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 5 8 (.leaf 292 true) (.split 6 8 (.leaf 324 true) (.leaf 360 false)))) (.split 4 8 (.split 7 8 (t2_15) (.leaf 388 false)) (.leaf 276 false))) (.leaf 148 false)))
def t2_17 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 5 9 (.leaf 548 true) (.split 7 9 (.leaf 644 true) (.leaf 680 false)))) (.split 4 9 (.split 6 9 (.split 8 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 5 10 (.leaf 1060 true) (.split 7 10 (.leaf 1156 true) (.leaf 1192 false)))) (.split 4 10 (.split 6 10 (.split 8 10 (.split 9 10 (.leaf 1872 true) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1092 false)) (.leaf 1044 false))) (.leaf 772 false)) (.leaf 580 false)) (.leaf 532 false))
def t2_18 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 5 9 (.leaf 548 true) (.split 8 9 (.leaf 772 true) (.leaf 808 false)))) (.split 4 9 (.split 6 9 (.split 7 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 5 10 (.leaf 1060 true) (.split 8 10 (.leaf 1284 true) (.leaf 1320 false)))) (.split 4 10 (.split 6 10 (.split 7 10 (.split 9 10 (.leaf 1744 true) (.leaf 1540 false)) (.leaf 1156 false)) (.leaf 1092 false)) (.leaf 1044 false))) (.leaf 644 false)) (.leaf 580 false)) (.leaf 532 false))
def t2_19 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 5 9 (.leaf 548 true) (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 5 10 (.leaf 1060 true) (.split 9 10 (.leaf 1540 true) (.leaf 1576 false)))) (.split 4 10 (.split 6 10 (.split 7 10 (.split 8 10 (.leaf 1488 true) (.leaf 1284 false)) (.leaf 1156 false)) (.leaf 1092 false)) (.leaf 1044 false))))) (.split 4 9 (.split 6 9 (.split 7 9 (.split 8 9 (.leaf 976 true) (.leaf 772 false)) (.leaf 644 false)) (.leaf 580 false)) (.leaf 532 false))
def t2_20 : Tree := .split 2 7 (.split 3 7 (.leaf 140 true) (.split 5 7 (.leaf 164 true) (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 5 8 (.leaf 292 true) (.split 7 8 (.leaf 388 true) (.leaf 424 false)))) (.split 4 8 (.split 6 8 (t2_17) (.leaf 324 false)) (.leaf 276 false))))) (.split 4 7 (.split 6 7 (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 5 8 (.leaf 292 true) (t2_18))) (.split 4 8 (.split 6 8 (.split 7 8 (t2_19) (.leaf 388 false)) (.leaf 324 false)) (.leaf 276 false))) (.leaf 196 false)) (.leaf 148 false))
def t2_21 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 6 9 (.leaf 580 true) (.split 7 9 (.leaf 644 true) (.leaf 712 false)))) (.split 4 9 (.split 5 9 (.split 8 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.leaf 1224 false)))) (.split 4 10 (.split 5 10 (.split 8 10 (.split 9 10 (.leaf 1840 true) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1060 false)) (.leaf 1044 false))) (.leaf 772 false)) (.leaf 548 false)) (.leaf 532 false))
def t2_22 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 6 9 (.leaf 580 true) (.split 8 9 (.leaf 772 true) (.leaf 840 false)))) (.split 4 9 (.split 5 9 (.split 7 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 6 10 (.leaf 1092 true) (.split 8 10 (.leaf 1284 true) (.leaf 1352 false)))) (.split 4 10 (.split 5 10 (.split 7 10 (.split 9 10 (.leaf 1712 true) (.leaf 1540 false)) (.leaf 1156 false)) (.leaf 1060 false)) (.leaf 1044 false))) (.leaf 644 false)) (.leaf 548 false)) (.leaf 532 false))
def t2_23 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 6 9 (.leaf 580 true) (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 6 10 (.leaf 1092 true) (.split 9 10 (.leaf 1540 true) (.leaf 1608 false)))) (.split 4 10 (.split 5 10 (.split 7 10 (.split 8 10 (.leaf 1456 true) (.leaf 1284 false)) (.leaf 1156 false)) (.leaf 1060 false)) (.leaf 1044 false))))) (.split 4 9 (.split 5 9 (.split 7 9 (.split 8 9 (.leaf 944 true) (.leaf 772 false)) (.leaf 644 false)) (.leaf 548 false)) (.leaf 532 false))
def t2_24 : Tree := .split 2 7 (.split 3 7 (.leaf 140 true) (.split 6 7 (.leaf 196 true) (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 6 8 (.leaf 324 true) (.split 7 8 (.leaf 388 true) (.leaf 456 false)))) (.split 4 8 (.split 5 8 (t2_21) (.leaf 292 false)) (.leaf 276 false))))) (.split 4 7 (.split 5 7 (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 6 8 (.leaf 324 true) (t2_22))) (.split 4 8 (.split 5 8 (.split 7 8 (t2_23) (.leaf 388 false)) (.leaf 292 false)) (.leaf 276 false))) (.leaf 164 false)) (.leaf 148 false))
def t2_25 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 7 9 (.leaf 644 true) (.split 8 9 (.leaf 772 true) (.leaf 904 false)))) (.split 4 9 (.split 5 9 (.split 6 9 (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.leaf 1416 false)))) (.split 4 10 (.split 5 10 (.split 6 10 (.split 9 10 (.leaf 1648 true) (.leaf 1540 false)) (.leaf 1092 false)) (.leaf 1060 false)) (.leaf 1044 false))) (.leaf 580 false)) (.leaf 548 false)) (.leaf 532 false))
def t2_26 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 7 9 (.leaf 644 true) (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 7 10 (.leaf 1156 true) (.split 9 10 (.leaf 1540 true) (.leaf 1672 false)))) (.split 4 10 (.split 5 10 (.split 6 10 (.split 8 10 (.leaf 1392 true) (.leaf 1284 false)) (.leaf 1092 false)) (.leaf 1060 false)) (.leaf 1044 false))))) (.split 4 9 (.split 5 9 (.split 6 9 (.split 8 9 (.leaf 880 true) (.leaf 772 false)) (.leaf 580 false)) (.leaf 548 false)) (.leaf 532 false))
def t2_27 : Tree := .split 2 9 (.split 3 9 (.leaf 524 true) (.split 8 9 (.leaf 772 true) (.split 2 10 (.split 3 10 (.leaf 1036 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.leaf 1800 false)))) (.split 4 10 (.split 5 10 (.split 6 10 (.split 7 10 (.leaf 1264 true) (.leaf 1156 false)) (.leaf 1092 false)) (.leaf 1060 false)) (.leaf 1044 false))))) (.split 4 9 (.split 5 9 (.split 6 9 (.split 7 9 (.leaf 752 true) (.leaf 644 false)) (.leaf 580 false)) (.leaf 548 false)) (.leaf 532 false))
def t2_28 : Tree := .split 2 7 (.split 3 7 (.leaf 140 true) (.split 2 8 (.split 3 8 (.leaf 268 true) (.split 7 8 (.leaf 388 true) (t2_25))) (.split 4 8 (.split 5 8 (.split 6 8 (t2_26) (.leaf 324 false)) (.leaf 292 false)) (.leaf 276 false)))) (.split 4 7 (.split 5 7 (.split 6 7 (.split 2 8 (.split 3 8 (.leaf 268 true) (t2_27)) (.split 4 8 (.split 5 8 (.split 6 8 (.split 7 8 (.leaf 496 true) (.leaf 388 false)) (.leaf 324 false)) (.leaf 292 false)) (.leaf 276 false))) (.leaf 196 false)) (.leaf 164 false)) (.leaf 148 false))
def t2_29 : Tree := .split 2 4 (.split 3 4 (.leaf 28 true) (t2_14)) (.split 2 5 (.split 3 5 (.leaf 44 true) (.split 2 6 (.split 3 6 (.leaf 76 true) (t2_16)) (.split 4 6 (t2_20) (.leaf 84 false)))) (.split 4 5 (.split 2 6 (.split 3 6 (.leaf 76 true) (t2_24)) (.split 4 6 (.split 5 6 (t2_28) (.leaf 100 false)) (.leaf 84 false))) (.leaf 52 false)))
def t2_30 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 5 9 (.leaf 548 true) (.split 6 9 (.leaf 580 true) (.split 7 9 (.leaf 644 true) (.leaf 752 false))))) (.split 3 9 (.split 8 9 (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 5 10 (.leaf 1060 true) (.split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.leaf 1264 false))))) (.split 3 10 (.split 8 10 (.split 9 10 (.leaf 1800 true) (.leaf 1540 false)) (.leaf 1284 false)) (.leaf 1036 false))) (.leaf 772 false)) (.leaf 524 false))
def t2_31 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 5 9 (.leaf 548 true) (.split 6 9 (.leaf 580 true) (.split 8 9 (.leaf 772 true) (.leaf 880 false))))) (.split 3 9 (.split 7 9 (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 5 10 (.leaf 1060 true) (.split 6 10 (.leaf 1092 true) (.split 8 10 (.leaf 1284 true) (.leaf 1392 false))))) (.split 3 10 (.split 7 10 (.split 9 10 (.leaf 1672 true) (.leaf 1540 false)) (.leaf 1156 false)) (.leaf 1036 false))) (.leaf 644 false)) (.leaf 524 false))
def t2_32 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 5 9 (.leaf 548 true) (.split 6 9 (.leaf 580 true) (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 5 10 (.leaf 1060 true) (.split 6 10 (.leaf 1092 true) (.split 9 10 (.leaf 1540 true) (.leaf 1648 false))))) (.split 3 10 (.split 7 10 (.split 8 10 (.leaf 1416 true) (.leaf 1284 false)) (.leaf 1156 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 7 9 (.split 8 9 (.leaf 904 true) (.leaf 772 false)) (.leaf 644 false)) (.leaf 524 false))
def t2_33 : Tree := .split 2 7 (.split 4 7 (.leaf 148 true) (.split 5 7 (.leaf 164 true) (.split 6 7 (.leaf 196 true) (.split 2 8 (.split 4 8 (.leaf 276 true) (.split 5 8 (.leaf 292 true) (.split 6 8 (.leaf 324 true) (.split 7 8 (.leaf 388 true) (.leaf 496 false))))) (.split 3 8 (t2_30) (.leaf 268 false)))))) (.split 3 7 (.split 2 8 (.split 4 8 (.leaf 276 true) (.split 5 8 (.leaf 292 true) (.split 6 8 (.leaf 324 true) (t2_31)))) (.split 3 8 (.split 7 8 (t2_32) (.leaf 388 false)) (.leaf 268 false))) (.leaf 140 false))
def t2_34 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 5 9 (.leaf 548 true) (.split 7 9 (.leaf 644 true) (.split 8 9 (.leaf 772 true) (.leaf 944 false))))) (.split 3 9 (.split 6 9 (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 5 10 (.leaf 1060 true) (.split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.leaf 1456 false))))) (.split 3 10 (.split 6 10 (.split 9 10 (.leaf 1608 true) (.leaf 1540 false)) (.leaf 1092 false)) (.leaf 1036 false))) (.leaf 580 false)) (.leaf 524 false))
def t2_35 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 5 9 (.leaf 548 true) (.split 7 9 (.leaf 644 true) (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 5 10 (.leaf 1060 true) (.split 7 10 (.leaf 1156 true) (.split 9 10 (.leaf 1540 true) (.leaf 1712 false))))) (.split 3 10 (.split 6 10 (.split 8 10 (.leaf 1352 true) (.leaf 1284 false)) (.leaf 1092 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 6 9 (.split 8 9 (.leaf 840 true) (.leaf 772 false)) (.leaf 580 false)) (.leaf 524 false))
def t2_36 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 5 9 (.leaf 548 true) (.split 8 9 (.leaf 772 true) (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 5 10 (.leaf 1060 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.leaf 1840 false))))) (.split 3 10 (.split 6 10 (.split 7 10 (.leaf 1224 true) (.leaf 1156 false)) (.leaf 1092 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 6 9 (.split 7 9 (.leaf 712 true) (.leaf 644 false)) (.leaf 580 false)) (.leaf 524 false))
def t2_37 : Tree := .split 2 7 (.split 4 7 (.leaf 148 true) (.split 5 7 (.leaf 164 true) (.split 2 8 (.split 4 8 (.leaf 276 true) (.split 5 8 (.leaf 292 true) (.split 7 8 (.leaf 388 true) (t2_34)))) (.split 3 8 (.split 6 8 (t2_35) (.leaf 324 false)) (.leaf 268 false))))) (.split 3 7 (.split 6 7 (.split 2 8 (.split 4 8 (.leaf 276 true) (.split 5 8 (.leaf 292 true) (t2_36))) (.split 3 8 (.split 6 8 (.split 7 8 (.leaf 456 true) (.leaf 388 false)) (.leaf 324 false)) (.leaf 268 false))) (.leaf 196 false)) (.leaf 140 false))
def t2_38 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 6 9 (.leaf 580 true) (.split 7 9 (.leaf 644 true) (.split 8 9 (.leaf 772 true) (.leaf 976 false))))) (.split 3 9 (.split 5 9 (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.leaf 1488 false))))) (.split 3 10 (.split 5 10 (.split 9 10 (.leaf 1576 true) (.leaf 1540 false)) (.leaf 1060 false)) (.leaf 1036 false))) (.leaf 548 false)) (.leaf 524 false))
def t2_39 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 6 9 (.leaf 580 true) (.split 7 9 (.leaf 644 true) (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.split 9 10 (.leaf 1540 true) (.leaf 1744 false))))) (.split 3 10 (.split 5 10 (.split 8 10 (.leaf 1320 true) (.leaf 1284 false)) (.leaf 1060 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 5 9 (.split 8 9 (.leaf 808 true) (.leaf 772 false)) (.leaf 548 false)) (.leaf 524 false))
def t2_40 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 6 9 (.leaf 580 true) (.split 8 9 (.leaf 772 true) (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 6 10 (.leaf 1092 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.leaf 1872 false))))) (.split 3 10 (.split 5 10 (.split 7 10 (.leaf 1192 true) (.leaf 1156 false)) (.leaf 1060 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 5 9 (.split 7 9 (.leaf 680 true) (.leaf 644 false)) (.leaf 548 false)) (.leaf 524 false))
def t2_41 : Tree := .split 2 7 (.split 4 7 (.leaf 148 true) (.split 6 7 (.leaf 196 true) (.split 2 8 (.split 4 8 (.leaf 276 true) (.split 6 8 (.leaf 324 true) (.split 7 8 (.leaf 388 true) (t2_38)))) (.split 3 8 (.split 5 8 (t2_39) (.leaf 292 false)) (.leaf 268 false))))) (.split 3 7 (.split 5 7 (.split 2 8 (.split 4 8 (.leaf 276 true) (.split 6 8 (.leaf 324 true) (t2_40))) (.split 3 8 (.split 5 8 (.split 7 8 (.leaf 424 true) (.leaf 388 false)) (.leaf 292 false)) (.leaf 268 false))) (.leaf 164 false)) (.leaf 140 false))
def t2_42 : Tree := .split 2 9 (.split 4 9 (.leaf 532 true) (.split 7 9 (.leaf 644 true) (.split 8 9 (.leaf 772 true) (.split 2 10 (.split 4 10 (.leaf 1044 true) (.split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.leaf 1936 false))))) (.split 3 10 (.split 5 10 (.split 6 10 (.leaf 1128 true) (.leaf 1092 false)) (.leaf 1060 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 5 9 (.split 6 9 (.leaf 616 true) (.leaf 580 false)) (.leaf 548 false)) (.leaf 524 false))
def t2_43 : Tree := .split 5 6 (.split 2 7 (.split 4 7 (.leaf 148 true) (.split 2 8 (.split 4 8 (.leaf 276 true) (.split 7 8 (.leaf 388 true) (t2_42))) (.split 3 8 (.split 5 8 (.split 6 8 (.leaf 360 true) (.leaf 324 false)) (.leaf 292 false)) (.leaf 268 false)))) (.split 3 7 (.split 5 7 (.split 6 7 (.leaf 232 true) (.leaf 196 false)) (.leaf 164 false)) (.leaf 140 false))) (.leaf 100 false)
def t2_44 : Tree := .split 2 10 (.split 5 10 (.leaf 1060 true) (.split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.leaf 2016 false)))))) (.split 3 10 (.split 4 10 (.split 2 11 (.split 5 11 (.leaf 2084 true) (.split 6 11 (.leaf 2116 true) (.split 7 11 (.leaf 2180 true) (.split 8 11 (.leaf 2308 true) (.split 9 11 (.leaf 2564 true) (.leaf 3040 false)))))) (.split 3 11 (.split 4 11 (.split 10 11 (.leaf 3096 true) (.leaf 3076 false)) (.leaf 2068 false)) (.leaf 2060 false))) (.leaf 1044 false)) (.leaf 1036 false))
def t2_45 : Tree := .split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.split 2 11 (.split 5 11 (.leaf 2084 true) (.split 6 11 (.leaf 2116 true) (.split 7 11 (.leaf 2180 true) (.split 8 11 (.leaf 2308 true) (.split 10 11 (.leaf 3076 true) (.leaf 3552 false)))))) (.split 3 11 (.split 4 11 (.split 9 11 (.leaf 2584 true) (.leaf 2564 false)) (.leaf 2068 false)) (.leaf 2060 false)))))
def t2_46 : Tree := .split 2 9 (.split 5 9 (.leaf 548 true) (.split 6 9 (.leaf 580 true) (.split 7 9 (.leaf 644 true) (.split 8 9 (.leaf 772 true) (t2_44))))) (.split 3 9 (.split 4 9 (.split 2 10 (.split 5 10 (.leaf 1060 true) (t2_45)) (.split 3 10 (.split 4 10 (.split 9 10 (.leaf 1560 true) (.leaf 1540 false)) (.leaf 1044 false)) (.leaf 1036 false))) (.leaf 532 false)) (.leaf 524 false))
def t2_47 : Tree := .split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.split 9 10 (.leaf 1540 true) (.split 2 11 (.split 5 11 (.leaf 2084 true) (.split 6 11 (.leaf 2116 true) (.split 7 11 (.leaf 2180 true) (.split 9 11 (.leaf 2564 true) (.split 10 11 (.leaf 3076 true) (.leaf 3808 false)))))) (.split 3 11 (.split 4 11 (.split 8 11 (.leaf 2328 true) (.leaf 2308 false)) (.leaf 2068 false)) (.leaf 2060 false)))))
def t2_48 : Tree := .split 2 9 (.split 5 9 (.leaf 548 true) (.split 6 9 (.leaf 580 true) (.split 7 9 (.leaf 644 true) (.split 2 10 (.split 5 10 (.leaf 1060 true) (t2_47)) (.split 3 10 (.split 4 10 (.split 8 10 (.leaf 1304 true) (.leaf 1284 false)) (.leaf 1044 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 4 9 (.split 8 9 (.leaf 792 true) (.leaf 772 false)) (.leaf 532 false)) (.leaf 524 false))
def t2_49 : Tree := .split 6 10 (.leaf 1092 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.split 2 11 (.split 5 11 (.leaf 2084 true) (.split 6 11 (.leaf 2116 true) (.split 8 11 (.leaf 2308 true) (.split 9 11 (.leaf 2564 true) (.split 10 11 (.leaf 3076 true) (.leaf 3936 false)))))) (.split 3 11 (.split 4 11 (.split 7 11 (.leaf 2200 true) (.leaf 2180 false)) (.leaf 2068 false)) (.leaf 2060 false)))))
def t2_50 : Tree := .split 2 9 (.split 5 9 (.leaf 548 true) (.split 6 9 (.leaf 580 true) (.split 8 9 (.leaf 772 true) (.split 2 10 (.split 5 10 (.leaf 1060 true) (t2_49)) (.split 3 10 (.split 4 10 (.split 7 10 (.leaf 1176 true) (.leaf 1156 false)) (.leaf 1044 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 4 9 (.split 7 9 (.leaf 664 true) (.leaf 644 false)) (.leaf 532 false)) (.leaf 524 false))
def t2_51 : Tree := .split 2 7 (.split 5 7 (.leaf 164 true) (.split 6 7 (.leaf 196 true) (.split 2 8 (.split 5 8 (.leaf 292 true) (.split 6 8 (.leaf 324 true) (.split 7 8 (.leaf 388 true) (t2_46)))) (.split 3 8 (.split 4 8 (t2_48) (.leaf 276 false)) (.leaf 268 false))))) (.split 3 7 (.split 4 7 (.split 2 8 (.split 5 8 (.leaf 292 true) (.split 6 8 (.leaf 324 true) (t2_50))) (.split 3 8 (.split 4 8 (.split 7 8 (.leaf 408 true) (.leaf 388 false)) (.leaf 276 false)) (.leaf 268 false))) (.leaf 148 false)) (.leaf 140 false))
def t2_52 : Tree := .split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.split 2 11 (.split 5 11 (.leaf 2084 true) (.split 7 11 (.leaf 2180 true) (.split 8 11 (.leaf 2308 true) (.split 9 11 (.leaf 2564 true) (.split 10 11 (.leaf 3076 true) (.leaf 4000 false)))))) (.split 3 11 (.split 4 11 (.split 6 11 (.leaf 2136 true) (.leaf 2116 false)) (.leaf 2068 false)) (.leaf 2060 false)))))
def t2_53 : Tree := .split 2 9 (.split 5 9 (.leaf 548 true) (.split 7 9 (.leaf 644 true) (.split 8 9 (.leaf 772 true) (.split 2 10 (.split 5 10 (.leaf 1060 true) (t2_52)) (.split 3 10 (.split 4 10 (.split 6 10 (.leaf 1112 true) (.leaf 1092 false)) (.leaf 1044 false)) (.leaf 1036 false)))))) (.split 3 9 (.split 4 9 (.split 6 9 (.leaf 600 true) (.leaf 580 false)) (.leaf 532 false)) (.leaf 524 false))
def t2_54 : Tree := .split 4 6 (.split 2 7 (.split 5 7 (.leaf 164 true) (.split 2 8 (.split 5 8 (.leaf 292 true) (.split 7 8 (.leaf 388 true) (t2_53))) (.split 3 8 (.split 4 8 (.split 6 8 (.leaf 344 true) (.leaf 324 false)) (.leaf 276 false)) (.leaf 268 false)))) (.split 3 7 (.split 4 7 (.split 6 7 (.leaf 216 true) (.leaf 196 false)) (.leaf 148 false)) (.leaf 140 false))) (.leaf 84 false)
def t2_55 : Tree := .split 9 11 (.leaf 2564 true) (.split 10 11 (.leaf 3076 true) (.split 2 12 (.split 6 12 (.leaf 4164 true) (.split 7 12 (.leaf 4228 true) (.split 8 12 (.leaf 4356 true) (.split 9 12 (.leaf 4612 true) (.split 10 12 (.leaf 5124 true) (.split 11 12 (.leaf 6148 true) (.leaf 8128 false))))))) (.split 3 12 (.split 4 12 (.split 5 12 (.leaf 4152 true) (.leaf 4132 false)) (.leaf 4116 false)) (.leaf 4108 false))))
def t2_56 : Tree := .split 2 10 (.split 6 10 (.leaf 1092 true) (.split 7 10 (.leaf 1156 true) (.split 8 10 (.leaf 1284 true) (.split 9 10 (.leaf 1540 true) (.split 2 11 (.split 6 11 (.leaf 2116 true) (.split 7 11 (.leaf 2180 true) (.split 8 11 (.leaf 2308 true) (t2_55)))) (.split 3 11 (.split 4 11 (.split 5 11 (.leaf 2104 true) (.leaf 2084 false)) (.leaf 2068 false)) (.leaf 2060 false))))))) (.split 3 10 (.split 4 10 (.split 5 10 (.leaf 1080 true) (.leaf 1060 false)) (.leaf 1044 false)) (.leaf 1036 false))
def t2_57 : Tree := .split 2 8 (.split 6 8 (.leaf 324 true) (.split 7 8 (.leaf 388 true) (.split 2 9 (.split 6 9 (.leaf 580 true) (.split 7 9 (.leaf 644 true) (.split 8 9 (.leaf 772 true) (t2_56)))) (.split 3 9 (.split 4 9 (.split 5 9 (.leaf 568 true) (.leaf 548 false)) (.leaf 532 false)) (.leaf 524 false))))) (.split 3 8 (.split 4 8 (.split 5 8 (.leaf 312 true) (.leaf 292 false)) (.leaf 276 false)) (.leaf 268 false))
def t2_58 : Tree := .split 2 5 (.split 2 6 (.split 5 6 (.leaf 100 true) (t2_51)) (.split 3 6 (t2_54) (.leaf 76 false))) (.split 3 5 (.split 4 5 (.split 2 6 (.split 2 7 (.split 6 7 (.leaf 196 true) (t2_57)) (.split 3 7 (.split 4 7 (.split 5 7 (.leaf 184 true) (.leaf 164 false)) (.leaf 148 false)) (.leaf 140 false))) (.split 3 6 (.split 4 6 (.split 5 6 (.leaf 120 true) (.leaf 100 false)) (.leaf 84 false)) (.leaf 76 false))) (.leaf 52 false)) (.leaf 44 false))
def t2_59 : Tree := .split 2 4 (.split 2 5 (.split 4 5 (.leaf 52 true) (.split 2 6 (.split 4 6 (.leaf 84 true) (.split 5 6 (.leaf 100 true) (t2_33))) (.split 3 6 (t2_37) (.leaf 76 false)))) (.split 3 5 (.split 2 6 (.split 4 6 (.leaf 84 true) (t2_41)) (.split 3 6 (t2_43) (.leaf 76 false))) (.leaf 44 false))) (.split 3 4 (t2_58) (.leaf 28 false))
def tree2 : Tree := .split 2 3 (t2_29) (t2_59)
def col2 : Col := fun i j => (2993223862362531004334399553118170746714082041135104 : Nat).testBit (bit i j)
/-- PH(2) = 12 -/
theorem ph2_exact :
    (forall col : Col, exists H c, large 2 12 H = true /\ Hom 12 H c col) /\
    (forall H c, H < 2^12 -> large 2 11 H = true -> Not (Hom 11 H c col2)) :=
  And.intro (upper tree2 (by decide +kernel)) (lower (by decide +kernel))

end Item485PH
#print axioms Item485PH.ph1_exact
#print axioms Item485PH.ph2_exact
