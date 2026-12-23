/-
Item 485: exact small thresholds for the Kanamori-McAloon principle.
g(4,n) is the least N such that every regressive f on pairs of [n,N] (f x y < x) has a
min-homogeneous 4-set: a < b < c < d with f a b = f a c = f a d and f b c = f b d.
This file proves the upper bounds g(4,n) <= 2^(n-1) (n+7) - 3 for n = 2..6 from two rows of f.
-/
namespace Item485

/-- counts over 0..k-1 -/
def cnt (p : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | k+1 => cnt p k + (if p k then 1 else 0)

theorem cnt_mono_p {p q : Nat -> Bool} {k : Nat} (h : forall y, y < k -> p y = true -> q y = true) :
    cnt p k <= cnt q k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have a := ih (fun y hy => h y (by omega))
    have b := h k (by omega)
    simp only [cnt]
    cases hp : p k with
    | false => simp; omega
    | true => rw [b hp]; simp; exact a

theorem cnt_mono_k {p : Nat -> Bool} {k l : Nat} (h : k <= l) : cnt p k <= cnt p l := by
  induction l with
  | zero => have : k = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ l ih =>
    by_cases e : k = l + 1
    . subst e; exact Nat.le_refl _
    . have := ih (by omega); simp only [cnt]; omega

/-- union bound -/
theorem cnt_or {p q r : Nat -> Bool} {k : Nat}
    (h : forall y, y < k -> p y = true -> q y = true \/ r y = true) : cnt p k <= cnt q k + cnt r k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    have a := ih (fun y hy => h y (by omega))
    have b := h k (by omega)
    simp only [cnt]
    cases hp : p k with
    | false => simp; omega
    | true =>
      cases b hp with
      | inl e => rw [e]; simp; omega
      | inr e => rw [e]; simp; omega

theorem cnt_zero {p : Nat -> Bool} {k : Nat} (h : forall y, y < k -> p y = false) : cnt p k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cnt, ih (fun y hy => h y (by omega)), h k (by omega)]

theorem cnt_le_one {p : Nat -> Bool} {k : Nat}
    (h : forall y z, y < z -> z < k -> p y = true -> p z = true -> False) : cnt p k <= 1 := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    simp only [cnt]
    cases hp : p k with
    | false => simp; exact ih (fun y z a b => h y z a (by omega))
    | true =>
      have : cnt p k = 0 := cnt_zero (fun y hy => by
        cases e : p y with
        | false => rfl
        | true => exact (h y k hy (by omega) e hp).elim)
      simp [this]

theorem cnt_lip (p : Nat -> Bool) (k : Nat) : forall d, cnt p (k + d) <= cnt p k + d
  | 0 => Nat.le_refl _
  | d+1 => by
    have := cnt_lip p k d
    show cnt p (k + d + 1) <= _
    simp only [cnt]; split <;> omega

/-- an interval (lo, hi] has hi - lo points -/
theorem cnt_interval (lo : Nat) : forall k, cnt (fun y => decide (lo < y)) k = k - (lo + 1)
  | 0 => by simp [cnt]
  | k+1 => by
    simp only [cnt, cnt_interval lo k]
    by_cases h : lo < k <;> simp [h] <;> omega

/-- pigeonhole: a set mapped injectively into a list is no larger than the list -/
theorem pigeon (g : Nat -> Nat) (k : Nat) : forall (L : List Nat) (p : Nat -> Bool),
    (forall y, y < k -> p y = true -> List.Mem (g y) L) ->
    (forall y z, y < z -> z < k -> p y = true -> p z = true -> Not (g y = g z)) -> cnt p k <= L.length
  | [], p, h1, _ => by
    rw [cnt_zero (fun y hy => by
      cases e : p y with
      | false => rfl
      | true => exact nomatch h1 y hy e)]
    exact Nat.zero_le _
  | a :: L, p, h1, h2 => by
    have r := pigeon g k L (fun y => p y && !(g y == a))
      (fun y hy hp => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hp
        cases h1 y hy hp.1 with
        | head => exact absurd rfl hp.2
        | tail _ m => exact m)
      (fun y z hyz hz hy hz' => by
        simp only [Bool.and_eq_true] at hy hz'
        exact h2 y z hyz hz hy.1 hz'.1)
    have o : cnt (fun y => p y && (g y == a)) k <= 1 := by
      refine cnt_le_one (fun y z hyz hz hy hz' => ?_)
      simp only [Bool.and_eq_true, beq_iff_eq] at hy hz'
      exact h2 y z hyz hz hy.1 hz'.1 (by rw [hy.2, hz'.2])
    have u := cnt_or (p := p) (q := fun y => p y && (g y == a)) (r := fun y => p y && !(g y == a)) (k := k)
      (fun y _ hp => by cases h : g y == a <;> simp [hp])
    rw [List.length_cons]; omega

structure Bad (n N : Nat) (f : Nat -> Nat -> Nat) : Prop where
  reg : forall x y, n <= x -> x < y -> y <= N -> f x y < x
  no4 : forall a b c d, n <= a -> a < b -> b < c -> c < d -> d <= N ->
    Not (f a b = f a c /\ f a c = f a d /\ f b c = f b d)

section row
variable {n N : Nat} {f : Nat -> Nat -> Nat}

/-- members of row r in (r, y] whose colour lies in L -/
def inL (f : Nat -> Nat -> Nat) (r : Nat) (L : List Nat) (y : Nat) : Bool := decide (r < y) && L.contains (f r y)

/-- a colour class with minimum b has at most b+1 members -/
theorem class_size (h : Bad n N f) {r b : Nat} (hr : n <= r) (hb : r < b)
    (hmin : forall y, r < y -> y < b -> Not (f r y = f r b)) :
    cnt (inL f r [f r b]) (N+1) <= b + 1 := by
  have u := cnt_or (p := inL f r [f r b]) (q := fun y => y == b)
    (r := fun y => decide (b < y) && (f r y == f r b)) (k := N+1) (fun y hy hp => by
      simp [inL] at hp
      by_cases e : y = b
      . left; simp [e]
      . right
        have : Not (y < b) := fun hlt => hmin y hp.1 hlt hp.2
        have hby : b < y := by omega
        simp [hby, hp.2])
  have o : cnt (fun y => y == b) (N+1) <= 1 := cnt_le_one (fun y z hyz _ hy hz => by
    simp at hy hz; omega)
  have q := pigeon (f b) (N+1) (List.range b) (fun y => decide (b < y) && (f r y == f r b))
    (fun y hy hp => by
      simp at hp
      exact List.mem_range.mpr (h.reg b y (by omega) hp.1 (by omega)))
    (fun y z hyz hz hy hz' => by
      simp at hy hz'
      intro e
      exact h.no4 r b y z hr hb hy.1 hyz (by omega)
        (And.intro hy.2.symm (And.intro (by rw [hy.2, hz'.2]) e)))
  rw [List.length_range] at q
  omega

/-- the longest prefix (r, q] whose colours all lie in L -/
def ext (f : Nat -> Nat -> Nat) (N r : Nat) (L : List Nat) : Nat -> Nat
  | 0 => r
  | k+1 => let q := ext f N r L k
           if q < N && L.contains (f r (q+1)) then q+1 else q

def reach (f : Nat -> Nat -> Nat) (N r : Nat) (L : List Nat) : Nat := ext f N r L N

theorem ext_ge (r : Nat) (L : List Nat) : forall k, r <= ext f N r L k
  | 0 => Nat.le_refl _
  | k+1 => by
    have := ext_ge r L k; simp only [ext]; split <;> omega
theorem ext_le {r : Nat} (hr : r <= N) (L : List Nat) : forall k, ext f N r L k <= N
  | 0 => hr
  | k+1 => by
    have := ext_le hr L k; simp only [ext]; split
    . rename_i h; simp at h; omega
    . exact this
theorem ext_cov (r : Nat) (L : List Nat) : forall k y, r < y -> y <= ext f N r L k -> List.Mem (f r y) L
  | 0, y, h1, h2 => by simp only [ext] at h2; omega
  | k+1, y, h1, h2 => by
    simp only [ext] at h2
    split at h2
    . rename_i h; simp at h
      by_cases e : y = ext f N r L k + 1
      . rw [e]; exact h.2
      . exact ext_cov r L k y h1 (by omega)
    . exact ext_cov r L k y h1 h2
theorem ext_stuck {r : Nat} (hr : r <= N) (L : List Nat) : forall k, ext f N r L k = r + k \/
    ext f N r L k = N \/ Not (List.Mem (f r (ext f N r L k + 1)) L)
  | 0 => by left; rfl
  | k+1 => by
    have ih := ext_stuck hr L k
    have le := ext_le (f := f) hr L k
    by_cases c : (ext f N r L k < N && L.contains (f r (ext f N r L k + 1))) = true
    . have e : ext f N r L (k+1) = ext f N r L k + 1 := by simp only [ext]; rw [ite_eq_left c]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at c
      rcases ih with h | h | h
      . left; omega
      . omega
      . exact absurd c.2 h
    . have e : ext f N r L (k+1) = ext f N r L k := by simp only [ext]; rw [ite_eq_right c]
      rw [e]
      right
      by_cases hN : ext f N r L k < N
      . right; intro hm; apply c
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]; exact And.intro hN hm
      . left; omega

theorem ext_sub {r : Nat} {L M : List Nat} (h : forall x, List.Mem x L -> List.Mem x M) :
    forall k, ext f N r L k <= ext f N r M k
  | 0 => Nat.le_refl _
  | k+1 => by
    have ih := ext_sub (r := r) h k
    simp only [ext]
    by_cases c : (ext f N r L k < N && L.contains (f r (ext f N r L k + 1))) = true
    . rw [ite_eq_left c]
      by_cases e : ext f N r L k = ext f N r M k
      . have c2 : (ext f N r M k < N && M.contains (f r (ext f N r M k + 1))) = true := by
          rw [<- e]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at c
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
          exact And.intro c.1 (h _ c.2)
        rw [ite_eq_left c2]; omega
      . split <;> omega
    . rw [ite_eq_right c]; split <;> omega

theorem reach_stuck {r : Nat} (hr : r <= N) (L : List Nat) (h : reach f N r L < N) :
    Not (List.Mem (f r (reach f N r L + 1)) L) := by
  rcases ext_stuck (f := f) hr L N with e | e | e
  . have := ext_le (f := f) hr L N; unfold reach at h; omega
  . unfold reach at h; omega
  . exact e

/-- colours in order of first appearance, after the starting list L0 -/
def cols (f : Nat -> Nat -> Nat) (N r : Nat) (L0 : List Nat) : Nat -> List Nat
  | 0 => L0
  | j+1 => f r (reach f N r (cols f N r L0 j) + 1) :: cols f N r L0 j

/-- the prefix covered by L0 and the next j classes -/
def q (f : Nat -> Nat -> Nat) (N r : Nat) (L0 : List Nat) (j : Nat) : Nat := reach f N r (cols f N r L0 j)

theorem q_ge (r : Nat) (L0 : List Nat) (j : Nat) : r <= q f N r L0 j := ext_ge r _ N
theorem q_le {r : Nat} (hr : r <= N) (L0 : List Nat) (j : Nat) : q f N r L0 j <= N := ext_le hr _ N
theorem q_mono (r : Nat) (L0 : List Nat) (j : Nat) : q f N r L0 j <= q f N r L0 (j+1) :=
  ext_sub (fun _ hx => List.Mem.tail _ hx) N
theorem cols_length (r : Nat) (L0 : List Nat) : forall j, (cols f N r L0 j).length = L0.length + j
  | 0 => rfl
  | j+1 => by simp only [cols, List.length_cons, cols_length r L0 j]; omega

/-- sum over i < j of (q i + 2) -/
def sq (f : Nat -> Nat -> Nat) (N r : Nat) (L0 : List Nat) : Nat -> Nat
  | 0 => 0
  | j+1 => sq f N r L0 j + (q f N r L0 j + 2)

theorem inL_cons (r a : Nat) (L : List Nat) (y : Nat) (h : inL f r (a :: L) y = true) :
    inL f r [a] y = true \/ inL f r L y = true := by
  simp only [inL, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil, or_false] at *
  rcases h.2 with e | e
  . left; exact And.intro h.1 e
  . right; exact And.intro h.1 e

theorem count_cols (h : Bad n N f) {r : Nat} (hnr : n <= r) (hr : r <= N) (L0 : List Nat) (K : Nat)
    (hK : K <= N + 1) : forall j,
    cnt (inL f r (cols f N r L0 j)) K <= cnt (inL f r L0) K + sq f N r L0 j
  | 0 => by simp [cols, sq]
  | j+1 => by
    have ih := count_cols h hnr hr L0 K hK j
    have step : cnt (inL f r (cols f N r L0 (j+1))) K <=
        cnt (inL f r (cols f N r L0 j)) K + (q f N r L0 j + 2) := by
      by_cases hN : q f N r L0 j < N
      . have u := cnt_or (p := inL f r (f r (q f N r L0 j + 1) :: cols f N r L0 j))
          (q := inL f r [f r (q f N r L0 j + 1)]) (r := inL f r (cols f N r L0 j)) (k := K)
          (fun y _ => inL_cons (f := f) r (f r (q f N r L0 j + 1)) (cols f N r L0 j) y)
        have s := class_size h (r := r) (b := q f N r L0 j + 1) hnr (by have := q_ge (f := f) (N := N) r L0 j; omega)
          (fun y h1 h2 he => by
            have m := ext_cov (f := f) (N := N) r (cols f N r L0 j) N y h1 (by show y <= q f N r L0 j; omega)
            rw [he] at m
            exact reach_stuck hr _ hN m)
        have k := cnt_mono_k (p := inL f r [f r (q f N r L0 j + 1)]) hK
        have e : cnt (inL f r (cols f N r L0 (j+1))) K =
          cnt (inL f r (f r (q f N r L0 j + 1) :: cols f N r L0 j)) K := rfl
        rw [e]; omega
      . have a := cnt_mono_p (p := inL f r (cols f N r L0 (j+1))) (q := fun y => decide (r < y)) (k := K)
          (fun y _ hy => by simp only [inL, Bool.and_eq_true] at hy; exact hy.1)
        rw [cnt_interval] at a; omega
    simp only [sq]; omega

theorem q_bound (h : Bad n N f) {r : Nat} (hnr : n <= r) (hr : r <= N) (L0 : List Nat) (j : Nat) :
    q f N r L0 j <= r + cnt (inL f r L0) (q f N r L0 j + 1) + sq f N r L0 j := by
  have hle := q_le (f := f) hr L0 j
  have a := count_cols h hnr hr L0 (q f N r L0 j + 1) (by omega) j
  have b := cnt_mono_p (p := fun y => decide (r < y)) (q := inL f r (cols f N r L0 j)) (k := q f N r L0 j + 1)
    (fun y hy hp => by
      simp only [decide_eq_true_eq] at hp
      simp only [inL, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
      exact And.intro hp (ext_cov (f := f) (N := N) r _ N y hp (by show y <= q f N r L0 j; omega)))
  rw [cnt_interval] at b; omega

theorem cnt_strict {p q : Nat -> Bool} {k x : Nat} (h : forall y, y < k -> p y = true -> q y = true)
    (hx : x < k) (h1 : p x = false) (h2 : q x = true) : cnt p k + 1 <= cnt q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : x = k
    . subst e
      have := cnt_mono_p (p := p) (q := q) (k := x) (fun y hy => h y (by omega))
      simp only [cnt, h1, h2]; simp; exact this
    . have a := ih (fun y hy => h y (by omega)) (by omega)
      have b := h k (by omega)
      simp only [cnt]
      cases hp : p k with
      | false => simp; omega
      | true => rw [b hp]; simp; omega

theorem cnt_le (p : Nat -> Bool) : forall k, cnt p k <= k
  | 0 => Nat.le_refl _
  | k+1 => by have := cnt_le p k; simp only [cnt]; split <;> omega

/-- colours below r not used yet -/
def miss (f : Nat -> Nat -> Nat) (N r : Nat) (L0 : List Nat) (j : Nat) : Nat :=
  cnt (fun x => !((cols f N r L0 j).contains x)) r

theorem miss_drop (h : Bad n N f) {r : Nat} (hnr : n <= r) (hr : r <= N) (L0 : List Nat) :
    forall j, q f N r L0 j < N -> 1 + j <= miss f N r L0 0 := by
  have fresh : forall j, q f N r L0 j < N ->
      f r (q f N r L0 j + 1) < r /\ (cols f N r L0 j).contains (f r (q f N r L0 j + 1)) = false := by
    intro j hj
    have g := q_ge (f := f) (N := N) r L0 j
    refine And.intro (h.reg _ _ hnr (by omega) (by omega)) ?_
    have := reach_stuck hr _ hj
    cases e : (cols f N r L0 j).contains (f r (q f N r L0 j + 1)) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp e) this
  have low : forall j, q f N r L0 j < N -> miss f N r L0 j + j <= miss f N r L0 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : q f N r L0 j < N := Nat.lt_of_le_of_lt (q_mono r L0 j) hj
      have a := ih hj'
      have .intro f1 f2 := fresh j hj'
      have s := cnt_strict (p := fun x => !((cols f N r L0 (j+1)).contains x))
        (q := fun x => !((cols f N r L0 j).contains x)) (k := r) (x := f r (q f N r L0 j + 1))
        (fun y _ hy => by
          simp only [cols, List.contains_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at hy
          simp only [hy.2, Bool.not_false])
        f1 (by simp only [cols, q, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true])
        (by simp only [f2, Bool.not_false])
      unfold miss at *; omega
  intro j hj
  have a := low j hj
  have .intro f1 f2 := fresh j hj
  have s := cnt_strict (p := fun _ => false) (q := fun x => !((cols f N r L0 j).contains x)) (k := r)
    (x := f r (q f N r L0 j + 1)) (fun _ _ hy => by cases hy) f1 rfl (by simp only [f2, Bool.not_false])
  unfold miss at *; omega
end row

/- ---- arithmetic of the two rows ---- -/

def su (A : Nat -> Nat) (n : Nat) : Nat -> Nat
  | 0 => 0
  | k+1 => 2 * su A n k + n + A k + 2
def uu (A : Nat -> Nat) (n k : Nat) : Nat := n + A k + su A n k
/-- smallest upper bound for the (j+2)-th member of the first class, over all stages k -/
def mn (A : Nat -> Nat) (n j : Nat) : Nat -> Nat
  | 0 => 100000
  | k+1 => if j + 2 <= A k then Nat.min (uu A n k + j + 2 - A k) (mn A n j k) else mn A n j k
def nxt (c s m : Nat) : Nat := s + Nat.min (c + s + 1) m + 1
def se (A : Nat -> Nat) (n : Nat) : Nat -> Nat
  | 0 => 0
  | j+1 => nxt (n+1) (se A n j) (mn A n j n)

def allM (hi : Nat) : Nat -> Nat -> (List Nat -> Bool) -> Bool
  | 0, _, P => P []
  | len+1, lo, P => (List.range (hi+1)).all (fun a => if lo <= a then allM hi len a (fun t => P (a :: t)) else true)

theorem allM_sound {hi : Nat} : forall {len lo P}, allM hi len lo P = true -> forall A : Nat -> Nat,
    (forall k, k < len -> A k <= hi) -> (0 < len -> lo <= A 0) -> (forall k, k + 1 < len -> A k <= A (k+1)) ->
    P ((List.range len).map A) = true
  | 0, lo, P, h, A, _, _, _ => h
  | len+1, lo, P, h, A, h1, h2, h3 => by
    have a := (List.all_eq_true.mp h) (A 0) (List.mem_range.mpr (by have := h1 0 (by omega); omega))
    rw [ite_eq_left (h2 (by omega))] at a
    have b := allM_sound a (fun k => A (k+1)) (fun k hk => h1 (k+1) (by omega)) (fun _ => h3 0 (by omega))
      (fun k hk => h3 (k+1) (by omega))
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; exact b

/-- for every admissible profile one of the two rows runs out before T -/
def chk (n T : Nat) : Bool :=
  allM (n+2) n 1 (fun l =>
    Nat.blt (uu (fun k => l.getD k 0) n (n-1)) T || Nat.blt (n + 1 + se (fun k => l.getD k 0) n (n+1)) T)

theorem upper_core {n N : Nat} {f : Nat -> Nat -> Nat} (hn : 1 <= n) (hN : n + 1 <= N) (hB : N < 100000)
    (h : Bad n N f) (hc : chk n N = true) : False := by
  let L0 := [f n (n+1)]
  let al := fun K => cnt (inL f n L0) K
  let Q := fun k => q f N n L0 k
  let e := fun j => q f N (n+1) [] j
  let A := fun k => al (Q k + 1)
  have hQN : Q (n-1) = N := by
    apply Classical.byContradiction; intro hne
    have hle : Q (n-1) <= N := q_le (f := f) (show n <= N by omega) L0 (n-1)
    have hlt : q f N n L0 (n-1) < N := by show Q (n-1) < N; omega
    have a := miss_drop h (Nat.le_refl n) (by omega) L0 (n-1) hlt
    have b := cnt_strict (p := fun x => !(L0.contains x)) (q := fun _ => true) (k := n) (x := f n (n+1))
      (fun _ _ _ => rfl) (h.reg _ _ (Nat.le_refl n) (by omega) (by omega)) (by simp [L0]) rfl
    have c := cnt_le (fun _ => true) n
    have d : miss f N n L0 0 = cnt (fun x => !(L0.contains x)) n := rfl
    omega
  have heN : e (n+1) = N := by
    apply Classical.byContradiction; intro hne
    have hle : e (n+1) <= N := q_le (f := f) hN [] (n+1)
    have hlt : q f N (n+1) [] (n+1) < N := by show e (n+1) < N; omega
    have a : 1 + (n+1) <= miss f N (n+1) [] 0 := miss_drop h (Nat.le_succ n) hN [] (n+1) hlt
    have c := cnt_le (fun x => !((cols f N (n+1) [] 0).contains x)) (n+1)
    have d : miss f N (n+1) [] 0 = cnt (fun x => !((cols f N (n+1) [] 0).contains x)) (n+1) := rfl
    omega
  have Qmono : forall k, Q k <= Q (k+1) := fun k => q_mono n L0 k
  have Q0 : forall k, n + 1 <= Q k := by
    intro k
    have h0 : n + 1 <= Q 0 := by
      apply Classical.byContradiction; intro hne
      have g : n <= Q 0 := q_ge (f := f) (N := N) n L0 0
      have e0 : q f N n L0 0 = n := by show Q 0 = n; omega
      have s := reach_stuck (f := f) (show n <= N by omega) L0 (by show q f N n L0 0 < N; omega)
      have e1 : reach f N n L0 = n := e0
      rw [e1] at s; exact s (List.Mem.head _)
    induction k with
    | zero => exact h0
    | succ k ih => exact Nat.le_trans ih (Qmono k)
  have Ahi : forall k, A k <= n + 2 := by
    intro k
    have s := class_size h (r := n) (b := n+1) (Nat.le_refl n) (by omega) (fun y h1 h2 _ => by omega)
    have t := cnt_mono_k (p := inL f n [f n (n+1)]) (k := Q k + 1) (l := N + 1)
      (by have := q_le (f := f) (show n <= N by omega) L0 k; show q f N n L0 k + 1 <= N + 1; omega)
    show cnt (inL f n [f n (n+1)]) (Q k + 1) <= n + 2
    omega
  have Alo : 1 <= A 0 := by
    have s := cnt_strict (p := fun _ => false) (q := inL f n L0) (k := Q 0 + 1) (x := n+1)
      (fun _ _ hy => by cases hy) (by have := Q0 0; omega) rfl (by simp [inL, L0])
    show 1 <= cnt (inL f n L0) (Q 0 + 1); omega
  have Amono : forall k, A k <= A (k+1) := fun k => cnt_mono_k (by have := Qmono k; omega)
  -- members of the first class beyond n+1 take different colours in row n+1
  have link0 : forall y j, y <= e j -> al (y+1) <= 1 + j := by
    intro y0 j hle
    have hQ' : e j <= N := q_le (f := f) hN [] j
    have u := cnt_or (p := inL f n L0) (q := fun y => y == n+1)
      (r := fun y => decide (n+1 < y) && (f n y == f n (n+1))) (k := y0 + 1) (fun y _ hp => by
        simp [inL, L0] at hp
        by_cases e : y = n+1
        . left; simp [e]
        . right; have : n + 1 < y := by omega
          simp [this, hp.2])
    have o : cnt (fun y => y == n+1) (y0 + 1) <= 1 := cnt_le_one (fun y z hyz _ hy hz => by
      simp at hy hz; omega)
    have p := pigeon (f (n+1)) (y0 + 1) (cols f N (n+1) [] j)
      (fun y => decide (n+1 < y) && (f n y == f n (n+1)))
      (fun y hy hp => by
        simp at hp
        exact ext_cov (f := f) (N := N) (n+1) _ N y hp.1 (by show y <= e j; omega))
      (fun y z hyz hz hy hz' => by
        simp at hy hz'
        intro ee
        exact h.no4 n (n+1) y z (Nat.le_refl n) (by omega) hy.1 hyz (by omega)
          (And.intro hy.2.symm (And.intro (by rw [hy.2, hz'.2]) ee)))
    rw [cols_length] at p
    simp only [List.length_nil] at p
    show cnt (inL f n L0) (y0 + 1) <= 1 + j
    omega
  have link : forall k j, A k <= 1 + j + (Q k - e j) := by
    intro k j
    by_cases hc3 : Q k <= e j
    . have := link0 (Q k) j hc3; show al (Q k + 1) <= _; omega
    . have a := link0 (e j) j (Nat.le_refl _)
      have b := cnt_lip (inL f n L0) (e j + 1) (Q k - e j)
      have c : e j + 1 + (Q k - e j) = Q k + 1 := by omega
      rw [c] at b
      show cnt (inL f n L0) (Q k + 1) <= _
      have a' : cnt (inL f n L0) (e j + 1) <= 1 + j := a
      omega
  -- pass to the finite profile
  let l := (List.range n).map A
  have la : forall k, k < n -> l.getD k 0 = A k := by
    intro k hk; simp [l, List.getD, hk]
  have hp := allM_sound hc A (fun k _ => Ahi k) (fun _ => Alo) (fun k _ => Amono k)
  let A' := fun k => l.getD k 0
  have sQ : forall k, k <= n -> sq f N n L0 k <= su A' n k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.le_refl _
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b := q_bound h (Nat.le_refl n) (show n <= N by omega) L0 k
      have c : A' k = cnt (inL f n L0) (q f N n L0 k + 1) := la k (by omega)
      simp only [sq, su]; omega
  have uQ : forall k, k < n -> Q k <= uu A' n k := by
    intro k hk
    have a := sQ k (by omega)
    have b := q_bound h (Nat.le_refl n) (show n <= N by omega) L0 k
    have c : A' k = cnt (inL f n L0) (q f N n L0 k + 1) := la k hk
    show q f N n L0 k <= n + A' k + su A' n k
    omega
  have mb : forall j m, m <= n -> e j + 1 <= mn A' n j m := by
    intro j m
    induction m with
    | zero => intro _; have : e j <= N := q_le (f := f) hN [] j; simp only [mn]; omega
    | succ m ih =>
      intro hm
      have a := ih (by omega)
      simp only [mn]
      split
      . rename_i hh
        have ha : A' m = A m := la m (by omega)
        have hl := link m j
        have := uQ m (by omega)
        exact Nat.le_min.mpr (And.intro (by omega) a)
      . exact a
  have sE : forall j, sq f N (n+1) [] j <= se A' n j /\ e j <= n + 1 + sq f N (n+1) [] j := by
    intro j
    have b : forall j, e j <= n + 1 + sq f N (n+1) [] j := by
      intro j
      have b := q_bound h (Nat.le_succ n) hN [] j
      have z : cnt (inL f (n+1) []) (q f N (n+1) [] j + 1) = 0 := cnt_zero (fun y _ => by simp [inL])
      rw [z] at b; exact b
    induction j with
    | zero => exact And.intro (Nat.le_refl _) (b 0)
    | succ j ih =>
      refine And.intro ?_ (b (j+1))
      have m := mb j n (Nat.le_refl n)
      have : e j + 1 <= Nat.min (n + 1 + se A' n j + 1) (mn A' n j n) :=
        Nat.le_min.mpr (And.intro (by omega) m)
      show sq f N (n+1) [] j + (e j + 2) <= se A' n j + Nat.min (n + 1 + se A' n j + 1) (mn A' n j n) + 1
      omega
  have f1 := uQ (n-1) (by omega)
  have f2 := sE (n+1)
  have hp' : (Nat.blt (uu A' n (n-1)) N || Nat.blt (n + 1 + se A' n (n+1)) N) = true := hp
  simp only [Bool.or_eq_true, Nat.blt_eq] at hp'
  rcases hp' with g | g <;> omega

theorem Bad.mono {n N M : Nat} {f : Nat -> Nat -> Nat} (h : Bad n N f) (hM : M <= N) : Bad n M f :=
  { reg := fun x y h1 h2 h3 => h.reg x y h1 h2 (by omega)
    no4 := fun a b c d h1 h2 h3 h4 h5 => h.no4 a b c d h1 h2 h3 h4 (by omega) }

/-- g(4,n) <= 2^(n-1) (n+7) - 3 for n = 2, 3, 4, 5, 6: that is 15, 37, 85, 189, 413. -/
theorem g4_upper (n N : Nat) (f : Nat -> Nat -> Nat) (hn : n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6)
    (hN : 2^(n-1) * (n+7) - 3 <= N) : Not (Bad n N f) := by
  intro h
  rcases hn with e | e | e | e | e <;> subst e
  . exact upper_core (by decide) (by decide) (by decide) (h.mono (M := 15) hN) (by decide +kernel)
  . exact upper_core (by decide) (by decide) (by decide) (h.mono (M := 37) hN) (by decide +kernel)
  . exact upper_core (by decide) (by decide) (by decide) (h.mono (M := 85) hN) (by decide +kernel)
  . exact upper_core (by decide) (by decide) (by decide) (h.mono (M := 189) hN) (by decide +kernel)
  . exact upper_core (by decide) (by decide) (by decide) (h.mono (M := 413) hN) (by decide +kernel)

/-- Doubling: a good f on [n,N] gives a good one on [n+1, 2N+4], so g(4,n+1) >= 2 g(4,n) + 3. -/
def dbl (f : Nat -> Nat -> Nat) (N x y : Nat) : Nat :=
  if N + 2 <= x then y - x - 1 else if y <= N + 1 then f (x-1) (y-1) else x - 1

theorem doubling {n N : Nat} {f : Nat -> Nat -> Nat} (h : Bad n N f) : Bad (n+1) (2 * N + 4) (dbl f N) := by
  constructor
  . intro x y h1 h2 h3
    unfold dbl
    split
    . omega
    . split
      . have := h.reg (x-1) (y-1) (by omega) (by omega) (by omega); omega
      . omega
  . intro a b c d h1 h2 h3 h4 h5 hh
    have .intro e1 (.intro e2 e3) := hh
    by_cases ha : N + 2 <= a
    . simp only [dbl, ha, ite_eq_left] at e1; omega
    . by_cases hb : N + 2 <= b
      . simp only [dbl, hb, ite_eq_left] at e3; omega
      . have r := h.reg (a-1) (b-1) (by omega) (by omega) (by omega)
        have vb : dbl f N a b = f (a-1) (b-1) := by
          unfold dbl; rw [ite_eq_right ha, ite_eq_left (show b <= N + 1 by omega)]
        have hc : c <= N + 1 := by
          apply Classical.byContradiction; intro hc
          have : dbl f N a c = a - 1 := by unfold dbl; rw [ite_eq_right ha, ite_eq_right hc]
          omega
        have hd : d <= N + 1 := by
          apply Classical.byContradiction; intro hd
          have : dbl f N a d = a - 1 := by unfold dbl; rw [ite_eq_right ha, ite_eq_right hd]
          omega
        have low : forall x y, Not (N + 2 <= x) -> y <= N + 1 -> dbl f N x y = f (x-1) (y-1) := by
          intro x y hx hy; unfold dbl; rw [ite_eq_right hx, ite_eq_left hy]
        rw [low a b ha (by omega), low a c ha hc] at e1
        rw [low a c ha hc, low a d ha hd] at e2
        rw [low b c hb hc, low b d hb hd] at e3
        exact h.no4 (a-1) (b-1) (c-1) (d-1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (And.intro e1 (And.intro e2 e3))

/- ---- witness checker: one number per row, 8 bits per entry ---- -/
def tab (n : Nat) (rows : List Nat) (x y : Nat) : Nat := (rows.getD (x - n) 0 / 256^(y - x - 1)) % 256

def scan (f : Nat -> Nat -> Nat) (a b i : Nat) : List Nat -> Nat -> Bool
  | [], _ => true
  | c :: l, m => if f a c == i then !(m.testBit (f b c)) && scan f a b i l (m ||| 2^(f b c)) else scan f a b i l m

theorem scan_mask {f a b i} : forall {l m}, scan f a b i l m = true -> forall c, List.Mem c l -> f a c = i ->
    m.testBit (f b c) = false
  | [], _, _, _, hc, _ => by cases hc
  | x :: l, m, h, c, hc, hi => by
    unfold scan at h
    by_cases e : f a x = i
    . rw [ite_eq_left (by simpa using e)] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      cases hc with
      | head => exact h.1
      | tail _ hc =>
        have := scan_mask h.2 c hc hi
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    . rw [ite_eq_right (by simpa using e)] at h
      cases hc with
      | head => exact absurd hi e
      | tail _ hc => exact scan_mask h c hc hi

theorem scan_sound {f a b i} : forall {l m}, scan f a b i l m = true ->
    l.Pairwise (fun c d => f a c = i -> f a d = i -> Not (f b c = f b d))
  | [], _, _ => List.Pairwise.nil
  | x :: l, m, h => by
    unfold scan at h
    by_cases e : f a x = i
    . rw [ite_eq_left (by simpa using e)] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.Pairwise.cons ?_ (scan_sound h.2)
      intro d hd _ hi he
      have := scan_mask h.2 d hd hi
      rw [Nat.testBit_or, Bool.or_eq_false_iff, <- he, Nat.testBit_two_pow_self] at this
      exact absurd this.2 (by decide)
    . rw [ite_eq_right (by simpa using e)] at h
      exact List.Pairwise.cons (fun d _ hi => absurd hi e) (scan_sound h)

def rowsOk (n N : Nat) (f : Nat -> Nat -> Nat) : Bool :=
  (List.range' n (N - n)).all (fun a => (List.range' (a+1) (N - a)).all (fun b =>
    Nat.blt (f a b) a && scan f a b (f a b) (List.range' (b+1) (N - b)) 0))

theorem rowsOk_sound {n N f} (h : rowsOk n N f = true) : Bad n N f := by
  have key : forall a b, n <= a -> a < b -> b <= N ->
      f a b < a /\ scan f a b (f a b) (List.range' (b+1) (N - b)) 0 = true := by
    intro a b h1 h2 h3
    have x := (List.all_eq_true.mp h) a (List.mem_range'_1.mpr (by omega))
    have y := (List.all_eq_true.mp x) b (List.mem_range'_1.mpr (by omega))
    simp only [Bool.and_eq_true, Nat.blt_eq] at y
    exact y
  constructor
  . intro x y h1 h2 h3; exact (key x y h1 h2 h3).1
  . intro a b c d h1 h2 h3 h4 h5 hh
    have p := scan_sound (key a b h1 h2 (by omega)).2
    have hc : (List.range' (b+1) (N - b))[c - (b+1)]? = some c := by
      rw [List.getElem?_range' (by omega)]; congr 1; omega
    have hd : (List.range' (b+1) (N - b))[d - (b+1)]? = some d := by
      rw [List.getElem?_range' (by omega)]; congr 1; omega
    have .intro lc ec := List.getElem?_eq_some_iff.mp hc
    have .intro ld ed := List.getElem?_eq_some_iff.mp hd
    have := List.pairwise_iff_getElem.mp p _ _ lc ld (by omega)
    rw [ec, ed] at this
    exact this hh.1.symm (by rw [<- hh.2.1, <- hh.1]) hh.2.2

/-- the row check on [lo, lo+len) only; long tables are checked in blocks to keep the kernel small -/
def part (N : Nat) (f : Nat -> Nat -> Nat) (lo len : Nat) : Bool :=
  (List.range' lo len).all (fun a => (List.range' (a+1) (N - a)).all (fun b =>
    Nat.blt (f a b) a && scan f a b (f a b) (List.range' (b+1) (N - b)) 0))

theorem rows_join {N f lo k l} (h1 : part N f lo k = true) (h2 : part N f (lo + k) l = true) :
    part N f lo (k + l) = true := by
  unfold part at *
  rw [<- List.range'_append_1, List.all_append, h1, h2]; rfl

theorem bad_of_part {n N f len} (h : part N f n len = true) (e : len = N - n) : Bad n N f := by
  subst e; exact rowsOk_sound h

/- GENERATED WITNESSES BELOW -/
def w2 : List Nat := [
  16843009,
  9481627016836696506881,
  9481626735370276176641,
  18735823281461592320,
  845533032022277,
  1694364648734976,
  5514788471040,
  17230332160,
  50462976,
  131328,
  256,
  0]
theorem w2_ok : Bad 2 14 (tab 2 w2) := rowsOk_sound (by decide +kernel)
/-- g(4,2) = 15 exactly -/
theorem g4_2_exact : (exists f, Bad 2 14 f) /\ (forall f, Not (Bad 2 15 f)) :=
  And.intro (Exists.intro _ w2_ok) (fun f => g4_upper 2 15 f (by decide) (by decide))

def w3 : List Nat := [
  232492351723552517870071938527247877728918557405661401885240311472213618327552,
  1787633500011848337152707685999621592529564697692158000039367424319029504,
  5321327629157228253457581881774736286765616239584532894856178764970328320,
  27741996984036953055940163284025820060213080110492166679028796181512192,
  162077267234814168377024103898313274465594030669298842575409579687936,
  105734941556164778439018773940709299136604909428859410735903670528,
  2479536861361210286529820088269502136912423850753012955277820160,
  25108601506886658678653953019385423289238748540864936673536,
  62771785108445540611600547559747184806924285588475100659968,
  172600316661777001432516828612396254066792079244400918784,
  862405854920711485915678456645249882226465793038745856,
  757132244472495215244982628143020869749189835358464,
  18999767378886648055216203359151022684818536268032,
  74350689613489501652245132498579026593146011904,
  313608673036422651011305995462629742793064704,
  1486373390087377480898359138695240273232128,
  5464529247453287905752847152185016975616,
  20011376718272490338853433276725592320,
  72956781498752245296327372520423680,
  264625479264658496900423911342336,
  954154417186781389109644624128,
  3416467015609337987117220096,
  12131907574542231144628480,
  42649378395939397566720,
  148080050112590643456,
  506097522914230528,
  1694364648734976,
  5514788471040,
  17230332160,
  50462976,
  131328,
  256,
  0]
theorem w3_ok : Bad 3 36 (tab 3 w3) := rowsOk_sound (by decide +kernel)
/-- g(4,3) = 37 exactly -/
theorem g4_3_exact : (exists f, Bad 3 36 f) /\ (forall f, Not (Bad 3 37 f)) :=
  And.intro (Exists.intro _ w3_ok) (fun f => g4_upper 3 37 f (by decide) (by decide))

def w4 : List Nat := [
  53675771972025826101660842420003427351685041261747763889166970798815001967160910429481327191969075291511945016163503236722255260243317055808788370775121075335464019302232697087678189735510016,
  278745484397334623349229680118919912080183989087638436810177108821262684401745754003664147689238759585997852238802702316284410971156432193559205762207756429067190663279036739361809211851521,
  271942652385505205661895711665805952989723607939895147080583827164141094915049819178015079650638477848581173176908241548209240302731866887835176972176429228111292927396749265246882170115,
  6381955072070665672130261717179030669909392845565189821972540030242638892812925654540943535404956484026465006068946791415169217623315125109751271372831137245173407333900530024628422150,
  12464946449370306586562996104381474276359244873984037795448615638454281132533836799438878433681315324336645520294900076462113025079922049319572624996270771171377966472802746400900613,
  381882989475331574168507724974672316156330917312560801695414218006754519449191583807081462878226572898330877957180743665169177476862417597998803432045074004522235309416446427908,
  127873716079580189938843821619204656611421855493632424359559519959709080160263857872147724119539888267233692655560582962069762582706417870559262655583924241240262791415008986883,
  2230830791410769557776854186072151640031266290425499699590219239519646497612589998266930034563456917742619063908910205869250399429766642181153092005008026997543892289929152266,
  5808261254848539103405732464494152937775997009862291747728087333266417827026271570839325316699089905234288032518254169915399326523473593911856542789473139440594252479399179,
  3774251031919578495312661143822083712809202334895868286355270895221026282431578301860151111045818282555921273449646011452622099259719674266431033858146585199711787615498,
  59546504407144711152617857844174327710553489741034072153421011048704812659523529382186943975610437676639700637528668992993266440289154422917392510026960224770750285827,
  346419880536639227798523818035480905991758562209882902254247459820614229867892545710922150761298782922623517661229718502568171861817263991260371314237056793086397963,
  1577300679535913696066175747505330714548543110660037077258258175744797676158871550168936531687532189633230480357764061774328697265287279030863091957627785136375041,
  8790480826055876070723963604724332141209812906163266083224975078540057961434856330663367857661080064576713601936276679874744437056227034705208252992964926965507,
  3499439915618523787896894390349637249772782873307891761614874782971268208673050644619805462961433584529159489760785078005113188182138561025823949545839857937,
  80761924228115347596102291061777119726649060629286043542155002714598265175726700863222532638297121908360420842401560431107442740121059967755505106407587841,
  631968974249905561235785439782482696381902093706870461352142788626367537874599339443289264700630657589224724022664106429055305910821551086489587566184964,
  1637544493291354348720012797014324857660769587667689018395697370796572743861007800770899503101983754802356618878431862675581814767294062397029725570580,
  9618180643951310453931424970190275983381632973286600692209793046069539711981464087418603811975246607050850653365524054371660443599947274537663599889,
  53130890159792301156865787433896519716396134815790160104827304194982341462271451201670989548833381599910552577815707275154086239541656438363329294,
  256320969932795962510398373160729265776790416946139855092978912890605121944136711812727367995010844418559236953119873815458263495374915181216780,
  96943574209365893021527703906885164394325599486976022587043506556642760498273913944338862165414831473674367895786113845375973578998552007174,
  4102289295270264501143137759576443644440807642739384996650219896969226126026836393327273203920536551262926425389986708502502257818586125070,
  726884084458255843761051097144194862499859641482932312208109371531211902123020770598416121262964756217527461887092469786028600604234521,
  51261247623529765158233254519482051703868530015165190804605912846815184960867999733886171303322251539693143894782175682253594248941057,
  33316212102323081141425302429753726429164721286742233950326776082591540615083707436833216572463511752697641879199003236067703980056,
  263331676305901004257384532036073650372282259234830074739206630699828134180434879120848237176206332796449810417457373619834788101,
  2714298572140075812144460222975050882690854332005459235314901436604686625547115144495941506725225564568870305396722231065121549,
  3989777922587370185610824271093568036443836741424046176020507855265265628116480432627718222400075105553629809736274272917784,
  5265488334779059373080723204461443756344987130557513934046163392986494878029616891803568751811708035358689360288047046682,
  50513376763244118378826800418136370956939433699048832789811245178181122748595996335890930129687961474476827990777991709,
  594434310200483384617872329405697890217720882239181648970812322327690594456664250389338094459236723924031563910679811,
  1240965406591614863614792618319283920971446025775860750770040934768238073953904286596346972554650485430700443108642,
  1822781966397834345364954998713138217616061003107477198652676624313504112017555300404666918980117077256510117412,
  4706260985847003937754624146015808430563577129738603722845709242285107393601310064017864867856521295962317597,
  46017802660414950245549442461627771096637143160344532771731515614796343099135970631827031799696633821660675,
  71684966150913498363939225605252525204119854017430230106699775249508929343986626864015613547975045873671,
  3079734786623439120691479964502157502220208692415003636979975230553479723000928858693827353102411497755,
  22505086057984203399814976548502995466631758965869882966017383757665782604111305769907433020628009216,
  85766128958331174996828720547376471761772299214455492653235041963764362317702556866422956141707520,
  326647521494771701027852300594387177664118320189381855353377650875573286476934865504472664244480,
  1243246491195555662985712545119472705112553111610534931758030933907000127540406711912033812736,
  4728617584188122534497566566570783193260328261645691371257540699536297284297994552528208128,
  17971888914623460001785912124096195828807601293213791661465910404290528595278419479101696,
  68252403871140884192151190810645585191179864509273833609207236136786702827217959911680,
  258992643240366709970024071822423458695625142448950365393801795925052845035662475520,
  981930991637067738533037322424853907180484137338085227545460256604619656845721856,
  3719421760220519594709641071458461636059306882753742540122586905769537647542528,
  14074904626401341155369551180448584754667373453244490859944217516317499064576,
  53206320320083115796502214552783413060461247639578808291150702859268522240,
  200908376731585909003289530495857585636730733310239547502516820489928960,
  757732674659559167681610489823847515648573117298337402803617999749376,
  2854167979341253430934067387297856786733073467201373332716912771328,
  10736104290209390090280639838755114122905891386547328850516377856,
  40324667621550816273340152132335840518108259929059738750419200,
  151216515076059384791099823806775455053185084489917867884800,
  566073426779046459040877649791461066728553822781039575296,
  2115067740399359165005943800147287156857825817473974528,
  7886371708761984763216637815612029382059524471521536,
  29338906471050674953628154929291868389231120482560,
  108873724432616589554458274966207996112469623040,
  402899786963638594028541288046365747380879616,
  1486373390087377480898359138695240273232128,
  5464529247453287905752847152185016975616,
  20011376718272490338853433276725592320,
  72956781498752245296327372520423680,
  264625479264658496900423911342336,
  954154417186781389109644624128,
  3416467015609337987117220096,
  12131907574542231144628480,
  42649378395939397566720,
  148080050112590643456,
  506097522914230528,
  1694364648734976,
  5514788471040,
  17230332160,
  50462976,
  131328,
  256,
  0]
theorem w4_ok : Bad 4 84 (tab 4 w4) := rowsOk_sound (by decide +kernel)
/-- g(4,4) = 85 exactly -/
theorem g4_4_exact : (exists f, Bad 4 84 f) /\ (forall f, Not (Bad 4 85 f)) :=
  And.intro (Exists.intro _ w4_ok) (fun f => g4_upper 4 85 f (by decide) (by decide))

def w5 : List Nat := [
  6023292821388585597204659142623312476822171803249475656309261973557531150267238523286434275395797252195129302615965564239698011741758380926343624880493530046220987428817476204670813595786497368139568141588495948237850114338290326414442440676885616328116361831589678546082620989642413817917490385977088455147290676189512973183233694636885784872621534532669354224692037927454889557648870750662006572843008,
  5974029789950528212004192182441505682666810925460221296433232763399584781971623224404334099696669026436972671106317600457465910384460535993836122903082671583597036979476717523621450702031261360471860900676836031029673461896962203730658309348194334917885103321299113798480841668567030184539541288152056535562847309059286443960893962775660371281538465104400740411977237994989063114977333961382441255681,
  137862233981140619012491608446846587468255509065613210046120922832271230830366837587310010539542678562225110941681420529431158891491590431973490887232197892982350214357430685906251393355669769778955484044914145674278799226211715794159062377042420367743612719383718337044623466072046860309157186397519035478186063978579571311122502177362311937902071897100072945311825770574206462082431861621845722371,
  268918421644319338850319057977866930976023673239484148311466447096183545581697061026258617226586979721796135812785183983686025024999025249891967538280257037075074178745581220926225393777159309826927535472111770685341397826525332140973369653068372048534256380952633865039449296221872510813374152329668238544112830591967805784934701992474507406878361635245974321502563230603873357252574773084489222,
  1757117571411570311957095246849550588652373516646744506590012959618283268846989349860626613915684883228166493355690346676257222985528520731513769143364737668838146048216205483506122002848662500336809530130925643906719955822914049174338681423141191085055974167120011670038361952074288624122365253497774040940674519288325392856506859735775975865528497870020190330449641501314881413781296802825733,
  5504901783486292658210282933580353455135431758295803009766170799136009802663562600858270719236660619982984414791562512452953770330203806228798666115731722268122291025679994699348570225643372594736145836482474275863738406102515712808498586384879313405197717523104754047671538502651877922747691918860124662984526692920032650848288486934245378570608048123109128791233404825145590459784893563652,
  16091477575609282417166902261375063376493968050422448425726355625329665147496711395138549175821220869287738977889863996305262743141429307182439499945932715053910840893048289916602588075704944963816724197449266620275591899064074808561088964216942671303312110150138090685148757061366908201969861091589844434306655135320519832432678493236830211866257171157251286339039151823151888818266834691,
  104570701343419173513270183417977992078846407591037249008741486827985232700593726829227172399766417698540792294532893567131056053087918122624818721395733148233515017622812465330109957868704639614919786450365737056935177767090467244426308248763188031066149592297356150935932420749500137560339154297323033603358972529691107799048275723181533678734037101728235408130789425493054977352992522,
  816933741145931057561010202999108093064230310922606124221107707356614287459569230519084262682780183927826079199515145465358105789127024846293409086631709701123095250353429665175537180892822269089370658131432221753555262262445815630406476071576180160826163153968350955639438159258754431633146798740530218675236529752556101751119964323571339262280092898964333888810348054867076855694599,
  332533182852827810835247101228602887810128258789273870960372552881310444877613434224853095013333335268467424015502272846933481759509254535955340151270438962212825738175925921317988433046411022268346477016057110446353610299501417984570963003059020682961525449552568810209743348699148186930310984228017722986525906149225209478112586161393985387384139661413553039915290204443956020741,
  13716062308206465090001160063296567485433101591413150174743438268481279306007516061958937474454042963454153187555751748191889135297574200162651780955578612202280190678085732610013882459823688673978320131172206760509567706957374928103520329692770179812175368858396703491133487833380925800282770104089380737537526047604887316829151102674091696909045431117993687970893708099418391811,
  14824805729818352198513331894369140962964683769047221093457166096068400668860066941945479584259511864940126113466230401525824098114150707791652917315824575596382971433539668275236243063984751880917682152159675922187447777241835446733705393313977112344358452003240777689063916431590500378105645153377627798834985072241574483391017458884097063592614111571123254441894667138764299,
  95842854898711734233441915159568515753638689704889346848316914446639740565718606313681335211366802275005405741370285412904924766102076889089549164051879526263763641976772783052383473188561069855458490781846169626106226822155193614405798472917363088438566431709081603294328765779579224682953225213573179646552196066134116943181227147501910529553150080532417390286178690860292,
  966316667053122188262812672672605062567745405045896902576725617731459856086264013782378475986181444704199813590849928641438084082628896756807535234586491398338271544817307090829455174014013565341221843857740300088972312664170972174588592342701450002366060651221852573280437293138210767177609781553642997761306513130968323917419424196552101386172098114941550874019884238595,
  2620294740035431546571506641826292593828003169961013372329291494664232460952731932451243707971071941824313465998316962291076894296860958097171874416503338963669329160285873872388225714016595273851637218283452204292990486588822387962302564602554539815489950643089829506822790675875659499028891398063686371994935261761516873591405694322916066050282015866829029313077383441,
  7983091005706935609811106046857254581782200144418813572089904541369837955317865805524955171615810952656337689160541891709265179243495218381621891482630866511332641730937346723611241281266546042512570936936372969168988173550610341539719410316297690636067289431774796667324826722405075026426586247941615236323584612586842658344712260913548347452075290752046258622758913,
  40016693167505196826769232131769504782060090340698731146400254958917713911307602147830204148239036249995596498802477690928053868067507493519462706571499996344960754701155438728851957331094573550759277435882626927866661163998262435083815411031392089131086109985819761695481607124812806621451134901929131739737797835196290927795234258030790672703345557444896502254084,
  139160836147131970311305493216839269020752021244832521641319661540728455686865337611319202937049362211452599205192250401792777461432496489033974097300304147822935321690836781549954110291249806829364060805803887110037050558215514916417671506374354237625641894773837739314339071829741646988999177061740777273639529670049297785519091601597969630093655698005570684436,
  5802796385424119387215777601382594520508943882527536399061461612475663901709908929461075138676414726676296194801799493424509361600458496143561491163419872345786729264006512597600415904246269442271703794813129127982005358568901440306600970117966215508009849338051106724022972001938353892822852447278867327024709760419807871611042047592975732831189890074023185,
  286430645445284464787537990643074080242706748942375102321288311955991040684779494627862386793599255953096180881186317086344375341126206229351772456771588355151836346259068584108589702602703937819258687826902744114990169067574852727897116927862195743865305401699482568996721201755544603447088110614789823966770444802627794861239396707500514631699069303460622,
  23701524154498456831021381509615214089196623856928080241375135988962115051210015719798155072755467424474195376032951680001255000908058342775152032460826742258483510587130653642019374340922693279681616660397436441757949461714415005121926319484955768803338913825331226504642097459016567327642020509094297854939748356490439459685368894550764591298920405009420,
  28236724161692766441457668778748964259826982147378919442430800116018062324079601333534898899623624011641601702461700894934451637181092603123055075304224321599397207753139556605668319837364648928738439984657779438598673188194418829577472237936641146464140498063325032158469584115522594517905097738706177555830921554568989402371744687042798498013865379846,
  220838339427666441734291490652083966594398375900466220924954122934644211665945262017895676976985343321232096641156069969104345867494274747639817376520080519827426394818737640971671938424669604637551382530967015963792884322682572580252063132341993937405516077945622446870156581063464157286475612993130035177169380884966353776941484006952457096710656768,
  985234309741441638660190859421211129454802633548188082364503305358786993159267954236263858241240264815344320693591854146579025312683861912427725790086802901349848471406748662082115968413438645589092459477668239427253821108749632905487073626755181016016229545300694960909374225820151387747287719971830024769676474059722690371547601480869633371411225,
  4566371541161512176453289258823295841958827107467492270657307152196279926307490219612557290704407597958667387036760459341224164118822180531821031934185988985442289564659783742533095632477640432560560570885232010636144292089344387404289004546175651595454210825068931632555596124112517112236624365057983259057903339802303118783455964702540055973402,
  11307140406425248867695208593377810264098255189448128621147205939456928610790003118427303060068913762926713099584431321903146439484446000221852782066191992078842665682509020898941933496103333500497235478878342590136079785401446334421115673141744801034659732000344350616791815477766616665696323530682994523238428922375414108419791566228314849285,
  40536662747374266235932485488539351676185345171048936973120829134054481829796237755347653745313172957245174541771789401298567588383419046459915457224379852962675533295290329798448766508006625423607254380557074762235260667725578578590558728921290187251815498849970394120917703113817575628921153605666217795341203986096713057468677856992631045,
  58702646256697689922862704583320262355512721483272554272054142022815767465168742357683047050423479014025114844442209864537216148662649230660787087711077127369125853531869684391131839031101599909013314830691860660509779630487867111078985577443591630640189504596508412696992252619848972486261170633306974637092498972191512352931578217173772,
  396433115221571718627660080352008384616186500548971396895296127364422344312073928369014426876580781744497889855893648231679018391597956623797080584254718238745815245814498147518468671491834320375312894455896410981105220375858064949063292770028554529796520945487825704535138711923233146016629109442102969470327073677950459062878388158727,
  2183574747822379369366691608568195246902342220367012526975390067602738904348558932400096108315741151910072370245138553628677510116229584975716298715263253707333810037125151540728883155326696025325773755541647370914371881484750691820091819840360531939824069611331818510110034370284846428838990843686735042174789141063552165440332898330,
  5206811028022645755010929144347485869763456176688906967513432731632849784969855096742636202267293216334856550850565322684544712746469862241509698043594228068642586483780748965772245742743591605952262669491551713424691507671984879733507635691636069859584942652592491969093793257338699426433692466032217913434584991421755264369627677,
  116520707148844280074369161107443619258951577981020926756243833947043604786527586193050342342083422158664095182251179490818751434674651224714714950083730184306568215953579690582004036297223619553051950440503170053222679673734536383389638950107294136222630971125520802809792529906956630942258373820971894842674032469551502551223555,
  453789239913842307472084566817291404491627674199703324621374599296398612829272617187273951824311430200631316186911225816083792429839244576631407773074879899681958535307139247932952659754837622428759308682875655399609548489903126701277135150105647986230326926838600450726326215755375260571034664406745293627373800261319050134788,
  1677160632307244455767405836881390303639511653235917357652938613051265271098271302474070033005020747827628836395488360373566483041139617383941626303032341578908161509409372942319424302324791891769495660612614313515187471378211050871749965139216512260837866822052135012908373527076931182755599327401480435370637666569559283236,
  806963029270701274937561177993103217494692594568637662597795640269603648728382715036322283366278218190227568669684818037714035075744412258524835129735402051827264336964194517345953279700082751370526024605124540710543493760902881993412521818338278160143748678350697124252382073869518243631799811195822515293214866778367005,
  5522808173525357433970682304330997448266875964294627370545668891283203459185123477038572642562673106639563929174719033272799040828152627614684965892807358326575991914490023029589030301569874173991885169111360505507761012338469283987424698943955737900265789556602016660438708735810672621493460860117134129705627500414467,
  12160213342392312820138867224778862712083054755297978862549365355526256533520844123645220921419731428136562535903152709397940805983455673136860517308753248349812731863782537159125759654611692638809705748755492967820590172707440600920777479245890847152874430804227672813469124902975496308808928682745903810966290759714,
  331772386455053559637806828626703274244619782342275627938589943307418390718804386553137241911528726029524987745983157500599116534891715199966465157814060429031486401422436514665898285877984027495870424182339127271008517082293541245540874340270252302568352651147971345460032623584656120784296011650510541344586465563,
  7567981995242321133391047648980178217180055299544851338609959949319044105894990203716892687093721406355678974087125910653442020719196872230400927030500501678560889904235279376147184864470378866558043682805384561456572421752314727266657982684485353901026695365018667817677630195580079917529149388401787803926784,
  921436144626142929459027940993495333336652969587479057335629105405078739536921139928857480420498118230019906538739625208594773160616585758938856429167594572356113760480598026911598054671679064766178501751738318816223470085604541287546629289435228951979436501174214248567731571307371561652299464812844319637760,
  28105886910227758000887662504485779113921151873156693217394928672796379235410616241433008682111530096748074638762559453404194881153278264925377158312199031979941352094521596132951060432780330253751159720152092092897397318889666066915642854290074904218920779460390517313562832712770869430399347704260808802560,
  107463489112252841470063921781236733667748064151042854272059560501381393311283303377937551913098555710346265544516075424475832864599963572024153775498036647007585656283422046537665507159374928505469292836300997467618446601894579746297143213883191129646803602543917949559565109866667439111308997277991960832,
  130510516840856133043206492297018986934412171111165347544994644871225456887992441767189614769251792105346962743643100988318706758493164348411056125188919735350755819186735738377853283755368004485938652923758459073621619338039875838359922808971826238675350315328919312234563097508580218263648375400431872,
  1556379383170944167666487268880452183362105727070618064506059588244215665196388611202630830435066217122445594333146150951719794351136453779945764270038306204129383371053357323150012418755522795542392170128308795804939328889598920350394489777575827328987369450662760297144091297106161358945351834403072,
  5916748881343914090399481989499122653862632743391234608532720517449312017649805187483429774291480667757520732994734444795386125503443735499126423194020435651872989932132978357235474592762268962316938830918698949749487955856767867548756424658124865097357050134899841647664412121259722470677335376164,
  22476038621301632083732178353485554276927029561491832523549536890440479789429552454729310196448692466628623692543989879941735992412423145099710696431505565004238793981902221481341454551329437850279571632883588483832084167988627944815119226379070422561876339905702961552240293200842267963192115456,
  29959006098340137246312208608588640014436257603840914050379860002478715977334738933827748008064107183682543765730312473862614683014330249507309095607631021474128322329236761813160567742124585373898371098942986861598682801413259196190820293033285347324345549964729971731809881718072917077667840,
  322363733753041626235784074413227068228785542237727040966606041420401893481106410036873585533024378147696119625081642894159204970730729642640737834851747024258063272081252853946709569894821024716398242311977210805611432194997412176082772576085895364939967958260924854758311166648652470026496,
  1221444519763091951884734204599283324777034648012232521255676768926714688418264905447900526819763065348297198405793764650904227099226535458589678831924564624990412640664502796017716101160953264241432361731757302503742617569389189621296291186697570767065102090622941425812963081285049396736,
  4640659042222038279884303683308467549608226051566214958981873801905576107369217543192102991577674151315778706785868461979252347263628529589953125401023798805634876752486897239497557551715726277368845848411742090863805965415668562679085646015605683192116094280218776001018285433756451072,
  17548507690790264981147156142376163900678057862023530489829832385201825106462453350037121101398836224445097291278093186043927554457075783231348356309426608549458032118306068432980879263287227080627956455937713595437475091556783330782062185014607160169861477890031120251656523435081984,
  66289267837363480809726833368437280511798576695039910649015356493939166274613543396317247131669378830718378242078939321992758930927794869095607978097289839748774321271304072058457886619974354141926522090453707415104056886931759809939716217528711364646795885145752540283304983795712,
  249945656324095302071697516934973929232831872046693754533153001622521071222867537157573940530998735954586579006520326232492976747665901106771274030430455908396114025037965138194901280659501313335006313204397194236218107500759678037642032482639355000650869059497616469279541166336,
  938078452921458063554640193628047801761169015321048551683211968464840443395423592316303326844682941223855624710235476539046457787602109640568965295169486181155692114645129441517825385397953382891253244842576683143698843694009450997545113452337397908133610829941182055212777728,
  6792931242451180296879732802111858182289019835813603564825245902865918465650876267818911537254865580542491790097829587101683739402175511740325962248649611227518301232630046451163196702347539847431730522023710255802754027163720572467979319221149339319591640142547183539978533,
  5405145919105922556532119151119603007919665143886992547082929942251776263790414562814669188889032487106381577881440209439911512877179109496945372127971505133730072649044853464270323651763542321226155840371381491422403968776164079357081043919203508203840657068827467915832,
  50013177114614300948900224265245975569501604249243581016787589398609048768831429475036081626750915556160094479784172129987560960886878446996480449860501949679083719800896848376388655093433990299608274996795032783115928424756704682694903976290567314410063295098927587072,
  186225454154194291836110549202286612358297286086452887484827672820752040701968637123790941333020105410210653865420731532195280181289438436961756963772344415345640393631784727510970348848856617345911650851359660755780962608304226013928676991704116247443203391523782912,
  700409835922695540440272275087859311628957380846043159025858885966095578622424810414246923225348775718553355792886472318631223473447609269052923680979479969239471916026247594572215288434850928127950994784579682871044101244741228820250618609534618144694527504561664,
  2600001536200914618205235259863516083867014456898631147796024393811458883090577488877277831608465651946402787858915680386445856228891910553770913162187728801864560640815103785896869926880787604161486090317469982979826221730100405299914027354736310246884767837440,
  1562034560242842189376431972602076941017957803331074811888378707768551930070443352977986578365770479283971153358051160272559164018998487311774640967014199093189865393223345154178927609547797252604698753249507325842264750092702140714058666736206602362547470592,
  69878961500095373969282903003518465339385606962211223856553704881481016952641435682050983594434223810686099273572249051983104975151987697681178266182637467553988633738710163359587904076462908192848216690047001867515746303835579637432186225105653801152545024,
  155688494122760500632046971374695862708683422724161230502551662005751054196386855299179197371542751780771471053984335627380574642426771732840248190508607370876002454689491205392028147374972063495457449523570682879879345761787692110800739661568883837436160,
  1807077108120888110615699050611152821756953894345137081445440807965076225310982497542518072961731029795861609449992705224184924885178322352173037594555945532188021991353794396136939356551655727540726757603338247391017680616037696779492989441909371059968,
  1814082691553930640731896033849930880126726425465944409456279358278917550939042773513322229690785429774139392560008673634215702036852244366553073559680975237591077236222744904919097096584954149847906645801119076396796766991894326351823275094551167232,
  15850064806439989410695693279643233040772735951762012062589613435394626182938686461936586594256182225078372428495238305377292239495409188072258528081088817189235477426219200010478882378366176208540039812099999551984462666143179716342148094989836851,
  104596304829487836033353140521964692606471212769883604555217530200970629178396528185766885751180982933240374993049959320165861378369672609063128234660157786616397394994462524572503055695294930076724961689853452169903351159834346725705101066764544,
  88536497918277622654226922460851217036468990205269443401006315247397194145803030508304768117595998701836605296952870860625748130941550056627497408927463170681724238719386729080817525590868809082206252870054787510858894358520830070649235046681,
  7335350322811606179030545089412101821248738713261863949003591418341811966225671843292772915219976757876512026536639955641129460353498661796982660948006706697234632479558803300374430519591611646128251941949116763405188771479976018012406016,
  1138705706705130019585227892379375344345425317681872662345884068923007716174113204809228884926333256284279900421569507820687592017851704020128289973895528521130666278888346117770154766768401979621074532903465845032276679828773850085785856,
  7666438221983759363707720719148904247554514083254868045665826490384778693181605743047874433019702018246952599004149942901863142042752263866953098070497651678380963952647568613644225223644004379314702731180203709888233504502760989655296,
  14429285799029809460149238440093732984171069522048164692323232027697701440348349956980620189499002814895931026431432177810513201876038742840877346974639196425338022680430633887200298941501594478976124396760016096628133400705328483584,
  49802486223243409761237890096904627323645102863327952412434019946118288498330862460872614743870695647826960983907363532599501957569047304566282379143140876428741067544144020494236096660541874057470129939551526281643486376087388416,
  172980050303468259992943710426380141450181040125848955043616885247139410837919456931907811220461655948098615809487883100725780935321604674854211463346614217014018001782349796788361644318886545992210104302321795302372244696614164,
  581675294033323658364121213774948281001074911488056483772344055072155296230120736364989235563045416088179378296609443241938289207202158704384690878443901633945762997738686970004518923824212299408430455095028420656679109132597,
  1912112878797911476453438844197100299440849601470367927503290977238873644520876477814555927189702202175473938704280259779390790797148092997485261930693731854198453355255317890626545319210667318013497043952491650586790462720,
  111991533950732742893717102281048938547568995534665377608005624763919220209963253260776748934130076093229003738151591961096980098425427763543269199873467870225086524676012749654753501071771500783870289863084367591606714624,
  18298987508172299887518039036390718301988427749373755653300505395343819668061976764126513286624741119044681048787551438525235018420252478862715899173980954883416766289594468788305790615656157592208252768465624872391424,
  44043881139068167049901900801555693569866088726305665450413100876602791950866044408942806554171218168431530056068400274511729561352455121986407534040107941574221228539212783355951476803820145278681716779928939266304,
  3141323783626318285315135148074812158631996976307504293136746813202358794074763866682471669296247229340654426066602951245164127839425140432211007689395292818401705623406208955455049876324117394700582768029728133888,
  9970740710719686884928104614597194113508961752157886874519263283557231096754942916721007908035332371569343777058307265351291177474500292099007205111580738131942169300507709250795046436442436943108573778651927636,
  29964947137550642163950931803610661831077543475967993511922649949464038742517494699571448025175994509457332675961722747286429124924004312597343922082840717691639457930077830034428253424862998750695166878810368,
  428051206004599520752014004234939343856397122224585609466482769146450962040722505085527533382895296024566981700956388058048523909788617076850821564043535184566668761143692886379360253149272555079994810958080,
  1652402644984435040073105296940632678782067865178396200726279620806437356529971707249129544170188493693156291281601961850774064984212504968703095276931836553559542502490159208138120065769374606610023973120,
  6377852603567981258627562069681771662597986217449237751851995799353713447610824722687176410404071239415421133960324347069515950960207908128740893825463335126584121706104562808034625557321887870854758656,
  24613310059240285710818580364020300483216874361505333377410007148172972544048622905986095855052123731804494160554261838513459806936858276263614537989889389514946408249441176598748904717703735096246528,
  94973177288254471211418931224008517224259238519920241354094358223126960677216647417872690847513063221259763736625026157369620822013298482028652185445557133561224965173482049721142786531714241003776,
  366408641240631157675596808207276311273252193614102633604222171967590809977513131286082792036049875449836805306972527375179840910857399696885000319797300153631603605947595716224307281288665104640,
  1413391830855540184303079751253005281793913034217839157886770535648796600818940365609767130660163467545420541084974790324744533147364657024787414219523018571444031998774520217677345908936802560,
  5451171511190878550530701056431005752643299559103866809597844578317154688137578367708099042693387144980140864998391193711690674752705455014132015389991536788143017233657205737708951173202176,
  21020629621493372094248034509882654778434087219899607065236295905297647087211605204113457934552776347113213833529685987177140691009834837989016382753794071412432751844146257324670976131328,
  81045392685145995509709054758131614592208146629100525021410200884937143257366386364715445248376988902920907863903931148117147202214507782535467110900131649399147822731715057564126413056,
  312417776997396508891647362156383238109992734591672695094691878475802158516845468362744904062137481249729781994462993784467142891296282145220074127610371903685469564735288271303737600,
  1204109331322037003216772379546151784059267173489927595017578749003197660877357382766875391104696678114940498615434595787506560640398997128558515051824627155880929480175057027334400,
  4639987192374976146779481447925513844731934482348178612584052139493332578313621698210072268424487578508297016855461414470462282662780828622465295088559527589806615129308180644096,
  17876649645598614256810335110347157355399830344731748270041747229269235522754164531199365391977553742695733246071802496663972901656262010591792542015348067781067771393291190528,
  68860739535087804454153596932559672870373209444495796229207190580635315083870094936584515568054503444700903398640464230674619186175923474129218848011759691072083798584852736,
  265198501531468835811100868516897509067249342206575003041264867370850308230397401067076211225377685867174214081300585776389039942410443239782219057719007782712389121736960,
  1021131793960941154192047847718686703064856777424173054930426353656616862946981421047340462941572139271427829147116633405099018315707755502918660118719059656931448848640,
  3930984145760086595691339561692353559905354733804345719651999293538475427222550758501619046031299582516431189606065834457727927173338738673586043137590801416572764416,
  15129578989688464093046844602474949945170362034357482201101643137131997006087716175926032846472980453140028990649247342487452398636500224273031524165762797063504128,
  58217777968756210631540601726910717956876688046061480214111968882341110838231810357246548024946081687793940026952343824704707350594320314852998309864498148802816,
  223967335972819759373503776271108057384498630450836115547541579141642024888412028915164180638113607345740788317113536007100795972714107924372918861158145982720,
  861412018574943636592000300962777823241983196178689742221516718111871427988207221180992316616334308978658196890408120894331362723317000464262941696906625280,
  3312311058617422219262701077603671083303783660776566047208785713678530063500214665672361533652489606496157966473013639691114223352419987691188160517243136,
  12733325858111214289405863201451137869408478365156739409628014637627196724302714350025280587978216088064188872433088113823228754167511493433004707152128,
  48937252513664543104753126244191154568990436739863350380260586254678263234600449852608980215337479104502971438792838662511885052205595351356662743296,
  188027151930008419498103903741069538420328144007160888443991173168458161190989928810280109897988482871114082400952839376569463997829488013635354880,
  722238911048885615208069953479560075412255447262619392441755590935856861803991603061743714178964601524466533668442002842585457072190895257944320,
  2773424843246780631842466925666278384258219070301822517184260397196968872873745299641916988550436296225170636555320222150181427354923253760256,
  10646890391440827458118791388879004781005137889586086065011378973831042497365814061812099974958172334942944828001128401158255519615628214528,
  40859726519331711223058384177242615716803154436740929383873987387154005215111564636320162942934386280298112722492332752118612650883154176,
  156757958777725352296250935514361792999238238251118008110536233038205080761280930053464102963626608895411512541426787840674959680733440,
  601201604841059404794648663423318821698102165952018596934823057989608705668094963852744411841467856966439540080538675267135112085760,
  2304950910963395125711199648412741755831757670842216697999468576850503182079829276109940122973708097403038512875503752076693995776,
  8833820519595320122825402169250563923458217796618596686415174154019911553295557029961317918717509291136416298091419155824771328,
  33843463059530773577505588718315841262494656998085095297929391327021660357780394336399149344019419245282083614308210078515456,
  129608651228095030957908008644518231246018166906753114412302768026965004728515699314499611593939718054931801032018804998400,
  496157323749601475112050044367637529532877265291938770769800199932623627673639583017343929932826483136642433381430329600,
  1898558022029127873221765351436037961957015883220207767056807469765293771978573107763374031550101338364091871021629696,
  7261724602192871032371426629144499313188398237866326995289386361499126946706998415489251315625387605373727486902528,
  27762527073572114492071610758757716162039856179311396095754369313388965221182404799913370392610124444385629307136,
  106089618827454400445087250966483327663818483367021298305310832625671741432775769684850987631088197481563029760,
  405202602631905190060624110963161431912768666146904123482738906722335302618389728984532703773605845125955840,
  1546846217652604017119633389994130332573228053286645704923270990236876426816402764209438426223724292342016,
  5901835034274720256113100963040669225535951189206824912078488773787619444452033787394710852858596688128,
  22505086057984203399814976548502995466631758965869882966017383757665782604111305769907433020628009216,
  85766128958331174996828720547376471761772299214455492653235041963764362317702556866422956141707520,
  326647521494771701027852300594387177664118320189381855353377650875573286476934865504472664244480,
  1243246491195555662985712545119472705112553111610534931758030933907000127540406711912033812736,
  4728617584188122534497566566570783193260328261645691371257540699536297284297994552528208128,
  17971888914623460001785912124096195828807601293213791661465910404290528595278419479101696,
  68252403871140884192151190810645585191179864509273833609207236136786702827217959911680,
  258992643240366709970024071822423458695625142448950365393801795925052845035662475520,
  981930991637067738533037322424853907180484137338085227545460256604619656845721856,
  3719421760220519594709641071458461636059306882753742540122586905769537647542528,
  14074904626401341155369551180448584754667373453244490859944217516317499064576,
  53206320320083115796502214552783413060461247639578808291150702859268522240,
  200908376731585909003289530495857585636730733310239547502516820489928960,
  757732674659559167681610489823847515648573117298337402803617999749376,
  2854167979341253430934067387297856786733073467201373332716912771328,
  10736104290209390090280639838755114122905891386547328850516377856,
  40324667621550816273340152132335840518108259929059738750419200,
  151216515076059384791099823806775455053185084489917867884800,
  566073426779046459040877649791461066728553822781039575296,
  2115067740399359165005943800147287156857825817473974528,
  7886371708761984763216637815612029382059524471521536,
  29338906471050674953628154929291868389231120482560,
  108873724432616589554458274966207996112469623040,
  402899786963638594028541288046365747380879616,
  1486373390087377480898359138695240273232128,
  5464529247453287905752847152185016975616,
  20011376718272490338853433276725592320,
  72956781498752245296327372520423680,
  264625479264658496900423911342336,
  954154417186781389109644624128,
  3416467015609337987117220096,
  12131907574542231144628480,
  42649378395939397566720,
  148080050112590643456,
  506097522914230528,
  1694364648734976,
  5514788471040,
  17230332160,
  50462976,
  131328,
  256,
  0]
theorem p5 : part 173 (tab 5 w5) 5 6 = true := by decide +kernel
theorem j11 : part 173 (tab 5 w5) 5 6 = true := p5
theorem p11 : part 173 (tab 5 w5) 11 6 = true := by decide +kernel
theorem j17 : part 173 (tab 5 w5) 5 12 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 6) (l := 6) j11 p11
theorem p17 : part 173 (tab 5 w5) 17 6 = true := by decide +kernel
theorem j23 : part 173 (tab 5 w5) 5 18 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 12) (l := 6) j17 p17
theorem p23 : part 173 (tab 5 w5) 23 6 = true := by decide +kernel
theorem j29 : part 173 (tab 5 w5) 5 24 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 18) (l := 6) j23 p23
theorem p29 : part 173 (tab 5 w5) 29 6 = true := by decide +kernel
theorem j35 : part 173 (tab 5 w5) 5 30 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 24) (l := 6) j29 p29
theorem p35 : part 173 (tab 5 w5) 35 6 = true := by decide +kernel
theorem j41 : part 173 (tab 5 w5) 5 36 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 30) (l := 6) j35 p35
theorem p41 : part 173 (tab 5 w5) 41 6 = true := by decide +kernel
theorem j47 : part 173 (tab 5 w5) 5 42 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 36) (l := 6) j41 p41
theorem p47 : part 173 (tab 5 w5) 47 6 = true := by decide +kernel
theorem j53 : part 173 (tab 5 w5) 5 48 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 42) (l := 6) j47 p47
theorem p53 : part 173 (tab 5 w5) 53 6 = true := by decide +kernel
theorem j59 : part 173 (tab 5 w5) 5 54 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 48) (l := 6) j53 p53
theorem p59 : part 173 (tab 5 w5) 59 6 = true := by decide +kernel
theorem j65 : part 173 (tab 5 w5) 5 60 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 54) (l := 6) j59 p59
theorem p65 : part 173 (tab 5 w5) 65 12 = true := by decide +kernel
theorem j77 : part 173 (tab 5 w5) 5 72 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 60) (l := 12) j65 p65
theorem p77 : part 173 (tab 5 w5) 77 12 = true := by decide +kernel
theorem j89 : part 173 (tab 5 w5) 5 84 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 72) (l := 12) j77 p77
theorem p89 : part 173 (tab 5 w5) 89 12 = true := by decide +kernel
theorem j101 : part 173 (tab 5 w5) 5 96 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 84) (l := 12) j89 p89
theorem p101 : part 173 (tab 5 w5) 101 12 = true := by decide +kernel
theorem j113 : part 173 (tab 5 w5) 5 108 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 96) (l := 12) j101 p101
theorem p113 : part 173 (tab 5 w5) 113 12 = true := by decide +kernel
theorem j125 : part 173 (tab 5 w5) 5 120 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 108) (l := 12) j113 p113
theorem p125 : part 173 (tab 5 w5) 125 12 = true := by decide +kernel
theorem j137 : part 173 (tab 5 w5) 5 132 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 120) (l := 12) j125 p125
theorem p137 : part 173 (tab 5 w5) 137 12 = true := by decide +kernel
theorem j149 : part 173 (tab 5 w5) 5 144 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 132) (l := 12) j137 p137
theorem p149 : part 173 (tab 5 w5) 149 12 = true := by decide +kernel
theorem j161 : part 173 (tab 5 w5) 5 156 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 144) (l := 12) j149 p149
theorem p161 : part 173 (tab 5 w5) 161 12 = true := by decide +kernel
theorem j173 : part 173 (tab 5 w5) 5 168 = true :=
  rows_join (f := tab 5 w5) (lo := 5) (k := 156) (l := 12) j161 p161
theorem w5_ok : Bad 5 173 (tab 5 w5) := bad_of_part j173 (by decide)
/-- 174 <= g(4,5) <= 189 -/
theorem g4_5_window : (exists f, Bad 5 173 f) /\ (forall f, Not (Bad 5 189 f)) :=
  And.intro (Exists.intro _ w5_ok) (fun f => g4_upper 5 189 f (by decide) (by decide))

theorem g4_6_window : (exists f, Bad 6 350 f) /\ (forall f, Not (Bad 6 413 f)) :=
  And.intro (Exists.intro _ (doubling w5_ok)) (fun f => g4_upper 6 413 f (by decide) (by decide))

end Item485
#print axioms Item485.g4_upper
#print axioms Item485.doubling
#print axioms Item485.rowsOk_sound
#print axioms Item485.g4_2_exact
#print axioms Item485.g4_3_exact
#print axioms Item485.g4_4_exact
#print axioms Item485.g4_5_window
#print axioms Item485.g4_6_window
