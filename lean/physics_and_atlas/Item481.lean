/-
Item 481: Kraft inequality for finite prefix-free program sets, and the Levin
2^(-l(p)) * t(p) time budget. Words are List Bool. Pure Lean core.
-/
namespace Item481

abbrev Word := List Bool

/-- neither word is a prefix of the other -/
def Free (u v : Word) : Prop := Not (exists s, v = u ++ s) /\ Not (exists s, u = v ++ s)

def PrefixFree (ws : List Word) : Prop := ws.Pairwise Free

/-- sum over the code of 2^(L - length) -/
def kraftSum (L : Nat) : List Word -> Nat
  | [] => 0
  | w :: ws => 2^(L - w.length) + kraftSum L ws

/-- words starting with b, first letter removed -/
def tails (b : Bool) : List Word -> List Word
  | [] => []
  | [] :: ws => tails b ws
  | (c :: w) :: ws => if c = b then w :: tails b ws else tails b ws

theorem mem_tails {b : Bool} {w : Word} : forall {ws : List Word}, List.Mem w (tails b ws) -> List.Mem (b :: w) ws
  | [], h => by cases h
  | [] :: ws, h => List.Mem.tail _ (mem_tails (ws := ws) h)
  | (c :: v) :: ws, h => by
    unfold tails at h
    by_cases hc : c = b
    . rw [ite_eq_left hc] at h
      cases h with
      | head => subst hc; exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (mem_tails h)
    . rw [ite_eq_right hc] at h; exact List.Mem.tail _ (mem_tails h)

theorem free_cons {b : Bool} {u v : Word} (h : Free (b :: u) (b :: v)) : Free u v := by
  constructor
  . intro hs
    have .intro s hs := hs
    exact h.1 (Exists.intro s (by rw [hs]; rfl))
  . intro hs
    have .intro s hs := hs
    exact h.2 (Exists.intro s (by rw [hs]; rfl))

theorem tails_free {b : Bool} : forall {ws : List Word}, PrefixFree ws -> PrefixFree (tails b ws)
  | [], _ => List.Pairwise.nil
  | [] :: ws, h => tails_free (ws := ws) (List.Pairwise.of_cons h)
  | (c :: w) :: ws, h => by
    have ih := tails_free (b := b) (List.Pairwise.of_cons h)
    unfold tails
    by_cases hc : c = b
    . rw [ite_eq_left hc]
      refine List.Pairwise.cons ?_ ih
      intro v hv
      subst hc
      exact free_cons (List.rel_of_pairwise_cons h (mem_tails hv))
    . rw [ite_eq_right hc]; exact ih

theorem kraft_split (L : Nat) : forall (ws : List Word), Not (List.Mem [] ws) ->
    kraftSum (L+1) ws = kraftSum L (tails false ws) + kraftSum L (tails true ws)
  | [], _ => rfl
  | [] :: ws, h => absurd (List.Mem.head ws) h
  | (c :: w) :: ws, h => by
    have ih := kraft_split L ws (fun hm => h (List.Mem.tail _ hm))
    have e : L + 1 - (c :: w).length = L - w.length := by simp
    cases c <;> simp [tails, kraftSum, ih] <;> omega

/-- Kraft: a finite prefix-free code satisfies sum 2^(-l) <= 1. -/
theorem kraft (L : Nat) : forall (ws : List Word), (forall w, List.Mem w ws -> w.length <= L) ->
    PrefixFree ws -> kraftSum L ws <= 2^L := by
  induction L with
  | zero =>
    intro ws hl hf
    match ws with
    | [] => exact Nat.zero_le _
    | [w] => simp [kraftSum]
    | u :: v :: ws =>
      exfalso
      have hu : u = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (hl u (List.Mem.head _)))
      exact (List.rel_of_pairwise_cons hf (List.Mem.head _)).1 (Exists.intro v (by rw [hu]; rfl))
  | succ L ih =>
    intro ws hl hf
    by_cases hn : List.Mem [] ws
    . match ws, hn with
      | [w], _ => simp only [kraftSum]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      | u :: v :: ws, hn =>
        exfalso
        cases hn with
        | head => exact (List.rel_of_pairwise_cons hf (List.Mem.head _)).1 (Exists.intro v rfl)
        | tail _ hm => exact (List.rel_of_pairwise_cons hf hm).2 (Exists.intro u rfl)
    . rw [kraft_split L ws hn]
      have b (c : Bool) : kraftSum L (tails c ws) <= 2^L := by
        refine ih _ ?_ (tails_free hf)
        intro w hw
        have := hl _ (mem_tails hw)
        simp at this; exact this
      have := b false; have := b true
      rw [Nat.pow_succ]; omega

/-- Steps that phase k gives to a program of length l: 2^(k-l), or 0 when l > k. -/
def budget (k l : Nat) : Nat := if l <= k then 2^(k - l) else 0

def phaseWork (k : Nat) : List Word -> Nat
  | [] => 0
  | w :: ws => budget k w.length + phaseWork k ws

theorem phaseWork_le (k : Nat) (ws : List Word) (hf : PrefixFree ws) : phaseWork k ws <= 2^k := by
  have e : forall vs : List Word, phaseWork k vs = kraftSum k (vs.filter (fun w => decide (w.length <= k))) := by
    intro vs
    induction vs with
    | nil => rfl
    | cons w vs ih =>
      by_cases h : w.length <= k
      . simp [phaseWork, budget, h, kraftSum, ih]
      . simp [phaseWork, budget, h, ih]
  rw [e]
  refine kraft k _ ?_ (List.Pairwise.filter _ hf)
  intro w hw
  have := (List.mem_filter.mp hw).2
  simpa using this

/-- Work of phases 0..k. -/
def totalWork : Nat -> List Word -> Nat
  | 0, ws => phaseWork 0 ws
  | k+1, ws => totalWork k ws + phaseWork (k+1) ws

theorem totalWork_lt (ws : List Word) (hf : PrefixFree ws) : forall k, totalWork k ws < 2^(k+1)
  | 0 => by have := phaseWork_le 0 ws hf; simp only [totalWork]; omega
  | k+1 => by
    have h1 := totalWork_lt ws hf k
    have h2 := phaseWork_le (k+1) ws hf
    simp only [totalWork]; rw [Nat.pow_succ 2 (k+1)]; omega

theorem exists_clog (t : Nat) (ht : 1 <= t) : exists c, t <= 2^c /\ 2^c < 2 * t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    . subst h0; exact Exists.intro 0 (by decide)
    . have .intro c (.intro h1 h2) := ih (by omega)
      by_cases h : t + 1 <= 2^c
      . exact Exists.intro c (And.intro h (by omega))
      . exact Exists.intro (c+1) (by rw [Nat.pow_succ]; constructor <;> omega)

/-- Levin bound: a program w that needs t steps is finished by some phase k, and all work
    up to and including that phase is below 4 * 2^l(w) * t. -/
theorem levin_bound (ws : List Word) (hf : PrefixFree ws) (w : Word) (t : Nat) (ht : 1 <= t) :
    exists k, t <= budget k w.length /\ totalWork k ws < 4 * (2^w.length * t) := by
  have .intro c (.intro h1 h2) := exists_clog t ht
  refine Exists.intro (w.length + c) (And.intro ?_ ?_)
  . have : w.length + c - w.length = c := by omega
    simp [budget, this, h1]
  . have h3 := totalWork_lt ws hf (w.length + c)
    have e : 2^(w.length + c + 1) = 2^w.length * (2 * 2^c) := by
      rw [Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2^c) 2]
    have h4 : 2^w.length * (2 * 2^c) <= 2^w.length * (4 * t) := Nat.mul_le_mul_left _ (by omega)
    have e2 : 2^w.length * (4 * t) = 4 * (2^w.length * t) := Nat.mul_left_comm _ _ _
    omega

/-- Optimality of the shares: for a complete code (Kraft equality), no split of T steps can
    give every program strictly more than its Levin share 2^(-l) * T. -/
def spent : List (Prod Word Nat) -> Nat
  | [] => 0
  | p :: ps => p.2 + spent ps

theorem share_optimal (L T : Nat) (ps : List (Prod Word Nat))
    (hc : kraftSum L (ps.map Prod.fst) = 2^L) (hT : spent ps <= T) :
    exists p, List.Mem p ps /\ p.2 * 2^L <= T * 2^(L - p.1.length) := by
  apply Classical.byContradiction
  intro hno
  have hall : forall p, List.Mem p ps -> T * 2^(L - p.1.length) < p.2 * 2^L := by
    intro p hp
    apply Nat.lt_of_not_le
    intro hle
    exact hno (Exists.intro p (And.intro hp hle))
  have key : forall qs : List (Prod Word Nat),
      (forall p, List.Mem p qs -> T * 2^(L - p.1.length) < p.2 * 2^L) ->
      T * kraftSum L (qs.map Prod.fst) + qs.length <= spent qs * 2^L := by
    intro qs
    induction qs with
    | nil => intro _; simp [kraftSum, spent]
    | cons q qs ih =>
      intro h
      have a := ih (fun p hp => h p (List.Mem.tail _ hp))
      have b := h q (List.Mem.head _)
      simp only [List.map_cons, kraftSum, spent, List.length_cons, Nat.mul_add, Nat.add_mul]
      omega
  have h1 := key ps hall
  rw [hc] at h1
  have h2 : spent ps * 2^L <= T * 2^L := Nat.mul_le_mul_right _ hT
  have h3 : ps.length = 0 := by omega
  have h4 : ps = [] := List.length_eq_zero_iff.mp h3
  rw [h4] at hc
  simp [kraftSum] at hc
  exact absurd hc.symm (Nat.ne_of_gt (Nat.two_pow_pos L))

end Item481
#print axioms Item481.kraft
#print axioms Item481.levin_bound
#print axioms Item481.share_optimal
