/-
Item 465: reversible, gated, self-modifying engine.
Pure Lean core. No Mathlib, no sorry, no native_decide.

Model. A table is n words of 32 bits. `gen` reads the current table and proposes
one XOR edit of that same table (index, delta): the table is its own program for
modification. An edit is committed only if a fixed evaluator `score` strictly
improves. Every commit pushes (index, delta) on the undo log.
-/
namespace Item465

abbrev Word := BitVec 32
abbrev Table (n : Nat) := Fin n -> Word
abbrev Edit (n : Nat) := Prod (Fin n) Word

def flip {n : Nat} (t : Table n) (e : Edit n) : Table n :=
  fun i => if i = e.1 then t i ^^^ e.2 else t i

theorem flip_flip {n : Nat} (t : Table n) (e : Edit n) : flip (flip t e) e = t := by
  funext i
  by_cases h : i = e.1
  . simp [flip, h, BitVec.xor_assoc]
  . simp [flip, h]

structure State (n : Nat) where
  table : Table n
  log : List (Edit n)

/-- One step of the engine: propose from the table itself, gate, commit or stand still. -/
def step {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat) (s : State n) : State n :=
  if score s.table < score (flip s.table (gen s.table)) then
    State.mk (flip s.table (gen s.table)) (gen s.table :: s.log)
  else s

def run {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat) : Nat -> State n -> State n
  | 0, s => s
  | k+1, s => run gen score k (step gen score s)

/-- Undo exactly one committed edit. -/
def undo {n : Nat} (s : State n) : State n :=
  match s.log with
  | [] => s
  | e :: es => State.mk (flip s.table e) es

def undoN {n : Nat} : Nat -> State n -> State n
  | 0, s => s
  | k+1, s => undoN k (undo s)

theorem undo_commit {n : Nat} (t : Table n) (l : List (Edit n)) (e : Edit n) :
    undo (State.mk (flip t e) (e :: l)) = State.mk t l := by
  simp [undo, flip_flip]

theorem undoN_succ_right {n : Nat} (k : Nat) (s : State n) :
    undoN (k+1) s = undo (undoN k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    show undoN (k+1) (undo s) = undo (undoN k (undo s))
    exact ih (undo s)

/-- The log only grows, and undoing exactly the added entries restores the whole state. -/
theorem rollback_exact {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat)
    (k : Nat) (s : State n) :
    s.log.length <= (run gen score k s).log.length /\
    undoN ((run gen score k s).log.length - s.log.length) (run gen score k s) = s := by
  induction k generalizing s with
  | zero => simp [run, undoN]
  | succ k ih =>
    have h := ih (step gen score s)
    show s.log.length <= (run gen score k (step gen score s)).log.length /\ _
    by_cases hg : score s.table < score (flip s.table (gen s.table))
    . have hs : step gen score s =
          State.mk (flip s.table (gen s.table)) (gen s.table :: s.log) := by simp [step, hg]
      rw [hs] at h
      have hl : s.log.length + 1 <=
          (run gen score k (State.mk (flip s.table (gen s.table)) (gen s.table :: s.log))).log.length := by
        simpa using h.1
      refine And.intro (by rw [hs]; omega) ?_
      show undoN ((run gen score k (step gen score s)).log.length - s.log.length)
        (run gen score k (step gen score s)) = s
      rw [hs]
      have e1 : (run gen score k (State.mk (flip s.table (gen s.table)) (gen s.table :: s.log))).log.length
          - s.log.length =
          ((run gen score k (State.mk (flip s.table (gen s.table)) (gen s.table :: s.log))).log.length
          - (s.log.length + 1)) + 1 := by omega
      rw [e1, undoN_succ_right]
      have h2 := h.2
      simp only [List.length_cons] at h2
      rw [h2, undo_commit]
    . have hs : step gen score s = s := by simp [step, hg]
      refine And.intro (by rw [hs]; rw [hs] at h; exact h.1) ?_
      show undoN ((run gen score k (step gen score s)).log.length - s.log.length)
        (run gen score k (step gen score s)) = s
      rw [hs]; rw [hs] at h; exact h.2

/-- Zero regression: the score never decreases, and it pays one point per log entry. -/
theorem score_pays_log {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat)
    (k : Nat) (s : State n) :
    score s.table + ((run gen score k s).log.length - s.log.length)
      <= score (run gen score k s).table := by
  induction k generalizing s with
  | zero => simp [run]
  | succ k ih =>
    have h := ih (step gen score s)
    show score s.table + ((run gen score k (step gen score s)).log.length - s.log.length)
      <= score (run gen score k (step gen score s)).table
    by_cases hg : score s.table < score (flip s.table (gen s.table))
    . have hs : step gen score s =
          State.mk (flip s.table (gen s.table)) (gen s.table :: s.log) := by simp [step, hg]
      rw [hs]; rw [hs] at h
      simp only [List.length_cons] at h
      omega
    . have hs : step gen score s = s := by simp [step, hg]
      rw [hs]; rw [hs] at h; exact h

theorem no_regression {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat)
    (k : Nat) (s : State n) : score s.table <= score (run gen score k s).table := by
  have := score_pays_log gen score k s; omega

/-- Constant slab: if the score is bounded by B, the log never holds more than B new entries. -/
theorem log_bounded {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat) (B : Nat)
    (hB : forall t, score t <= B) (k : Nat) (s : State n) :
    (run gen score k s).log.length <= s.log.length + B := by
  have h1 := score_pays_log gen score k s
  have h2 := hB (run gen score k s).table
  omega

theorem run_fixed {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat)
    (k : Nat) (s : State n) (h : step gen score s = s) : run gen score k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => show run gen score k (step gen score s) = s; rw [h]; exact ih

theorem run_succ_right {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat)
    (k : Nat) (s : State n) : run gen score (k+1) s = step gen score (run gen score k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (step gen score s)

/-- Fixed point: after at most B steps the engine applied to itself is the identity. -/
theorem fixed_point_reached {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat) (B : Nat)
    (hB : forall t, score t <= B) (s : State n) :
    step gen score (run gen score B s) = run gen score B s := by
  have key : forall k, step gen score (run gen score k s) = run gen score k s \/
      score s.table + k <= score (run gen score k s).table := by
    intro k
    induction k with
    | zero => right; simp [run]
    | succ k ih =>
      cases ih with
      | inl h => left; rw [run_succ_right, h, h]
      | inr h =>
        by_cases hg : score (run gen score k s).table <
            score (flip (run gen score k s).table (gen (run gen score k s).table))
        . right
          rw [run_succ_right]
          have hs : (step gen score (run gen score k s)).table =
            flip (run gen score k s).table (gen (run gen score k s).table) := by simp [step, hg]
          rw [hs]; omega
        . left
          have hs : step gen score (run gen score k s) = run gen score k s := by simp [step, hg]
          rw [run_succ_right, hs, hs]
  cases key B with
  | inl h => exact h
  | inr h =>
    by_cases hg : score (run gen score B s).table <
        score (flip (run gen score B s).table (gen (run gen score B s).table))
    . have := hB (flip (run gen score B s).table (gen (run gen score B s).table)); omega
    . simp [step, hg]

/-- Main statement: rollback, zero regression, constant slab and fixed point together. -/
theorem quine_crystal {n : Nat} (gen : Table n -> Edit n) (score : Table n -> Nat) (B : Nat)
    (hB : forall t, score t <= B) (t0 : Table n) :
    (forall k, undoN (run gen score k (State.mk t0 [])).log.length
        (run gen score k (State.mk t0 [])) = State.mk t0 []) /\
    (forall k, score t0 <= score (run gen score k (State.mk t0 [])).table) /\
    (forall k, (run gen score k (State.mk t0 [])).log.length <= B) /\
    (forall k, run gen score (B + k) (State.mk t0 []) = run gen score B (State.mk t0 [])) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro k; have h := (rollback_exact gen score k (State.mk t0 [])).2; simpa using h
  . intro k; exact no_regression gen score k (State.mk t0 [])
  . intro k; have h := log_bounded gen score B hB k (State.mk t0 []); simpa using h
  . intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show run gen score ((B + k) + 1) _ = _
      rw [run_succ_right, ih]
      exact fixed_point_reached gen score B hB (State.mk t0 [])

/-- Why the log is needed: an ungated self-edit whose delta reads the slot it writes
    can merge two different tables, so no log-free inverse exists. -/
theorem logfree_not_injective :
    exists (gen : Table 1 -> Edit 1) (a b : Table 1),
      Not (a = b) /\ flip a (gen a) = flip b (gen b) := by
  refine Exists.intro (fun t => Prod.mk 0 (t 0)) (Exists.intro (fun _ => 1) (Exists.intro (fun _ => 2) ?_))
  refine And.intro ?_ ?_
  . intro h; have := congrFun h 0; exact absurd this (by decide)
  . funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi; rfl

end Item465
#print axioms Item465.quine_crystal
#print axioms Item465.logfree_not_injective
