/-
Item 464: exact echo states over Z/65521 (Fin 65521).
The reservoir is any triangular nonlinear cascade
   x'(0)   = inj u
   x'(i+1) = mix i x        where mix i reads only x(0..i) and is injective in x(i).
Results: forgetting in exactly d steps, contraction by one coordinate per step, separation
of all p^d input windows, exact/eps readout for fading-memory targets, log reversibility,
and a no-go: without the log, reversibility and forgetting exclude each other.
-/
namespace Item464

abbrev p : Nat := 65521
abbrev F := Fin p
abbrev Vec := Nat -> F            -- only coordinates below the width d matter

/-- agreement on the first k coordinates -/
def Agree (k : Nat) (x y : Vec) : Prop := forall i, i < k -> x i = y i

structure Reservoir where
  inj : F -> F
  inj_inj : forall u v, inj u = inj v -> u = v
  mix : Nat -> Vec -> F
  local_ : forall i x y, Agree (i+1) x y -> mix i x = mix i y
  cancel : forall i x y, Agree i x y -> mix i x = mix i y -> x i = y i

def Reservoir.step (R : Reservoir) (x : Vec) (u : F) : Vec
  | 0 => R.inj u
  | i+1 => R.mix i x

def Reservoir.run (R : Reservoir) (x : Vec) : List F -> Vec
  | [] => x
  | u :: us => R.run (R.step x u) us

/-- Contraction: agreement grows by one coordinate per step under a common input.
    In the ultrametric dist = 2^(-agreement) this is a contraction by exactly 1/2. -/
theorem contract (R : Reservoir) (k : Nat) (x y : Vec) (u : F) (h : Agree k x y) :
    Agree (k+1) (R.step x u) (R.step y u) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact R.local_ i x y (fun j hj => h j (by omega))

theorem contract_run (R : Reservoir) : forall (us : List F) (k : Nat) (x y : Vec), Agree k x y ->
    Agree (k + us.length) (R.run x us) (R.run y us)
  | [], k, x, y, h => h
  | u :: us, k, x, y, h => by
    have := contract_run R us (k+1) _ _ (contract R k x y u h)
    rw [List.length_cons]
    have e : k + (us.length + 1) = k + 1 + us.length := by omega
    rw [e]; exact this

/-- Exact echo state: after d inputs the width-d state does not depend on where it started. -/
theorem echo_state (R : Reservoir) (d : Nat) (us : List F) (hd : us.length = d) (x y : Vec) :
    Agree d (R.run x us) (R.run y us) := by
  have := contract_run R us 0 x y (fun i hi => absurd hi (Nat.not_lt_zero i))
  rw [Nat.zero_add, hd] at this; exact this

/-- One step back: equal images force equal inputs and equal prefixes. -/
theorem step_cancel (R : Reservoir) (k : Nat) (x y : Vec) (u v : F)
    (h : Agree (k+1) (R.step x u) (R.step y v)) : u = v /\ Agree k x y := by
  refine And.intro (R.inj_inj u v (h 0 (by omega))) ?_
  have key : forall j, j <= k -> Agree j x y := by
    intro j
    induction j with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ j ih =>
      intro hj i hi
      have a := ih (by omega)
      by_cases e : i = j
      . subst e; exact R.cancel i x y a (h (i+1) (by omega))
      . exact a i (by omega)
  exact key k (Nat.le_refl k)

/-- Separation: windows of length d are recovered from the width-d state, whatever the start. -/
theorem separation (R : Reservoir) : forall (us vs : List F) (x y : Vec), us.length = vs.length ->
    forall k, Agree (k + us.length) (R.run x us) (R.run y vs) -> us = vs /\ Agree k x y
  | [], [], x, y, _, k, h => And.intro rfl h
  | u :: us, v :: vs, x, y, hl, k, h => by
    have hl' : us.length = vs.length := by simpa using hl
    have e : k + (u :: us).length = k + 1 + us.length := by rw [List.length_cons]; omega
    rw [e] at h
    have .intro h1 h2 := separation R us vs _ _ hl' (k+1) h
    have .intro h3 h4 := step_cancel R k x y u v h2
    exact And.intro (by rw [h1, h3]) h4
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- Universal approximation on a finite alphabet. H is any target on input histories (newest
    input last). If inputs older than d steps move H by at most eps, one fixed readout of the
    width-d state is within eps of H on every history of length at least d. eps = 0 is exact. -/
theorem universal_readout (R : Reservoir) (d : Nat) (x0 : Vec) (H : List F -> Int) (eps : Int)
    (fade : forall a b w, w.length = d -> H (a ++ w) - H (b ++ w) <= eps) :
    exists readout : Vec -> Int, forall (a w : List F), w.length = d ->
      readout (R.run x0 (a ++ w)) - H (a ++ w) <= eps /\
      H (a ++ w) - readout (R.run x0 (a ++ w)) <= eps := by
  classical
  let good (s : Vec) (w : List F) : Prop := w.length = d /\ Agree d s (R.run x0 w)
  refine Exists.intro (fun s => if h : exists w, good s w then H (Classical.choose h) else 0) ?_
  intro a w hw
  have run_app : forall (a : List F) (x : Vec), R.run x (a ++ w) = R.run (R.run x a) w := by
    intro a
    induction a with
    | nil => intro x; rfl
    | cons u a ih => intro x; exact ih (R.step x u)
  have hex : exists w', good (R.run x0 (a ++ w)) w' :=
    Exists.intro w (And.intro hw (by rw [run_app]; exact echo_state R d w hw _ _))
  have hs := Classical.choose_spec hex
  have hww : Classical.choose hex = w := by
    have h1 : Agree d (R.run (R.run x0 a) w) (R.run x0 (Classical.choose hex)) := by
      rw [<- run_app]; exact hs.2
    have := separation R w (Classical.choose hex) (R.run x0 a) x0 (by rw [hw, hs.1]) 0
      (by rw [Nat.zero_add, hw]; exact h1)
    exact this.1.symm
  have f1 := fade [] a w hw
  have f2 := fade a [] w hw
  simp only [dite_eq_left hex, hww]
  simp only [List.nil_append] at f1 f2
  exact And.intro f1 f2

/-- Log reversibility: keep the state that a step overwrites and the step has an exact inverse. -/
def stepLog (R : Reservoir) (s : Prod Vec (List Vec)) (u : F) : Prod Vec (List Vec) :=
  Prod.mk (R.step s.1 u) (s.1 :: s.2)
def undoLog (s : Prod Vec (List Vec)) : Prod Vec (List Vec) :=
  match s.2 with
  | [] => s
  | x :: l => Prod.mk x l
theorem undo_stepLog (R : Reservoir) (s : Prod Vec (List Vec)) (u : F) : undoLog (stepLog R s u) = s := rfl

/-- The log needs one field element per step, not a whole state: the evicted last coordinate.
    Everything else is recovered from the new state, by step_cancel. -/
theorem log_one_word (R : Reservoir) (d : Nat) (x y : Vec) (u v : F)
    (h : Agree (d+1) (R.step x u) (R.step y v)) (hlast : x d = y d) : u = v /\ Agree (d+1) x y := by
  have .intro h1 h2 := step_cancel R d x y u v h
  refine And.intro h1 ?_
  intro i hi
  by_cases e : i = d
  . rw [e]; exact hlast
  . exact h2 i (by omega)

/-- No-go: if every input acts injectively on the states, two different states never meet, so
    the bare state cannot be both reversible and forgetful. -/
theorem no_reversible_forgetting {S U : Type} (f : S -> U -> S)
    (hinj : forall u a b, f a u = f b u -> a = b) :
    forall (us : List U) (a b : S), Not (a = b) -> Not (us.foldl f a = us.foldl f b)
  | [], _, _, h => h
  | u :: us, a, b, h => no_reversible_forgetting f hinj us _ _ (fun e => h (hinj u a b e))

theorem fcancel {a b c : F} (h : a + c = b + c) : a = b := by
  have h1 := congrArg Fin.val h
  simp only [Fin.val_add] at h1
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold p at *
  apply Fin.ext; omega

/-- The concrete sparse cascade used in the C crystal: x'(i+1) = x(i) + x(i-1)^2 + i. -/
def crystal : Reservoir where
  inj u := u
  inj_inj _ _ h := h
  mix i x := x i + (if i = 0 then 0 else x (i-1) * x (i-1)) + Fin.ofNat p i
  local_ i x y h := by
    have h1 := h i (by omega)
    by_cases e : i = 0
    . simp [e] at h1; simp [e, h1]
    . have h2 := h (i-1) (by omega)
      simp [h1, h2]
  cancel i x y h he := by
    by_cases e : i = 0
    . simp only [ite_eq_left e] at he
      exact fcancel (fcancel he)
    . have h2 := h (i-1) (by omega)
      simp only [ite_eq_right e, h2] at he
      exact fcancel (fcancel he)

end Item464
#print axioms Item464.echo_state
#print axioms Item464.separation
#print axioms Item464.universal_readout
#print axioms Item464.log_one_word
#print axioms Item464.no_reversible_forgetting
#print axioms Item464.crystal
