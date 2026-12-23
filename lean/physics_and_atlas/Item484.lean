/-
Item 484: e-graph soundness, completeness at saturation, and optimal extraction,
for 32-bit integer expression kernels. Pure Lean core.
-/
namespace Item484

abbrev W := BitVec 32

inductive Op where
  | add | sub | mul | and | or | xor | shl
  deriving DecidableEq, Repr

def Op.eval : Op -> W -> W -> W
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b

inductive Term where
  | var (n : Nat)
  | con (c : W)
  | bin (o : Op) (a b : Term)

def Term.eval (env : Nat -> W) : Term -> W
  | .var n => env n
  | .con c => c
  | .bin o a b => o.eval (a.eval env) (b.eval env)

/-- Patterns: three pattern variables are enough for the rule sets used here. -/
inductive Pat where
  | pvar (i : Fin 3)
  | con (c : W)
  | bin (o : Op) (a b : Pat)
  deriving Repr

def Pat.eval (rho : Fin 3 -> W) : Pat -> W
  | .pvar i => rho i
  | .con c => c
  | .bin o a b => o.eval (a.eval rho) (b.eval rho)

def Pat.subst (s : Fin 3 -> Term) : Pat -> Term
  | .pvar i => s i
  | .con c => .con c
  | .bin o a b => .bin o (a.subst s) (b.subst s)

def Pat.has (i : Fin 3) : Pat -> Bool
  | .pvar j => i == j
  | .con _ => false
  | .bin _ a b => a.has i || b.has i

inductive Node where
  | var (n : Nat)
  | con (c : W)
  | bin (o : Op) (a b : Nat)
  deriving DecidableEq, Repr

abbrev Graph := List (Prod Node Nat)

/-- term t is represented in class c -/
inductive Rep (G : Graph) : Term -> Nat -> Prop where
  | var {n c} : List.Mem (Prod.mk (.var n) c) G -> Rep G (.var n) c
  | con {w c} : List.Mem (Prod.mk (.con w) c) G -> Rep G (.con w) c
  | bin {o a b ca cb c} : Rep G a ca -> Rep G b cb -> List.Mem (Prod.mk (.bin o ca cb) c) G ->
      Rep G (.bin o a b) c

/-- pattern p matches class c when variable i is bound to class k i -/
inductive PRep (G : Graph) (k : Fin 3 -> Nat) : Pat -> Nat -> Prop where
  | pvar {i} : PRep G k (.pvar i) (k i)
  | con {w c} : List.Mem (Prod.mk (.con w) c) G -> PRep G k (.con w) c
  | bin {o a b ca cb c} : PRep G k a ca -> PRep G k b cb -> List.Mem (Prod.mk (.bin o ca cb) c) G ->
      PRep G k (.bin o a b) c

def Node.eval (env : Nat -> W) (val : Nat -> W) : Node -> W
  | .var n => env n
  | .con c => c
  | .bin o a b => o.eval (val a) (val b)

/-- every class has one value and all its nodes compute it -/
def Consistent (env : Nat -> W) (val : Nat -> W) (G : Graph) : Prop :=
  forall n c, List.Mem (Prod.mk n c) G -> n.eval env val = val c

theorem rep_sound {env val G t c} (h : Consistent env val G) (r : Rep G t c) : t.eval env = val c := by
  induction r with
  | var m => exact h _ _ m
  | con m => exact h _ _ m
  | bin _ _ m iha ihb => simp only [Term.eval, iha, ihb]; exact h _ _ m

theorem prep_sound {env val G k p c} (h : Consistent env val G) (r : PRep G k p c) :
    p.eval (fun i => val (k i)) = val c := by
  induction r with
  | pvar => rfl
  | con m => exact h _ _ m
  | bin _ _ m iha ihb => simp only [Pat.eval, iha, ihb]; exact h _ _ m

structure Rule where
  l : Pat
  r : Pat

def Rule.Sound (q : Rule) : Prop := forall rho, q.l.eval rho = q.r.eval rho

def rn (a b c : Nat) : Nat := if c = b then a else c
def Node.rename (a b : Nat) : Node -> Node
  | .bin o x y => .bin o (rn a b x) (rn a b y)
  | n => n
def merge (a b : Nat) (G : Graph) : Graph := G.map (fun e => Prod.mk (e.1.rename a b) (rn a b e.2))

def Node.uses (k : Nat) : Node -> Bool
  | .bin _ x y => x == k || y == k
  | _ => false
def Fresh (k : Nat) (G : Graph) : Prop := forall n c, List.Mem (Prod.mk n c) G -> n.uses k = false /\ Not (c = k)

/-- The moves of a saturation engine: add a node in a fresh class, merge two classes because a
    rule matches both sides, merge two classes because they hold the same node (congruence). -/
inductive Step (rules : List Rule) : Graph -> Graph -> Prop where
  | add {G n k} : Fresh k G -> n.uses k = false -> Step rules G (Prod.mk n k :: G)
  | rule {G q k c d} : List.Mem q rules -> PRep G k q.l c -> PRep G k q.r d -> Step rules G (merge c d G)
  | cong {G n c d} : List.Mem (Prod.mk n c) G -> List.Mem (Prod.mk n d) G -> Step rules G (merge c d G)

inductive Reach (rules : List Rule) : Graph -> Prop where
  | nil : Reach rules []
  | step {G H} : Reach rules G -> Step rules G H -> Reach rules H

theorem merge_consistent {env val G a b} (h : Consistent env val G) (e : val a = val b) :
    Consistent env val (merge a b G) := by
  intro n c hm
  have .intro (Prod.mk n0 c0) (.intro h1 h2) := List.mem_map.mp hm
  have vr : forall x, val (rn a b x) = val x := by
    intro x; unfold rn; split
    . rename_i hx; rw [hx, e]
    . rfl
  have h3 := h n0 c0 h1
  cases h2
  rw [vr, <- h3]
  cases n0 with
  | var _ => rfl
  | con _ => rfl
  | bin o x y => simp only [Node.rename, Node.eval, vr]

theorem step_consistent {rules G H} (hs : forall q, List.Mem q rules -> q.Sound) (env : Nat -> W)
    (st : Step rules G H) (h : exists val, Consistent env val G) : exists val, Consistent env val H := by
  have .intro val hv := h
  cases st with
  | @add n k hf hu =>
    let val' := fun c => if c = k then n.eval env val else val c
    refine Exists.intro val' ?_
    have ev : forall m : Node, m.uses k = false -> m.eval env val' = m.eval env val := by
      intro m hm
      cases m with
      | var _ => rfl
      | con _ => rfl
      | bin o x y =>
        simp [Node.uses] at hm
        simp [Node.eval, val', hm]
    intro m c hm
    cases hm with
    | head => rw [ev n hu]; simp [val']
    | tail _ hm =>
      have .intro u ne := hf m c hm
      rw [ev m u, hv m c hm]; simp [val', ne]
  | rule hq hl hr =>
    refine Exists.intro val (merge_consistent hv ?_)
    rw [<- prep_sound hv hl, <- prep_sound hv hr]; exact hs _ hq _
  | cong h1 h2 => exact Exists.intro val (merge_consistent hv (by rw [<- hv _ _ h1, <- hv _ _ h2]))

theorem reach_consistent {rules G} (hs : forall q, List.Mem q rules -> q.Sound) (env : Nat -> W)
    (hr : Reach rules G) : exists val, Consistent env val G := by
  induction hr with
  | nil => exact Exists.intro (fun _ => 0) (fun _ _ hm => by cases hm)
  | step _ st ih => exact step_consistent hs env st ih

/-- Soundness: whatever a saturation engine does with sound rules, terms in one class are equal
    as 32-bit functions. -/
theorem egraph_sound {rules G} (hs : forall q, List.Mem q rules -> q.Sound) (hr : Reach rules G)
    {t u c} (ht : Rep G t c) (hu : Rep G u c) : forall env, t.eval env = u.eval env := by
  intro env
  have .intro val hv := reach_consistent hs env hr
  rw [rep_sound hv ht, rep_sound hv hu]

/-- one rewrite anywhere in a term -/
inductive Rw (rules : List Rule) : Term -> Term -> Prop where
  | root {q s} : List.Mem q rules -> Rw rules (q.l.subst s) (q.r.subst s)
  | left {o a a' b} : Rw rules a a' -> Rw rules (.bin o a b) (.bin o a' b)
  | right {o a b b'} : Rw rules b b' -> Rw rules (.bin o a b) (.bin o a b')

inductive Rws (rules : List Rule) : Term -> Term -> Prop where
  | refl {t} : Rws rules t t
  | tail {t u v} : Rws rules t u -> Rw rules u v -> Rws rules t v

/-- congruence closed: one node, one class -/
def Functional (G : Graph) : Prop :=
  forall n c d, List.Mem (Prod.mk n c) G -> List.Mem (Prod.mk n d) G -> c = d

theorem rep_unique {G} (hf : Functional G) {t c d} (h1 : Rep G t c) (h2 : Rep G t d) : c = d := by
  induction h1 generalizing d with
  | var m => cases h2 with | var m2 => exact hf _ _ _ m m2
  | con m => cases h2 with | con m2 => exact hf _ _ _ m m2
  | bin _ _ m iha ihb =>
    cases h2 with
    | bin a2 b2 m2 => cases iha a2; cases ihb b2; exact hf _ _ _ m m2

/-- classes are numbered below m, and every match of a left side is matched by the right side -/
structure Saturated (m : Nat) (rules : List Rule) (G : Graph) : Prop where
  pos : 0 < m
  range : forall n c, List.Mem (Prod.mk n c) G -> c < m
  sat : forall q, List.Mem q rules -> forall k, (forall i, k i < m) -> forall c,
    PRep G k q.l c -> PRep G k q.r c
  vars : forall q, List.Mem q rules -> forall i, q.r.has i = true -> q.l.has i = true

theorem rep_range {m rules G t c} (h : Saturated m rules G) (r : Rep G t c) : c < m := by
  cases r with
  | var x => exact h.range _ _ x
  | con x => exact h.range _ _ x
  | bin _ _ x => exact h.range _ _ x

theorem match_of_rep {G} {s : Fin 3 -> Term} {k : Fin 3 -> Nat}
    (hk : forall i c, Rep G (s i) c -> c = k i) :
    forall {p : Pat} {c : Nat}, Rep G (p.subst s) c ->
      PRep G k p c /\ (forall i, p.has i = true -> Rep G (s i) (k i))
  | .pvar i, c, r => by
    have e := hk i c r
    subst e
    refine And.intro PRep.pvar ?_
    intro j hj
    have : j = i := by simpa [Pat.has] using hj
    subst this; exact r
  | .con w, c, r => by
    cases r with
    | con m => exact And.intro (PRep.con m) (fun i hi => by simp [Pat.has] at hi)
  | .bin o a b, c, r => by
    cases r with
    | bin ra rb m =>
      have .intro a1 a2 := match_of_rep hk ra
      have .intro b1 b2 := match_of_rep hk rb
      refine And.intro (PRep.bin a1 b1 m) ?_
      intro i hi
      simp [Pat.has] at hi
      cases hi with
      | inl h => exact a2 i h
      | inr h => exact b2 i h

theorem rep_of_match {G} {s : Fin 3 -> Term} {k : Fin 3 -> Nat} :
    forall {p : Pat} {c : Nat}, PRep G k p c -> (forall i, p.has i = true -> Rep G (s i) (k i)) ->
      Rep G (p.subst s) c
  | .pvar i, _, .pvar, h => h i (by simp [Pat.has])
  | .con _, _, .con m, _ => Rep.con m
  | .bin _ a b, _, .bin ra rb m, h =>
    Rep.bin (rep_of_match ra (fun i hi => h i (by simp [Pat.has, hi])))
      (rep_of_match rb (fun i hi => h i (by simp [Pat.has, hi]))) m

theorem rep_rw {m rules G} (hf : Functional G) (hs : Saturated m rules G) {t u : Term}
    (h : Rw rules t u) : forall {c}, Rep G t c -> Rep G u c := by
  induction h with
  | @root q s hq =>
    intro c r
    classical
    let k : Fin 3 -> Nat := fun i => if h : exists d, Rep G (s i) d then Classical.choose h else 0
    have hk : forall i d, Rep G (s i) d -> d = k i := by
      intro i d hd
      have hx : exists d, Rep G (s i) d := Exists.intro d hd
      have e : k i = Classical.choose hx := by simp only [k, dite_eq_left hx]
      rw [e]; exact rep_unique hf hd (Classical.choose_spec hx)
    have kr : forall i, k i < m := by
      intro i
      by_cases hx : exists d, Rep G (s i) d
      . have e : k i = Classical.choose hx := by simp only [k, dite_eq_left hx]
        rw [e]; exact rep_range hs (Classical.choose_spec hx)
      . have e : k i = 0 := by simp only [k, dite_eq_right hx]
        rw [e]; exact hs.pos
    have .intro h1 h2 := match_of_rep hk r
    exact rep_of_match (hs.sat q hq k kr c h1) (fun i hi => h2 i (hs.vars q hq i hi))
  | left _ ih => intro c r; cases r with | bin ra rb m => exact Rep.bin (ih ra) rb m
  | right _ ih => intro c r; cases r with | bin ra rb m => exact Rep.bin ra (ih rb) m

/-- Completeness at saturation: every term reachable by rewriting stays in the class. -/
theorem saturation_complete {m rules G} (hf : Functional G) (hs : Saturated m rules G) {t u c}
    (h : Rws rules t u) (r : Rep G t c) : Rep G u c := by
  induction h with
  | refl => exact r
  | tail _ st ih => exact rep_rw hf hs st ih

/-- additive cost model -/
structure Cost where
  var : Nat
  con : Nat
  op : Op -> Nat
def Term.cost (k : Cost) : Term -> Nat
  | .var _ => k.var
  | .con _ => k.con
  | .bin o a b => k.op o + a.cost k + b.cost k
def Node.cost (k : Cost) (lb : Nat -> Nat) : Node -> Nat
  | .var _ => k.var
  | .con _ => k.con
  | .bin o a b => k.op o + lb a + lb b

/-- lb is a feasible potential: no node is cheaper than the bound of its class -/
def Feasible (k : Cost) (lb : Nat -> Nat) (G : Graph) : Prop :=
  forall n c, List.Mem (Prod.mk n c) G -> lb c <= n.cost k lb

theorem lb_le_cost {k lb G t c} (h : Feasible k lb G) (r : Rep G t c) : lb c <= t.cost k := by
  induction r with
  | var m => exact h _ _ m
  | con m => exact h _ _ m
  | bin _ _ m iha ihb => have := h _ _ m; simp only [Term.cost, Node.cost] at *; omega

/-- Superoptimization certificate: best is equal to t0 as a function, and no term reachable
    from t0 with these rules is cheaper. -/
theorem superopt {m rules G k lb t0 best c} (hsound : forall q, List.Mem q rules -> q.Sound)
    (hr : Reach rules G) (hf : Functional G) (hs : Saturated m rules G) (hl : Feasible k lb G)
    (h0 : Rep G t0 c) (hb : Rep G best c) (hc : best.cost k = lb c) :
    (forall env, t0.eval env = best.eval env) /\ (forall u, Rws rules t0 u -> best.cost k <= u.cost k) :=
  And.intro (egraph_sound hsound hr h0 hb)
    (fun _ hu => by rw [hc]; exact lb_le_cost hl (saturation_complete hf hs hu h0))

/- ---------------------------------------------------------------------------------------
   Executable checker. The C crystal writes a trace; the kernel replays it here.
   --------------------------------------------------------------------------------------- -/

def find (n : Node) : Graph -> Option Nat
  | [] => none
  | e :: G => if e.1 = n then some e.2 else find n G

theorem find_mem {n c} : forall {G : Graph}, find n G = some c -> List.Mem (Prod.mk n c) G
  | [], h => by cases h
  | (Prod.mk m d) :: G, h => by
    unfold find at h
    by_cases e : m = n
    . rw [ite_eq_left e] at h; cases h; subst e; exact List.Mem.head _
    . rw [ite_eq_right e] at h; exact List.Mem.tail _ (find_mem h)

def pcls (G : Graph) (k : Fin 3 -> Nat) : Pat -> Option Nat
  | .pvar i => some (k i)
  | .con w => find (.con w) G
  | .bin o a b =>
    match pcls G k a with
    | none => none
    | some x => match pcls G k b with
      | none => none
      | some y => find (.bin o x y) G

theorem pcls_sound {G k} : forall {p c}, pcls G k p = some c -> PRep G k p c
  | .pvar i, c, h => by cases h; exact PRep.pvar
  | .con w, c, h => PRep.con (find_mem h)
  | .bin o a b, c, h => by
    unfold pcls at h
    split at h
    . cases h
    . rename_i x hx
      split at h
      . cases h
      . rename_i y hy
        exact PRep.bin (pcls_sound hx) (pcls_sound hy) (find_mem h)

def tcls (G : Graph) : Term -> Option Nat
  | .var n => find (.var n) G
  | .con w => find (.con w) G
  | .bin o a b =>
    match tcls G a with
    | none => none
    | some x => match tcls G b with
      | none => none
      | some y => find (.bin o x y) G

theorem tcls_sound {G} : forall {t c}, tcls G t = some c -> Rep G t c
  | .var i, c, h => Rep.var (find_mem h)
  | .con w, c, h => Rep.con (find_mem h)
  | .bin o a b, c, h => by
    unfold tcls at h
    split at h
    . cases h
    . rename_i x hx
      split at h
      . cases h
      . rename_i y hy
        exact Rep.bin (tcls_sound hx) (tcls_sound hy) (find_mem h)

def k3 (x y z : Nat) : Fin 3 -> Nat
  | 0 => x
  | 1 => y
  | 2 => z

inductive Cmd where
  | add (n : Node) (k : Nat)
  | rule (q x y z : Nat)
  | cong (n : Node) (c d : Nat)

def freshB (k : Nat) (G : Graph) : Bool := G.all (fun e => !(e.1.uses k) && !(e.2 == k))

/-- replay one command; none if a side condition fails -/
def exec (rules : List Rule) (G : Graph) : Cmd -> Option Graph
  | .add n k => if freshB k G && !(n.uses k) then some (Prod.mk n k :: G) else none
  | .rule q x y z =>
    match rules[q]? with
    | none => none
    | some r => match pcls G (k3 x y z) r.l with
      | none => none
      | some c => match pcls G (k3 x y z) r.r with
        | none => none
        | some d => some (merge c d G)
  | .cong n c d => if G.contains (Prod.mk n c) && G.contains (Prod.mk n d) then some (merge c d G) else none

theorem exec_step {rules G H cmd} (h : exec rules G cmd = some H) : Step rules G H := by
  cases cmd with
  | add n k =>
    dsimp only [exec] at h
    split at h
    . rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      refine Step.add ?_ hc.2
      intro m c hm
      have := (List.all_eq_true.mp hc.1) _ hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at this
      exact this
    . cases h
  | rule q x y z =>
    dsimp only [exec] at h
    split at h
    . cases h
    . rename_i r hr
      split at h
      . cases h
      . rename_i c hc
        split at h
        . cases h
        . rename_i d hd
          cases h
          exact Step.rule (List.mem_of_getElem? hr) (pcls_sound hc) (pcls_sound hd)
  | cong n c d =>
    dsimp only [exec] at h
    split at h
    . rename_i hc
      cases h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      exact Step.cong hc.1 hc.2
    . cases h

def replay (rules : List Rule) : Graph -> List Cmd -> Option Graph
  | G, [] => some G
  | G, c :: cs => match exec rules G c with
    | none => none
    | some H => replay rules H cs

theorem replay_reach {rules} : forall {cs G H}, Reach rules G -> replay rules G cs = some H -> Reach rules H
  | [], _, _, hg, h => by cases h; exact hg
  | c :: cs, G, H, hg, h => by
    unfold replay at h
    split at h
    . cases h
    . rename_i J hJ; exact replay_reach (Reach.step hg (exec_step hJ)) h

def funB (G : Graph) : Bool := G.all (fun e => find e.1 G == some e.2)
theorem funB_sound {G} (h : funB G = true) : Functional G := by
  intro n c d h1 h2
  have a := (List.all_eq_true.mp h) _ h1
  have b := (List.all_eq_true.mp h) _ h2
  simp only [beq_iff_eq] at a b
  rw [a] at b; cases b; rfl

theorem find_complete {G n c} (h : funB G = true) (hm : List.Mem (Prod.mk n c) G) : find n G = some c := by
  have a := (List.all_eq_true.mp h) _ hm
  simpa only [beq_iff_eq] using a

theorem pcls_complete {G k p c} (h : funB G = true) (r : PRep G k p c) : pcls G k p = some c := by
  induction r with
  | pvar => rfl
  | con m => exact find_complete h m
  | bin _ _ m iha ihb => simp only [pcls, iha, ihb]; exact find_complete h m

def ruleB (m : Nat) (G : Graph) (q : Rule) : Bool :=
  (List.range m).all (fun x => (List.range m).all (fun y => (List.range m).all (fun z =>
    match pcls G (k3 x y z) q.l with
    | none => true
    | some c => pcls G (k3 x y z) q.r == some c)))
def varsB (q : Rule) : Bool :=
  (!(q.r.has 0) || q.l.has 0) && (!(q.r.has 1) || q.l.has 1) && (!(q.r.has 2) || q.l.has 2)
def satB (m : Nat) (rules : List Rule) (G : Graph) : Bool :=
  decide (0 < m) && G.all (fun e => decide (e.2 < m)) && rules.all (fun q => ruleB m G q && varsB q)

theorem satB_sound {m rules G} (hf : funB G = true) (h : satB m rules G = true) : Saturated m rules G := by
  unfold satB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have .intro (.intro h1 h2) h3 := h
  refine { pos := h1, range := ?_, sat := ?_, vars := ?_ }
  . intro n c hm; have := (List.all_eq_true.mp h2) _ hm; simpa using this
  . intro q hq k hk c hp
    have a := (List.all_eq_true.mp h3) _ hq
    simp only [Bool.and_eq_true] at a
    have b := a.1
    unfold ruleB at b
    have b1 := (List.all_eq_true.mp b) (k 0) (List.mem_range.mpr (hk 0))
    have b2 := (List.all_eq_true.mp b1) (k 1) (List.mem_range.mpr (hk 1))
    have b3 := (List.all_eq_true.mp b2) (k 2) (List.mem_range.mpr (hk 2))
    have ek : k3 (k 0) (k 1) (k 2) = k := by
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
    rw [ek, pcls_complete hf hp] at b3
    simp only [beq_iff_eq] at b3
    exact pcls_sound b3
  . intro q hq i hi
    have a := (List.all_eq_true.mp h3) _ hq
    simp only [Bool.and_eq_true] at a
    have b := a.2
    unfold varsB at b
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at b
    have .intro (.intro b0 b1) b2 := b
    match i, hi with
    | 0, hi => cases b0 with
      | inl e => rw [e] at hi; cases hi
      | inr e => exact e
    | 1, hi => cases b1 with
      | inl e => rw [e] at hi; cases hi
      | inr e => exact e
    | 2, hi => cases b2 with
      | inl e => rw [e] at hi; cases hi
      | inr e => exact e

/-- One Boolean check for a whole certificate. -/
def certB (rules : List Rule) (k : Cost) (tr : List Cmd) (m : Nat) (lb : List Nat) (t0 best : Term) : Bool :=
  match replay rules [] tr with
  | none => false
  | some G => match tcls G t0, tcls G best with
    | some c, some d =>
      funB G && satB m rules G && G.all (fun e => decide (lb.getD e.2 0 <= e.1.cost k (fun i => lb.getD i 0)))
        && c == d && best.cost k == lb.getD c 0
    | _, _ => false

theorem certB_sound {rules k tr m lb t0 best} (hs : forall q, List.Mem q rules -> q.Sound)
    (h : certB rules k tr m lb t0 best = true) :
    (forall env, t0.eval env = best.eval env) /\ (forall u, Rws rules t0 u -> best.cost k <= u.cost k) := by
  unfold certB at h
  split at h
  . cases h
  . rename_i G hG
    split at h
    . rename_i c d hc hd
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have .intro (.intro (.intro (.intro h1 h2) h3) h4) h5 := h
      subst h4
      refine superopt (lb := fun i => lb.getD i 0) hs (replay_reach Reach.nil hG) (funB_sound h1)
        (satB_sound h1 h2) ?_ (tcls_sound hc) (tcls_sound hd) h5
      intro n e hm
      have := (List.all_eq_true.mp h3) _ hm
      simpa using this
    . cases h

/- rule library, each rule proved for all 2^32 values of each variable -/
abbrev pX : Pat := .pvar 0
abbrev pY : Pat := .pvar 1
abbrev pZ : Pat := .pvar 2
abbrev P (o : Op) (a b : Pat) : Pat := .bin o a b

theorem nat_carry (a b : Nat) : (a &&& b) + (a ||| b) = a + b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases h0 : b = 0
    . subst h0; simp
    . have h := ih (b / 2) (by omega) (a / 2)
      rw [<- Nat.and_div_two, <- Nat.or_div_two] at h
      have m1 := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
      have m2 := Nat.or_mod_two_pow (a := a) (b := b) (n := 1)
      rw [show 2 ^ 1 = 2 from rfl] at m1 m2
      have ha := Nat.mod_two_eq_zero_or_one a
      have hb := Nat.mod_two_eq_zero_or_one b
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at m1 m2
      . have m1 : (a &&& b) % 2 = 0 := m1
        have m2 : (a ||| b) % 2 = 0 := m2
        omega
      . have m1 : (a &&& b) % 2 = 0 := m1
        have m2 : (a ||| b) % 2 = 1 := m2
        omega
      . have m1 : (a &&& b) % 2 = 0 := m1
        have m2 : (a ||| b) % 2 = 1 := m2
        omega
      . have m1 : (a &&& b) % 2 = 1 := m1
        have m2 : (a ||| b) % 2 = 1 := m2
        omega

theorem nat_csa (a b : Nat) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases h0 : b = 0
    . subst h0; simp
    . have h := ih (b / 2) (by omega) (a / 2)
      rw [<- Nat.and_div_two, <- Nat.xor_div_two] at h
      have m1 := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
      have m2 := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
      rw [show 2 ^ 1 = 2 from rfl] at m1 m2
      have ha := Nat.mod_two_eq_zero_or_one a
      have hb := Nat.mod_two_eq_zero_or_one b
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at m1 m2
      . have m1 : (a &&& b) % 2 = 0 := m1
        have m2 : (a ^^^ b) % 2 = 0 := m2
        omega
      . have m1 : (a &&& b) % 2 = 0 := m1
        have m2 : (a ^^^ b) % 2 = 1 := m2
        omega
      . have m1 : (a &&& b) % 2 = 0 := m1
        have m2 : (a ^^^ b) % 2 = 1 := m2
        omega
      . have m1 : (a &&& b) % 2 = 1 := m1
        have m2 : (a ^^^ b) % 2 = 0 := m2
        omega

def rAddComm : Rule := Rule.mk (P .add pX pY) (P .add pY pX)
def rAndComm : Rule := Rule.mk (P .and pX pY) (P .and pY pX)
def rOrComm : Rule := Rule.mk (P .or pX pY) (P .or pY pX)
def rXorComm : Rule := Rule.mk (P .xor pX pY) (P .xor pY pX)
/-- (x and y) + (x or y) = x + y -/
def rCarry : Rule := Rule.mk (P .add (P .and pX pY) (P .or pX pY)) (P .add pX pY)
/-- (x xor y) + ((x and y) << 1) = x + y -/
def rCsa : Rule := Rule.mk (P .add (P .xor pX pY) (P .shl (P .and pX pY) (.con 1))) (P .add pX pY)
/-- SHA-2 Ch: (x and y) xor ((x xor -1) and z) = ((y xor z) and x) xor z -/
def rCh : Rule := Rule.mk (P .xor (P .and pX pY) (P .and (P .xor pX (.con 0xffffffff)) pZ))
  (P .xor (P .and (P .xor pY pZ) pX) pZ)
/-- SHA-2 Maj: (x and y) or (z and (x or y)) replaces ((x and y) xor (x and z)) xor (y and z) -/
def rMaj : Rule := Rule.mk (P .xor (P .xor (P .and pX pY) (P .and pX pZ)) (P .and pY pZ))
  (P .or (P .and pX pY) (P .and pZ (P .or pX pY)))

theorem sAddComm : rAddComm.Sound := fun _ => BitVec.add_comm _ _
theorem sAndComm : rAndComm.Sound := fun _ => BitVec.and_comm _ _
theorem sOrComm : rOrComm.Sound := fun _ => BitVec.or_comm _ _
theorem sXorComm : rXorComm.Sound := fun _ => BitVec.xor_comm _ _
theorem sCarry : rCarry.Sound := by
  intro r
  show (r 0 &&& r 1) + (r 0 ||| r 1) = r 0 + r 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_or, nat_carry]
theorem sCsa : rCsa.Sound := by
  intro r
  show (r 0 ^^^ r 1) + ((r 0 &&& r 1) <<< (1 : BitVec 32)) = r 0 + r 1
  apply BitVec.eq_of_toNat_eq
  have h := nat_csa (r 0).toNat (r 1).toNat
  have e : ((1 : BitVec 32)).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_xor, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, e,
    BitVec.toNat_and, Nat.shiftLeft_eq]
  omega
theorem sCh : rCh.Sound := by
  intro r
  show (r 0 &&& r 1) ^^^ ((r 0 ^^^ 0xffffffff#32) &&& r 2) = ((r 1 ^^^ r 2) &&& r 0) ^^^ r 2
  have e : (0xffffffff#32) = BitVec.allOnes 32 := rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true]
  cases (r 0).getLsbD i <;> cases (r 1).getLsbD i <;> cases (r 2).getLsbD i <;> rfl
theorem sMaj : rMaj.Sound := by
  intro r
  show ((r 0 &&& r 1) ^^^ (r 0 &&& r 2)) ^^^ (r 1 &&& r 2) = (r 0 &&& r 1) ||| (r 2 &&& (r 0 ||| r 1))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases (r 0).getLsbD i <;> cases (r 1).getLsbD i <;> cases (r 2).getLsbD i <;> rfl

/-- the shared rule table; index = rule id in the C crystal -/
def lib : List Rule := [rAddComm, rAndComm, rOrComm, rXorComm, rCarry, rCsa, rCh, rMaj]
theorem lib_sound : forall q, List.Mem q lib -> q.Sound := by
  intro q h
  have h' : q = rAddComm \/ q = rAndComm \/ q = rOrComm \/ q = rXorComm \/ q = rCarry \/ q = rCsa \/
      q = rCh \/ q = rMaj := by
    have : Membership.mem lib q := h
    simpa only [lib, List.mem_cons, List.not_mem_nil, or_false] using this
  rcases h' with h | h | h | h | h | h | h | h <;> subst h
  . exact sAddComm
  . exact sAndComm
  . exact sOrComm
  . exact sXorComm
  . exact sCarry
  . exact sCsa
  . exact sCh
  . exact sMaj

/-- unit cost per operation, leaves free -/
def unitCost : Cost := Cost.mk 0 0 (fun _ => 1)

/- GENERATED CERTIFICATES BELOW -/
def carry_start : Term := (.bin .add (.bin .and (.var 0) (.var 1)) (.bin .or (.var 0) (.var 1)))
def carry_best : Term := (.bin .add (.var 0) (.var 1))
def carry_trace : List Cmd := [
  .add (.var 0) 0,
  .add (.var 1) 1,
  .add (.bin .and 0 1) 2,
  .add (.bin .or 0 1) 3,
  .add (.bin .add 2 3) 4,
  .add (.bin .add 3 2) 5,
  .rule 0 2 3 0,
  .add (.bin .and 1 0) 5,
  .rule 1 0 1 0,
  .add (.bin .or 1 0) 5,
  .rule 2 0 1 0,
  .add (.bin .add 0 1) 5,
  .rule 4 0 1 0,
  .add (.bin .add 1 0) 5,
  .rule 0 0 1 0]
/-- equal for all inputs, and no cheaper term is reachable with the rules in `lib` -/
theorem carry_opt : (forall env, carry_start.eval env = carry_best.eval env) /\
    (forall u, Rws lib carry_start u -> carry_best.cost unitCost <= u.cost unitCost) :=
  certB_sound (tr := carry_trace) (m := 5) (lb := [0, 0, 1, 1, 1]) lib_sound (by decide +kernel)

def csa_start : Term := (.bin .add (.bin .xor (.var 0) (.var 1)) (.bin .shl (.bin .and (.var 0) (.var 1)) (.con 1)))
def csa_best : Term := (.bin .add (.var 0) (.var 1))
def csa_trace : List Cmd := [
  .add (.var 0) 0,
  .add (.var 1) 1,
  .add (.bin .xor 0 1) 2,
  .add (.bin .and 0 1) 3,
  .add (.con 1) 4,
  .add (.bin .shl 3 4) 5,
  .add (.bin .add 2 5) 6,
  .add (.bin .add 5 2) 7,
  .rule 0 2 5 0,
  .add (.bin .and 1 0) 7,
  .rule 1 0 1 0,
  .add (.bin .xor 1 0) 7,
  .rule 3 0 1 0,
  .add (.bin .add 0 1) 7,
  .rule 5 0 1 0,
  .add (.bin .add 1 0) 7,
  .rule 0 0 1 0]
/-- equal for all inputs, and no cheaper term is reachable with the rules in `lib` -/
theorem csa_opt : (forall env, csa_start.eval env = csa_best.eval env) /\
    (forall u, Rws lib csa_start u -> csa_best.cost unitCost <= u.cost unitCost) :=
  certB_sound (tr := csa_trace) (m := 7) (lb := [0, 0, 1, 1, 0, 2, 1]) lib_sound (by decide +kernel)

def sha2_ch_start : Term := (.bin .xor (.bin .and (.var 0) (.var 1)) (.bin .and (.bin .xor (.var 0) (.con 4294967295)) (.var 2)))
def sha2_ch_best : Term := (.bin .xor (.bin .and (.bin .xor (.var 1) (.var 2)) (.var 0)) (.var 2))
def sha2_ch_trace : List Cmd := [
  .add (.var 0) 0,
  .add (.var 1) 1,
  .add (.bin .and 0 1) 2,
  .add (.con 4294967295) 3,
  .add (.bin .xor 0 3) 4,
  .add (.var 2) 5,
  .add (.bin .and 4 5) 6,
  .add (.bin .xor 2 6) 7,
  .add (.bin .and 1 0) 8,
  .rule 1 0 1 0,
  .add (.bin .and 5 4) 8,
  .rule 1 4 5 0,
  .add (.bin .xor 3 0) 8,
  .rule 3 0 3 0,
  .add (.bin .xor 6 2) 8,
  .rule 3 2 6 0,
  .add (.bin .xor 1 5) 8,
  .add (.bin .and 8 0) 9,
  .add (.bin .xor 9 5) 10,
  .rule 6 0 1 5,
  .add (.bin .and 0 8) 10,
  .rule 1 8 0 0,
  .add (.bin .xor 5 1) 10,
  .rule 3 1 5 0,
  .add (.bin .xor 5 9) 10,
  .rule 3 9 5 0]
/-- equal for all inputs, and no cheaper term is reachable with the rules in `lib` -/
theorem sha2_ch_opt : (forall env, sha2_ch_start.eval env = sha2_ch_best.eval env) /\
    (forall u, Rws lib sha2_ch_start u -> sha2_ch_best.cost unitCost <= u.cost unitCost) :=
  certB_sound (tr := sha2_ch_trace) (m := 10) (lb := [0, 0, 1, 0, 1, 0, 2, 3, 1, 2]) lib_sound (by decide +kernel)

def sha2_maj_start : Term := (.bin .xor (.bin .xor (.bin .and (.var 0) (.var 1)) (.bin .and (.var 0) (.var 2))) (.bin .and (.var 1) (.var 2)))
def sha2_maj_best : Term := (.bin .or (.bin .and (.var 0) (.var 1)) (.bin .and (.var 2) (.bin .or (.var 0) (.var 1))))
def sha2_maj_trace : List Cmd := [
  .add (.var 0) 0,
  .add (.var 1) 1,
  .add (.bin .and 0 1) 2,
  .add (.var 2) 3,
  .add (.bin .and 0 3) 4,
  .add (.bin .xor 2 4) 5,
  .add (.bin .and 1 3) 6,
  .add (.bin .xor 5 6) 7,
  .add (.bin .and 1 0) 8,
  .rule 1 0 1 0,
  .add (.bin .and 3 0) 8,
  .rule 1 0 3 0,
  .add (.bin .and 3 1) 8,
  .rule 1 1 3 0,
  .add (.bin .xor 4 2) 8,
  .rule 3 2 4 0,
  .add (.bin .xor 6 5) 8,
  .rule 3 5 6 0,
  .add (.bin .or 0 1) 8,
  .add (.bin .and 3 8) 9,
  .add (.bin .or 2 9) 10,
  .rule 7 0 1 3,
  .add (.bin .and 8 3) 10,
  .rule 1 3 8 0,
  .add (.bin .or 1 0) 10,
  .rule 2 0 1 0,
  .add (.bin .or 9 2) 10,
  .rule 2 2 9 0,
  .add (.bin .or 0 3) 10,
  .add (.bin .and 1 10) 11,
  .add (.bin .or 4 11) 12,
  .rule 7 0 3 1,
  .add (.bin .and 10 1) 12,
  .rule 1 1 10 0,
  .add (.bin .or 3 0) 12,
  .rule 2 0 3 0,
  .add (.bin .or 11 4) 12,
  .rule 2 4 11 0]
/-- equal for all inputs, and no cheaper term is reachable with the rules in `lib` -/
theorem sha2_maj_opt : (forall env, sha2_maj_start.eval env = sha2_maj_best.eval env) /\
    (forall u, Rws lib sha2_maj_start u -> sha2_maj_best.cost unitCost <= u.cost unitCost) :=
  certB_sound (tr := sha2_maj_trace) (m := 12) (lb := [0, 0, 1, 0, 1, 3, 1, 4, 1, 2, 1, 2]) lib_sound (by decide +kernel)

def mixed8_start : Term := (.bin .add (.bin .add (.bin .xor (.var 0) (.var 1)) (.bin .shl (.bin .and (.var 0) (.var 1)) (.con 1))) (.bin .add (.bin .and (.var 2) (.var 3)) (.bin .or (.var 2) (.var 3))))
def mixed8_best : Term := (.bin .add (.bin .add (.var 0) (.var 1)) (.bin .add (.var 2) (.var 3)))
def mixed8_trace : List Cmd := [
  .add (.var 0) 0,
  .add (.var 1) 1,
  .add (.bin .xor 0 1) 2,
  .add (.bin .and 0 1) 3,
  .add (.con 1) 4,
  .add (.bin .shl 3 4) 5,
  .add (.bin .add 2 5) 6,
  .add (.var 2) 7,
  .add (.var 3) 8,
  .add (.bin .and 7 8) 9,
  .add (.bin .or 7 8) 10,
  .add (.bin .add 9 10) 11,
  .add (.bin .add 6 11) 12,
  .add (.bin .add 5 2) 13,
  .rule 0 2 5 0,
  .add (.bin .add 11 6) 13,
  .rule 0 6 11 0,
  .add (.bin .add 10 9) 13,
  .rule 0 9 10 0,
  .add (.bin .and 1 0) 13,
  .rule 1 0 1 0,
  .add (.bin .and 8 7) 13,
  .rule 1 7 8 0,
  .add (.bin .or 8 7) 13,
  .rule 2 7 8 0,
  .add (.bin .xor 1 0) 13,
  .rule 3 0 1 0,
  .add (.bin .add 7 8) 13,
  .rule 4 7 8 0,
  .add (.bin .add 8 7) 13,
  .rule 0 7 8 0,
  .add (.bin .add 0 1) 13,
  .rule 5 0 1 0,
  .add (.bin .add 1 0) 13,
  .rule 0 0 1 0]
/-- equal for all inputs, and no cheaper term is reachable with the rules in `lib` -/
theorem mixed8_opt : (forall env, mixed8_start.eval env = mixed8_best.eval env) /\
    (forall u, Rws lib mixed8_start u -> mixed8_best.cost unitCost <= u.cost unitCost) :=
  certB_sound (tr := mixed8_trace) (m := 13) (lb := [0, 0, 1, 1, 0, 2, 1, 0, 0, 1, 1, 1, 3]) lib_sound (by decide +kernel)


end Item484
#print axioms Item484.carry_opt
#print axioms Item484.csa_opt
#print axioms Item484.sha2_ch_opt
#print axioms Item484.sha2_maj_opt
#print axioms Item484.mixed8_opt
