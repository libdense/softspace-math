/-
Item 461: exact error bound for replacing softmax attention by max-plus (argmax) routing.
Everything is over Int. A softmax head with positive weights w_i and values v_i outputs
(sum v_i w_i) / (sum w_i). The tropical head outputs v_k for the winner k.
-/
namespace Item461

abbrev Entry := Prod Int Int   -- (value, weight)

def wsum : List Entry -> Int
  | [] => 0
  | e :: es => e.2 + wsum es

def vwsum : List Entry -> Int
  | [] => 0
  | e :: es => e.1 * e.2 + vwsum es

/-- softmax denominator and numerator with the winner split off -/
def den (k : Entry) (es : List Entry) : Int := k.2 + wsum es
def num (k : Entry) (es : List Entry) : Int := k.1 * k.2 + vwsum es

structure Ok (V G : Int) (k : Entry) (es : List Entry) : Prop where
  vk_hi : k.1 <= V
  vk_lo : -V <= k.1
  wpos : forall e, List.Mem e es -> 0 <= e.2
  gap : forall e, List.Mem e es -> G * e.2 <= k.2
  v_hi : forall e, List.Mem e es -> e.1 <= V
  v_lo : forall e, List.Mem e es -> -V <= e.1

theorem Ok.tail {V G : Int} {k e : Entry} {es : List Entry} (h : Ok V G k (e :: es)) : Ok V G k es :=
  { vk_hi := h.vk_hi, vk_lo := h.vk_lo,
    wpos := fun x hx => h.wpos x (List.Mem.tail e hx),
    gap := fun x hx => h.gap x (List.Mem.tail e hx),
    v_hi := fun x hx => h.v_hi x (List.Mem.tail e hx),
    v_lo := fun x hx => h.v_lo x (List.Mem.tail e hx) }

theorem wsum_nonneg {V G : Int} {k : Entry} : forall {es : List Entry}, Ok V G k es -> 0 <= wsum es
  | [], _ => by simp [wsum]
  | e :: es, h => by
    have h1 := wsum_nonneg h.tail
    have h2 := h.wpos e (List.Mem.head es)
    simp only [wsum]; omega

/-- G * (loser mass) <= (number of losers) * (winner mass) -/
theorem gap_sum {V G : Int} {k : Entry} :
    forall {es : List Entry}, Ok V G k es -> G * wsum es <= (es.length : Int) * k.2
  | [], _ => by simp [wsum]
  | e :: es, h => by
    have h1 := gap_sum h.tail
    have h2 := h.gap e (List.Mem.head es)
    have e1 : G * wsum (e :: es) = G * e.2 + G * wsum es := by simp only [wsum]; exact Int.mul_add _ _ _
    have e2 : ((e :: es).length : Int) * k.2 = (es.length : Int) * k.2 + k.2 := by
      rw [List.length_cons]; push_cast; rw [Int.add_mul, Int.one_mul]
    omega

/-- numerator error before division: num - v_k * den lies in [-2V R, 2V R], R the loser mass -/
theorem raw_error {V G : Int} {k : Entry} :
    forall {es : List Entry}, Ok V G k es ->
      vwsum es - k.1 * wsum es <= 2 * V * wsum es /\ -(2 * V * wsum es) <= vwsum es - k.1 * wsum es
  | [], _ => by simp [wsum, vwsum]
  | e :: es, h => by
    have ih := raw_error h.tail
    have hw := h.wpos e (List.Mem.head es)
    have hi : (e.1 - k.1) * e.2 <= (2 * V) * e.2 :=
      Int.mul_le_mul_of_nonneg_right (by have := h.v_hi e (List.Mem.head es); have := h.vk_lo; omega) hw
    have lo : (-(2 * V)) * e.2 <= (e.1 - k.1) * e.2 :=
      Int.mul_le_mul_of_nonneg_right (by have := h.v_lo e (List.Mem.head es); have := h.vk_hi; omega) hw
    have a1 : vwsum (e :: es) - k.1 * wsum (e :: es) = (e.1 - k.1) * e.2 + (vwsum es - k.1 * wsum es) := by
      simp only [wsum, vwsum]; grind
    have a2 : 2 * V * wsum (e :: es) = (2 * V) * e.2 + 2 * V * wsum es := by
      simp only [wsum]; grind
    have a3 : (-(2 * V)) * e.2 = -((2 * V) * e.2) := by grind
    omega

theorem num_sub (k : Entry) (es : List Entry) : num k es - k.1 * den k es = vwsum es - k.1 * wsum es := by
  simp only [num, den]; grind

/-- Exact bound: |softmax - tropical| <= 2 V m / (G + m), m = number of losers,
    stated without division. -/
theorem tropical_bound {V G : Int} {k : Entry} {es : List Entry} (hV : 0 <= V) (hG : 0 <= G)
    (h : Ok V G k es) :
    (G + es.length) * (num k es - k.1 * den k es) <= 2 * V * es.length * den k es /\
    -(2 * V * es.length * den k es) <= (G + es.length) * (num k es - k.1 * den k es) := by
  have hr := raw_error h
  have hg := gap_sum h
  rw [num_sub]
  have hc : (0 : Int) <= G + es.length := by omega
  have hkey : (G + es.length) * wsum es <= es.length * den k es := by
    simp only [den]
    have : (G + (es.length : Int)) * wsum es = G * wsum es + es.length * wsum es := Int.add_mul _ _ _
    have : (es.length : Int) * (k.2 + wsum es) = es.length * k.2 + es.length * wsum es := Int.mul_add _ _ _
    omega
  have h2 : 2 * V * ((G + es.length) * wsum es) <= 2 * V * (es.length * den k es) :=
    Int.mul_le_mul_of_nonneg_left hkey (by omega)
  have u := Int.mul_le_mul_of_nonneg_left hr.1 hc
  have l := Int.mul_le_mul_of_nonneg_left hr.2 hc
  have e1 : (G + (es.length : Int)) * (2 * V * wsum es) = 2 * V * ((G + es.length) * wsum es) := by grind
  have e2 : 2 * V * (es.length * den k es) = 2 * V * es.length * den k es := by grind
  have e3 : (G + (es.length : Int)) * -(2 * V * wsum es) = -((G + (es.length : Int)) * (2 * V * wsum es)) := by grind
  constructor <;> omega

/-- The constant is attained for every V, G and every number m of losers. -/
theorem tropical_bound_tight (V G : Int) (m : Nat) :
    (G + m) * (num (Prod.mk V G) (List.replicate m (Prod.mk (-V) 1))
        - V * den (Prod.mk V G) (List.replicate m (Prod.mk (-V) 1)))
      = -(2 * V * m * den (Prod.mk V G) (List.replicate m (Prod.mk (-V) 1))) := by
  have hw : wsum (List.replicate m (Prod.mk (-V) 1)) = m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ]; simp only [wsum, ih]; push_cast; omega
  have hv : vwsum (List.replicate m (Prod.mk (-V) 1)) = -V * m := by
    induction m with
    | zero => simp [vwsum]
    | succ m ih =>
      have hw' : wsum (List.replicate m (Prod.mk (-V) 1)) = m := by
        rw [List.replicate_succ] at hw; simp only [wsum] at hw; push_cast at hw; omega
      rw [List.replicate_succ]; simp only [vwsum, ih hw']; push_cast; grind
  simp only [num, den, hw, hv]; grind

/-- Integer log-sum-exp sandwich: with scores s_i and winner score s,
    2^s <= sum 2^(s_i) <= (m+1) 2^s, that is max <= log2 sum <= max + log2 (m+1). -/
theorem lse_sandwich (s : Nat) : forall (l : List Nat), (forall x, List.Mem x l -> x <= s) ->
    2^s <= 2^s + (l.map (fun x => 2^x)).sum /\ 2^s + (l.map (fun x => 2^x)).sum <= (l.length + 1) * 2^s
  | [], _ => by simp
  | x :: l, h => by
    have ih := lse_sandwich s l (fun y hy => h y (List.Mem.tail x hy))
    have hx : 2^x <= 2^s := Nat.pow_le_pow_right (by decide) (h x (List.Mem.head l))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hm : (l.length + 1 + 1) * 2^s = (l.length + 1) * 2^s + 2^s := Nat.succ_mul _ _
    rw [hm]
    generalize (l.length + 1) * 2^s = P at *
    generalize 2^s = S at *
    generalize 2^x = X at *
    omega

/-- A score margin of g units (base 2) is a weight gap of G = 2^g. -/
theorem gap_of_margin (g x s : Nat) (h : x + g <= s) : 2^g * 2^x <= 2^s := by
  rw [Nat.mul_comm, <- Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) h

/-- No equivalence without a margin: on a tie the softmax output is 0 and the tropical output is V. -/
theorem tie_error (V : Int) :
    num (Prod.mk V 1) [Prod.mk (-V) 1] = 0 /\ den (Prod.mk V 1) [Prod.mk (-V) 1] = 2 := by
  simp only [num, den, wsum, vwsum]; constructor <;> grind

end Item461
#print axioms Item461.tropical_bound
#print axioms Item461.tropical_bound_tight
#print axioms Item461.lse_sandwich
#print axioms Item461.gap_of_margin
#print axioms Item461.tie_error
