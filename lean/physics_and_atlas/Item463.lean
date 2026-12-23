/-
Item 463: integer regret matching and coarse correlated equilibrium (CCE).
Regrets are Int. The mixed strategy is the exact rational r+ / sum r+; it is never rounded.
The baseline is the ceiling of the expected payoff, so the potential argument stays exact.
-/
namespace Item463

/-- finite sums over 0..n-1 -/
def sum (n : Nat) (f : Nat -> Rat) : Rat :=
  match n with
  | 0 => 0
  | n+1 => sum n f + f n

theorem sum_congr {n : Nat} {f g : Nat -> Rat} (h : forall i, i < n -> f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat -> Rat) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_mul (n : Nat) (c : Rat) (f : Nat -> Rat) : sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; grind

theorem sum_const (n : Nat) (c : Rat) : sum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; push_cast; grind

theorem sum_le {n : Nat} {f g : Nat -> Rat} (h : forall i, i < n -> f i <= g i) : sum n f <= sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega)); have b := h n (by omega)
    simp only [sum]; grind

theorem sum_swap (n m : Nat) (f : Nat -> Nat -> Rat) :
    sum n (fun i => sum m (fun j => f i j)) = sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sum]; rw [sum_zero]
  | succ n ih => simp only [sum, ih]; rw [<- sum_add]

theorem term_le_sum {n : Nat} {f : Nat -> Rat} (h : forall i, i < n -> 0 <= f i) (a : Nat) (ha : a < n) :
    f a <= sum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h0 : 0 <= sum n f := by
      have := sum_le (n := n) (f := fun _ => 0) (g := f) (fun i hi => h i (by omega))
      rw [sum_zero] at this; exact this
    have hn := h n (by omega)
    simp only [sum]
    by_cases e : a = n
    . subst e; grind
    . have := ih (fun i hi => h i (by omega)) (by omega); grind

/-- positive part -/
def pos (x : Rat) : Rat := if 0 <= x then x else 0
theorem pos_nonneg (x : Rat) : 0 <= pos x := by unfold pos; split <;> grind
theorem le_pos (x : Rat) : x <= pos x := by unfold pos; split <;> grind

theorem sq_nonneg (x : Rat) : 0 <= x * x := by
  by_cases h : 0 <= x
  . exact Rat.mul_nonneg h h
  . have h' : 0 <= -x := by grind
    have := Rat.mul_nonneg h' h'; grind

theorem mul_self_le {x y : Rat} (h0 : 0 <= x) (h : x <= y) : x * x <= y * y := by
  have a := Rat.mul_nonneg h0 (show 0 <= y - x by grind)
  have b := Rat.mul_nonneg (show 0 <= y by grind) (show 0 <= y - x by grind)
  grind

/-- the one-coordinate potential step -/
theorem pos_step (r d : Rat) : pos (r + d) * pos (r + d) <= pos r * pos r + 2 * (pos r * d) + d * d := by
  have h2 := sq_nonneg (pos r + d)
  by_cases h : 0 <= r + d
  . have e : pos (r + d) = r + d := by unfold pos; rw [ite_eq_left h]
    rw [e]
    have := mul_self_le h (show r + d <= pos r + d by have := le_pos r; grind)
    grind
  . have e : pos (r + d) = 0 := by unfold pos; rw [ite_eq_right h]
    rw [e]; grind

theorem le_div_of {x y s : Rat} (hs : 0 < s) (h : x * s <= y) : x <= y / s := by
  apply Classical.byContradiction; intro hc
  have := Rat.mul_pos (show 0 < x - y / s by grind) hs
  have hne : Not (s = 0) := by grind
  have e : y / s * s = y := by grind
  grind

/-- One player. u t a is the integer payoff vector shown to it at round t, m t its integer
    baseline, w t a its unnormalised strategy. -/
structure Play (n : Nat) (B : Int) where
  u : Nat -> Nat -> Int
  m : Nat -> Int
  w : Nat -> Nat -> Rat
  bu : forall t a, a < n -> -B <= u t a /\ u t a <= B
  bm : forall t, -B <= m t /\ m t <= B

/-- cumulative integer regret -/
def Play.R {n : Nat} {B : Int} (P : Play n B) : Nat -> Nat -> Int
  | 0, _ => 0
  | t+1, a => P.R t a + (P.u t a - P.m t)

def Play.S {n : Nat} {B : Int} (P : Play n B) (t : Nat) : Rat := sum n (P.w t)

/-- the rules of the microkernel -/
structure Rules {n : Nat} {B : Int} (P : Play n B) : Prop where
  Spos : forall t, 0 < P.S t
  wpos : forall t a, a < n -> 0 <= P.w t a
  /-- either play proportionally to the positive regrets, or there are none and anything goes -/
  prop : forall t, (forall a, a < n -> P.w t a = pos (P.R t a : Rat)) \/
                   (forall a, a < n -> pos (P.R t a : Rat) = 0)
  /-- m is the ceiling of the expected payoff -/
  ceil_hi : forall t, sum n (fun a => P.w t a * (P.u t a : Rat)) <= (P.m t : Rat) * P.S t
  ceil_lo : forall t, ((P.m t : Rat) - 1) * P.S t <= sum n (fun a => P.w t a * (P.u t a : Rat))

variable {n : Nat} {B : Int}

theorem cross_nonpos (P : Play n B) (h : Rules P) (t : Nat) :
    sum n (fun a => pos (P.R t a : Rat) * ((P.u t a - P.m t : Int) : Rat)) <= 0 := by
  cases h.prop t with
  | inr h0 =>
    rw [sum_congr (g := fun _ => 0) (fun a ha => by rw [h0 a ha]; grind), sum_zero]; grind
  | inl h1 =>
    have e : sum n (fun a => pos (P.R t a : Rat) * ((P.u t a - P.m t : Int) : Rat))
        = sum n (fun a => P.w t a * (P.u t a : Rat)) + (-(P.m t : Rat)) * P.S t := by
      unfold Play.S
      rw [<- sum_mul, <- sum_add]
      apply sum_congr; intro a ha; rw [<- h1 a ha]; push_cast; grind
    rw [e]; have := h.ceil_hi t; grind

theorem potential (P : Play n B) (h : Rules P) (T : Nat) :
    sum n (fun a => pos (P.R T a : Rat) * pos (P.R T a : Rat)) <= T * (n * ((2 * B : Int) * (2 * B : Int) : Rat)) := by
  induction T with
  | zero =>
    rw [sum_congr (g := fun _ => 0) (fun a _ => by simp only [Play.R]; unfold pos; simp), sum_zero]
    grind
  | succ T ih =>
    have hc := cross_nonpos P h T
    have h1 : sum n (fun a => pos (P.R (T+1) a : Rat) * pos (P.R (T+1) a : Rat)) <=
        sum n (fun a => (pos (P.R T a : Rat) * pos (P.R T a : Rat)
          + 2 * (pos (P.R T a : Rat) * ((P.u T a - P.m T : Int) : Rat))) + ((2 * B : Int) * (2 * B : Int) : Rat)) := by
      apply sum_le; intro a ha
      have s := pos_step (P.R T a : Rat) ((P.u T a - P.m T : Int) : Rat)
      have e : (P.R (T+1) a : Rat) = (P.R T a : Rat) + ((P.u T a - P.m T : Int) : Rat) := by
        simp only [Play.R]; push_cast; grind
      rw [e]
      have b1 := P.bu T a ha
      have b2 := P.bm T
      have q : ((P.u T a - P.m T : Int) : Rat) * ((P.u T a - P.m T : Int) : Rat) <=
          ((2 * B : Int) * (2 * B : Int) : Rat) := by
        have hi : (P.u T a - P.m T) <= 2 * B := by omega
        have lo : -(2 * B) <= (P.u T a - P.m T) := by omega
        have qi : (P.u T a - P.m T) * (P.u T a - P.m T) <= (2 * B) * (2 * B) := by
          have := Int.mul_nonneg (show 0 <= 2 * B - (P.u T a - P.m T) by omega)
            (show 0 <= 2 * B + (P.u T a - P.m T) by omega)
          grind
        exact_mod_cast qi
      grind
    rw [sum_add, sum_add, sum_mul, sum_const] at h1
    have e2 : ((T+1 : Nat) : Rat) = (T : Rat) + 1 := by push_cast; rfl
    rw [e2]; grind

/-- T times the true regret against action a: payoffs v (rational) against the exact strategy. -/
def gap (P : Play n B) (v : Nat -> Nat -> Rat) : Nat -> Nat -> Rat
  | 0, _ => 0
  | T+1, a => gap P v T a + (v T a - sum n (fun b => P.w T b * v T b) / P.S T)

theorem gap_le_R (P : Play n B) (h : Rules P) (v : Nat -> Nat -> Rat) (E : Rat)
    (hv : forall t a, a < n -> (P.u t a : Rat) <= v t a /\ v t a <= P.u t a + E) (T a : Nat) (ha : a < n) :
    gap P v T a <= (P.R T a : Rat) + T * (1 + E) := by
  induction T with
  | zero => simp only [gap, Play.R]; push_cast; grind
  | succ T ih =>
    have hS := h.Spos T
    have low : (P.m T : Rat) - 1 <= sum n (fun b => P.w T b * v T b) / P.S T := by
      apply le_div_of hS
      have h1 := h.ceil_lo T
      have h2 : sum n (fun b => P.w T b * (P.u T b : Rat)) <= sum n (fun b => P.w T b * v T b) := by
        apply sum_le; intro b hb
        exact Rat.mul_le_mul_of_nonneg_left (hv T b hb).1 (h.wpos T b hb)
      grind
    have hh := (hv T a ha).2
    simp only [gap, Play.R]
    push_cast
    grind

/-- Exact finite-time bound: for every X with X^2 >= T n (2B)^2, T * regret <= X + T (1+E). -/
theorem regret_bound (P : Play n B) (h : Rules P) (v : Nat -> Nat -> Rat) (E : Rat)
    (hv : forall t a, a < n -> (P.u t a : Rat) <= v t a /\ v t a <= P.u t a + E) (T a : Nat) (ha : a < n)
    (X : Rat) (hX : 0 <= X) (hX2 : T * (n * ((2 * B : Int) * (2 * B : Int) : Rat)) <= X * X) :
    gap P v T a <= X + T * (1 + E) := by
  have h1 := gap_le_R P h v E hv T a ha
  have h2 := potential P h T
  have h3 := term_le_sum (f := fun a => pos (P.R T a : Rat) * pos (P.R T a : Rat)) (fun i _ => sq_nonneg _) a ha
  have h4 : pos (P.R T a : Rat) <= X := by
    apply Classical.byContradiction; intro hc
    have hlt : X < pos (P.R T a : Rat) := by grind
    have := Rat.mul_pos (show 0 < pos (P.R T a : Rat) - X by grind) (show 0 < pos (P.R T a : Rat) + X by grind)
    grind
  have := le_pos (P.R T a : Rat); grind

/-- CCE form. The other pods play an arbitrary joint distribution q t over `o` joint profiles
    (for 24 pods: the product of the other 23 strategies). U a z is the true payoff.
    The left side is T times the gain from always deviating to a, under the time-averaged
    joint play. It is at most X + T (1+E), so the average play is a CCE up to X/T + 1 + E. -/
def cceGain (P : Play n B) (o : Nat) (q : Nat -> Nat -> Rat) (U : Nat -> Nat -> Rat) : Nat -> Nat -> Rat
  | 0, _ => 0
  | T+1, a => cceGain P o q U T a +
      sum o (fun z => q T z * (U a z - sum n (fun b => P.w T b * U b z) / P.S T))

theorem cce_bound (P : Play n B) (h : Rules P) (o : Nat) (q : Nat -> Nat -> Rat) (U : Nat -> Nat -> Rat)
    (E : Rat)
    (hv : forall t a, a < n -> (P.u t a : Rat) <= sum o (fun z => q t z * U a z) /\
        sum o (fun z => q t z * U a z) <= P.u t a + E)
    (T a : Nat) (ha : a < n) (X : Rat) (hX : 0 <= X)
    (hX2 : T * (n * ((2 * B : Int) * (2 * B : Int) : Rat)) <= X * X) :
    cceGain P o q U T a <= X + T * (1 + E) := by
  have e : forall T, cceGain P o q U T a = gap P (fun t a => sum o (fun z => q t z * U a z)) T a := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      simp only [cceGain, gap, ih]
      congr 1
      have s1 : sum o (fun z => q T z * (U a z - sum n (fun b => P.w T b * U b z) / P.S T))
          = sum o (fun z => q T z * U a z) + (-(1 / P.S T)) * sum o (fun z => sum n (fun b => q T z * (P.w T b * U b z))) := by
        rw [<- sum_mul, <- sum_add]; apply sum_congr; intro z _
        rw [sum_mul]; grind
      rw [s1, sum_swap]
      have s2 : sum n (fun j => sum o (fun i => q T i * (P.w T j * U j i)))
          = sum n (fun b => P.w T b * sum o (fun z => q T z * U b z)) := by
        apply sum_congr; intro b _; rw [<- sum_mul]; apply sum_congr; intro z _; grind
      rw [s2]; grind
  rw [e]
  exact regret_bound P h _ E hv T a ha X hX hX2

/-
Nash part. It holds for pairwise zero-sum (polymatrix) games among any number N of pods.
A i j a b is the payoff to i from its link with j; x t i a is the mixed strategy of i at round t.
-/
def pay (N n : Nat) (A : Nat -> Nat -> Nat -> Nat -> Rat) (x : Nat -> Nat -> Rat) (i a : Nat) : Rat :=
  sum N (fun j => sum n (fun b => A i j a b * x j b))
def own (N n : Nat) (A : Nat -> Nat -> Nat -> Nat -> Rat) (x : Nat -> Nat -> Rat) (i : Nat) : Rat :=
  sum n (fun a => x i a * pay N n A x i a)

theorem zero_sum (N n : Nat) (A : Nat -> Nat -> Nat -> Nat -> Rat)
    (hA : forall i j a b, A j i b a = - A i j a b) (x : Nat -> Nat -> Rat) :
    sum N (fun i => own N n A x i) = 0 := by
  let F := fun i j => sum n (fun a => sum n (fun b => x i a * (A i j a b * x j b)))
  have h1 : sum N (fun i => own N n A x i) = sum N (fun i => sum N (fun j => F i j)) := by
    apply sum_congr; intro i _
    show sum n (fun a => x i a * sum N (fun j => sum n (fun b => A i j a b * x j b))) = _
    rw [sum_swap]; apply sum_congr; intro a _
    rw [<- sum_mul]; apply sum_congr; intro j _; rw [<- sum_mul]
  have h2 : forall i j, F j i = - F i j := by
    intro i j
    show sum n (fun a => sum n (fun b => x j a * (A j i a b * x i b))) = _
    rw [sum_swap]
    have : -F i j = (-1) * F i j := by grind
    rw [this]; show _ = (-1) * sum n (fun a => sum n (fun b => x i a * (A i j a b * x j b)))
    rw [<- sum_mul]; apply sum_congr; intro a _
    rw [<- sum_mul]; apply sum_congr; intro b _; rw [hA i j a b]; grind
  have h3 := sum_swap N N F
  have h4 : sum N (fun j => sum N (fun i => F i j)) = (-1) * sum N (fun i => sum N (fun j => F i j)) := by
    rw [<- sum_mul]; apply sum_congr; intro j _; rw [<- sum_mul]; apply sum_congr; intro i _
    rw [h2 j i]; grind
  rw [h1]; grind

/-- Summed play over T rounds. -/
def tot (x : Nat -> Nat -> Nat -> Rat) (T i a : Nat) : Rat := sum T (fun t => x t i a)

/-- If no pod gains more than Q in total by any fixed deviation, the average strategies form an
    approximate Nash equilibrium: T * u_k(a; X) - u_k(X_k; X) <= N * Q * T, X = summed play.
    Dividing by T^2: the gain against the averages is at most N * (Q / T). -/
theorem nash_polymatrix (N n T : Nat) (A : Nat -> Nat -> Nat -> Nat -> Rat)
    (hA : forall i j a b, A j i b a = - A i j a b) (x : Nat -> Nat -> Nat -> Rat)
    (hx0 : forall t i a, 0 <= x t i a) (hx1 : forall t i, i < N -> sum n (x t i) = 1) (Q : Rat)
    (hQ : forall i a, i < N -> a < n ->
      sum T (fun t => pay N n A (x t) i a - own N n A (x t) i) <= Q)
    (k a : Nat) (hk : k < N) (ha : a < n) :
    T * pay N n A (tot x T) k a - own N n A (tot x T) k <= N * (Q * T) := by
  have lin : forall i a, sum T (fun t => pay N n A (x t) i a) = pay N n A (tot x T) i a := by
    intro i a; unfold pay tot; rw [sum_swap]; apply sum_congr; intro j _
    rw [sum_swap]; apply sum_congr; intro b _; rw [sum_mul]
  let W := fun i => sum T (fun t => own N n A (x t) i)
  have dev : forall i a, i < N -> a < n -> pay N n A (tot x T) i a - W i <= Q := by
    intro i a hi ha
    have h := hQ i a hi ha
    have e : sum T (fun t => pay N n A (x t) i a - own N n A (x t) i)
        = sum T (fun t => pay N n A (x t) i a) + (-1) * W i := by
      show _ = _ + (-1) * sum T (fun t => own N n A (x t) i)
      rw [<- sum_mul, <- sum_add]; apply sum_congr; intro t _; grind
    rw [e, lin] at h; grind
  have mass : forall i, i < N -> sum n (tot x T i) = T := by
    intro i hi
    show sum n (fun a => sum T (fun t => x t i a)) = T
    rw [sum_swap, sum_congr (g := fun _ => 1) (fun t _ => hx1 t i hi), sum_const]; grind
  have tpos : forall i a, 0 <= tot x T i a := by
    intro i a
    have := sum_le (n := T) (f := fun _ => 0) (g := fun t => x t i a) (fun t _ => hx0 t i a)
    rw [sum_zero] at this; exact this
  have mix : forall i, i < N -> own N n A (tot x T) i - T * W i <= Q * T := by
    intro i hi
    have h : sum n (fun a => tot x T i a * pay N n A (tot x T) i a) <= sum n (fun a => (W i + Q) * tot x T i a) := by
      apply sum_le; intro a ha
      have d := dev i a hi ha
      have := Rat.mul_le_mul_of_nonneg_left (show pay N n A (tot x T) i a <= W i + Q by grind) (tpos i a)
      grind
    rw [sum_mul, mass i hi] at h
    unfold own; grind
  have zW : sum N W = 0 := by
    show sum N (fun i => sum T (fun t => own N n A (x t) i)) = 0
    rw [sum_swap, sum_congr (g := fun _ => 0) (fun t _ => zero_sum N n A hA (x t)), sum_zero]
  have zX := zero_sum N n A hA (tot x T)
  let g := fun i => if i = k then T * pay N n A (tot x T) k a - own N n A (tot x T) k else 0
  have hle : sum N (fun i => (own N n A (tot x T) i + (-(T : Rat)) * W i) + g i) <= sum N (fun _ => Q * T) := by
    apply sum_le; intro i hi
    by_cases e : i = k
    . subst e
      have d := dev i a hi ha
      have d2 := Rat.mul_le_mul_of_nonneg_left d (show (0 : Rat) <= T by exact_mod_cast Nat.zero_le T)
      show _ + (if i = i then _ else _) <= _
      rw [ite_eq_left rfl]; grind
    . show _ + (if i = k then _ else _) <= _
      rw [ite_eq_right e]; have := mix i hi; grind
  have sg : forall M, k < M -> sum M g = T * pay N n A (tot x T) k a - own N n A (tot x T) k := by
    intro M
    induction M with
    | zero => intro h; omega
    | succ M ih =>
      intro h
      by_cases e : k = M
      . have z : sum M g = 0 := by
          rw [sum_congr (g := fun _ => 0) (fun i hi => by show (if i = k then _ else _) = _; rw [ite_eq_right (by omega)]), sum_zero]
        simp only [sum, z]; show 0 + (if M = k then _ else _) = _; rw [ite_eq_left e.symm]; grind
      . simp only [sum, ih (by omega)]; show _ + (if M = k then _ else _) = _
        rw [ite_eq_right (fun h => e h.symm)]; grind
  rw [sum_add, sum_add, sum_mul, zW, zX, sg N hk, sum_const] at hle
  grind

/-- Outside the zero-sum class the Nash claim fails. Battle of the sexes, play alternating
    between (0,0) and (1,1): no pod regrets anything, yet against the average (1/2,1/2)
    the first pod gains by deviating. Payoffs scaled to integers. -/
def bos (a b : Fin 2) : Int := if a = b then (if a = 0 then 2 else 1) else 0
theorem cce_not_nash :
    (forall d : Fin 2, bos d 0 + bos d 1 <= bos 0 0 + bos 1 1) /\
    (2 * (bos 0 0 + bos 0 1) > (bos 0 0 + bos 0 1) + (bos 1 0 + bos 1 1)) := by decide

end Item463
#print axioms Item463.potential
#print axioms Item463.regret_bound
#print axioms Item463.cce_bound
#print axioms Item463.nash_polymatrix
#print axioms Item463.cce_not_nash
