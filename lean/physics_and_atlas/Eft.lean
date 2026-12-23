import Std
set_option maxHeartbeats 2500000
namespace Eft
def K : Int := 12000000000
def A : Int := 1612487219
def B : Int := 127349846628
def dual (l x y : Int) := B*y*y + K*(3-2*l)*x*y + A*l*(l-8)*x*x

private theorem square (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

def tail (u : Int) :=
  245400000117040990128*u*u + 4972800003745311684096*u + 28089837630720

theorem lower (l x y : Int) (spin : l = 0 ∨ l = 6 ∨ 20 ≤ l)
    (hx : 0 ≤ x) (hy : x ≤ y) : 0 ≤ dual l x y := by
  rcases spin with h | h | h
  · subst l
    have hi : dual 0 x y = y * (127349846628*y + 36000000000*x) := by
      unfold dual A B K
      grind
    rw [hi]
    exact Int.mul_nonneg (by omega) (by omega)
  · subst l
    have hi : dual 6 x y = (y-x)*(127349846628*y+19349846628*x) := by
      unfold dual A B K
      grind
    rw [hi]
    exact Int.mul_nonneg (by omega) (by omega)
  · have ht : 0 ≤ tail (l-20) := by
      have hq := square (l-20)
      have e : tail (l-20) =
          245400000117040990128*((l-20)*(l-20)) + 4972800003745311684096*(l-20) + 28089837630720 := by
        unfold tail
        rw [Int.mul_assoc]
      rw [e]
      omega
    have hmul : 4*B*dual l x y =
        (2*B*y+K*(3-2*l)*x)*(2*B*y+K*(3-2*l)*x) + tail (l-20)*(x*x) := by
      unfold dual tail A B K
      grind
    apply Int.nonneg_of_mul_nonneg_left _ (show 0 < 4*B by decide)
    rw [Int.mul_comm, hmul]
    exact Int.add_nonneg (square _) (Int.mul_nonneg ht (square _))

structure Atom where
  l : Int
  x : Int
  y : Int
  w : Int
  spin : l = 0 ∨ l = 6 ∨ 20 ≤ l
  hx : 0 < x
  hy : x ≤ y
  hw : 0 < w

def g2 (a : Atom) := a.w*(a.y*a.y)
def g3 (a : Atom) := a.w*((3-2*a.l)*a.x*a.y)
def twiceG4 (a : Atom) := a.w*(a.x*a.x)
def n4 (a : Atom) := a.w*(a.l*(a.l-8)*a.x*a.x)
def sum (f : Atom → Int) : List Atom → Int
  | [] => 0
  | a::r => f a + sum f r

theorem allAtoms (s : List Atom) :
    0 ≤ B*sum g2 s + K*sum g3 s + A*sum n4 s ∧
    sum g3 s ≤ 3*sum g2 s ∧ 0 ≤ sum twiceG4 s ∧ sum twiceG4 s ≤ sum g2 s := by
  induction s with
  | nil => decide +revert
  | cons a r ih =>
    have hx := a.hx
    have hy := a.hy
    have hw := a.hw
    have hl : 0 ≤ a.l := by
      have := a.spin
      omega
    have h1 : 0 ≤ B*g2 a + K*g3 a + A*n4 a := by
      have eq : B*g2 a + K*g3 a + A*n4 a = a.w*(dual a.l a.x a.y) := by
        unfold dual g2 g3 n4
        grind
      rw [eq]
      exact Int.mul_nonneg (by omega) (lower _ _ _ a.spin (by omega) hy)
    have h2 : 0 ≤ 3*g2 a - g3 a := by
      have eq : 3*g2 a - g3 a = a.w*a.y*(3*(a.y-a.x) + 2*a.l*a.x) := by
        unfold g2 g3
        grind
      rw [eq]
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
        (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
    have h3 : 0 ≤ twiceG4 a := Int.mul_nonneg (by omega) (square _)
    have h4 : twiceG4 a ≤ g2 a :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_self_le_mul_self (by omega) hy) (by omega)
    simp only [sum, Int.mul_add]
    omega

theorem cone (a : Atom) (r : List Atom) (crossing : sum n4 (a::r) = 0) :
    0 < sum g2 (a::r) ∧ -127349846628 * sum g2 (a::r) ≤ 12000000000 * sum g3 (a::r) ∧
    sum g3 (a::r) ≤ 3*sum g2 (a::r) ∧ 0 < sum twiceG4 (a::r) ∧
    sum twiceG4 (a::r) ≤ sum g2 (a::r) := by
  have hall := allAtoms (a::r)
  rw [crossing] at hall
  unfold B K A at hall
  have hrest := (allAtoms r).2.2.1
  have ht : 0 < twiceG4 a := Int.mul_pos a.hw (Int.mul_pos a.hx a.hx)
  have hgt : 0 < sum twiceG4 (a::r) := Int.add_pos_of_pos_of_nonneg ht hrest
  omega

theorem endpoint : 80*10612487218*(10612487218-9000000000) < 1369*1000000000^2 ∧
    1369*1000000000^2 < 80*10612487219*(10612487219-9000000000) := by decide

theorem hankel2 (s a b x y : Int) (h : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ s*((a+b)*(a*x*x+b*y*y)-(a*x+b*y)*(a*x+b*y)) := by
  have e : (a+b)*(a*x*x+b*y*y)-(a*x+b*y)*(a*x+b*y) = (a*b)*((x-y)*(x-y)) := by grind
  rw [e]
  exact Int.mul_nonneg h (Int.mul_nonneg (Int.mul_nonneg ha hb) (square _))

#print axioms lower
#print axioms allAtoms
#print axioms cone
#print axioms endpoint
#print axioms hankel2
end Eft
