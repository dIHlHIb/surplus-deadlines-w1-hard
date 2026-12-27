import Size
import Tables
/- dIHlHIb. Coordinates and integer scales. Column indices start at zero,
   so the stage with input cut U t has weight wt t and output cut U (t+1). -/
namespace Visits

structure Plan extends Layout where
  M : Nat
  wt : Nat → Nat
  total : Nat
  allowed : Nat → Nat → Bool
  mpos : 0 < m
  even : m = 2*(m/2)
  Mpos : 0 < M
  Jpos : 0 < J
  defK : K = m*M
  small : total < R^3
  weight : ∀ t, t < J → 1 ≤ wt t ∧ wt t ≤ total
  final : wt (J-1) = W
  legal : ∀ i v, allowed i v = true → v < R^3

def weightAt (l r t : Nat) := if t < l then 2^t else
  if t < 2*l then r*2^(t-l) else r^2*2^(t-2*l)
def totalW (M r : Nat) := (M-1)*(1+r+r^2)

theorem weights (l r : Nat) (hl : 0 < l) (hr : 2^l ≤ r) :
    totalW (2^l) r < r^3 ∧
    (∀ t, t < 3*l → 1 ≤ weightAt l r t ∧ weightAt l r t ≤ totalW (2^l) r) ∧
    weightAt l r (3*l-1) = r^2*2^(l-1) := by
  have h : 0 < r := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hr
  have h2 : r ≤ r^2 := by simpa using Nat.pow_le_pow_right h (by decide : 1 ≤ 2)
  refine ⟨?_,?_,?_⟩
  · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2^l-1 ≤ r-1 by omega))
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add,Nat.mul_one,
      ← Nat.pow_two, Nat.mul_comm r (r^2),← Nat.pow_succ,show Nat.succ 2 = 3 by rfl]
    have : 0 < r^3 := Nat.pow_pos h
    omega
  · intro t ht
    have aux (i a : Nat) (hi : i < l) (ha : 0 < a) (hb : a ≤ 1+r+r^2) :
        1 ≤ a*2^i ∧ a*2^i ≤ totalW (2^l) r := by
      have q := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      rw [Nat.pow_succ] at q
      have := Nat.pow_pos (by decide : 0 < 2) (n := i)
      exact ⟨Nat.mul_pos ha (Nat.pow_pos (by decide)),by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul (by omega) hb⟩
    unfold weightAt
    split
    · simpa using aux t 1 (by omega) (by decide) (by omega)
    split
    · exact aux _ _ (by omega) h (by omega)
    · exact aux _ _ (by omega) (by omega) (by omega)
  · simp only [weightAt,if_neg (by omega : ¬3*l-1 < l),if_neg (by omega : ¬3*l-1 < 2*l),
      show 3*l-1-2*l = l-1 by omega]

noncomputable def makePlan {k n} (hk : 3 ≤ k) (E : Fin n → Fin n → Bool) : Plan := by
  let m := k*(k-1)
  let l := (n*n).log2+1
  let M := 2^l
  let r := m*M^2+1
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hr : M ≤ r := by
    have := Nat.le_mul_of_pos_left (M^2) hm
    have := Nat.pow_le_pow_right hM (show 1 ≤ 2 by decide)
    rw [Nat.pow_one] at this; unfold r; omega
  have h := weights l r (Nat.succ_pos _) hr
  let ok (i v : Nat) := if hi : i < (Menus.rows k).length then
    decide (v ∈ Menus.menu (Menus.wiring k) E (Menus.rows k)[i]) else false
  refine ⟨layout k n,M,weightAt l r,totalW M r,ok,hm,Menus.evenRows k,hM,
    Nat.mul_pos (by decide) (Nat.succ_pos _),rfl,h.1,h.2.1,h.2.2,?_⟩
  intro i v hv
  unfold ok at hv
  split at hv
  · have e := (Menus.menu_size _ _ _).2 v (of_decide_eq_true hv)
    unfold Menus.R at e
    rw [← Menus.evenRows] at e; exact e
  contradiction

namespace Plan
variable (a : Plan)
theorem Kpos : 0 < a.K := a.defK ▸ Nat.mul_pos a.mpos a.Mpos
theorem Dpos : 0 < a.D := Nat.mul_pos (Nat.pow_pos (by decide))
  (Nat.mul_pos a.Kpos (Nat.lt_of_le_of_lt (Nat.zero_le _) a.small))

theorem room (t : Nat) :
    0 < a.D ∧ 2*a.m ≤ a.D ∧ 64000000*(a.unit*a.m) = a.G ∧
    1000*a.D ≤ a.unit*a.m ∧ a.G ≤ a.gap t ∧ a.gap t ≤ a.U t := by
  have hK : a.m ≤ a.K := a.defK ▸ Nat.le_mul_of_pos_right _ a.Mpos
  have hR : 0 < a.R^3 := Nat.lt_of_le_of_lt (Nat.zero_le _) a.small
  have h := Nat.mul_le_mul (show 2 ≤ 2^(a.J+12) by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a.J+12 by omega))
      (Nat.le_trans hK (Nat.le_mul_of_pos_right a.K hR))
  have hp : a.P ≤ a.unit := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  refine ⟨a.Dpos,h,rfl,Nat.le_trans hp (Nat.le_mul_of_pos_right _ a.mpos),
     Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)),?_⟩
  cases t
  · simp [Layout.U,Layout.gap]; omega
  · rw [Layout.U]; omega

theorem Ustep (t) : a.U (t+1) = a.U t + 100*a.gap t := by rw [Layout.U,Layout.nextGap]

def F : Nat → Nat
  | 0 => 2*a.G-a.G/2
  | t+1 => (F t+a.U (t+1))/2

theorem divisible (t) : 2^(a.J+6) ∣ a.gap t ∧ 2^(a.J+6) ∣ a.U t := by
  have h : 2^(a.J+6) ∣ a.G := by
    refine ⟨1000000*(a.P*a.m),?_⟩
    unfold Layout.G Layout.unit
    rw [Nat.pow_add,show (2:Nat)^6 = 64 by decide,show 64000000 = 64*1000000 by decide]
    ac_rfl
  have d (i) : 2^(a.J+6) ∣ a.gap i := Nat.dvd_trans h (Nat.dvd_mul_left ..)
  refine ⟨d t,?_⟩
  induction t with
  | zero => exact Nat.dvd_trans h (Nat.dvd_mul_left ..)
  | succ t ih => rw [Layout.U]; exact Nat.dvd_add ih (d _)

theorem Fdiv (t : Nat) (ht : t ≤ a.J+2) : 2^(a.J+5-t) ∣ a.F t := by
  induction t with
  | zero =>
    have h : 2^(a.J+6) ∣ a.G := by simpa [Layout.gap] using (a.divisible 0).1
    rw [F,Nat.sub_zero]
    obtain ⟨z,hz⟩ := h
    rw [hz,Nat.pow_succ 2 (a.J+5),Nat.mul_right_comm _ 2 z,
        Nat.mul_div_cancel _ (by decide)]
    exact Nat.dvd_sub (Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)) (Nat.dvd_mul_left ..))
      (Nat.dvd_mul_right ..)
  | succ t ih =>
    have d := Nat.dvd_add (ih (by omega)) (Nat.dvd_trans
      (Nat.pow_dvd_pow 2 (show a.J+5-t ≤ a.J+6 by omega)) (a.divisible (t+1)).2)
    obtain ⟨z,hz⟩ := d
    rw [F,hz,show a.J+5-t = a.J+5-(t+1)+1 by omega,Nat.pow_succ,
      Nat.mul_right_comm _ 2 z,Nat.mul_div_cancel _ (by decide)]
    exact Nat.dvd_mul_right ..

theorem parity (t) : a.gap t % 4 = 0 ∧ a.U t % 4 = 0 := by
  have d : 4 ∣ 2^(a.J+6) := Nat.pow_dvd_pow 2 (show 2 ≤ a.J+6 by omega)
  exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (a.divisible t).1),
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (a.divisible t).2)⟩

theorem F4 (t) (ht : t ≤ a.J+2) : a.F t % 4 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2
    (show 2 ≤ a.J+5-t by omega)) (a.Fdiv _ ht))

theorem avg (t) (ht : t ≤ a.J+1) : 2*a.F (t+1) = a.F t+a.U (t+1) := by
  have := a.F4 t (by omega)
  have := (a.parity (t+1)).2
  rw [F]; omega

theorem age (t) (ht : t ≤ a.J+2) :
    500*a.gap t ≤ 1000*a.U t - 1000*a.F t ∧
    1000*a.U t ≤ 1000*a.F t + 506*a.gap t := by
  induction t with
  | zero =>
    have := a.parity 0
    simp only [F,Layout.U,Layout.gap,Nat.pow_zero,Nat.one_mul] at *
    omega
  | succ t ih =>
    have := ih (by omega)
    have := a.avg t (by omega)
    have := a.room t
    rw [a.Ustep] at *
    rw [Layout.nextGap]; omega

def pitch (t : Nat) := 2^(a.J+2-t)*(250*a.D)
def index (i : Nat) := if i < a.m then i+1 else 99*a.m+i+1
def Y (t i : Nat) := a.F t + a.pitch t * a.index i
def A (i : Nat) := a.Y a.J (a.m+i)
def B (i : Nat) := a.Y a.J i
def X (i : Nat) := a.Y (a.J+2) i

theorem pitch0 : a.pitch 0 = a.unit := by
  unfold pitch Layout.unit Layout.P
  rw [Nat.sub_zero,Nat.pow_add,Nat.mul_assoc]
  have : (2:Nat)^2 * (250*a.D) = 1000*a.D := by omega
  rw [this]
theorem stepPitch (t) (ht : t ≤ a.J+1) : 2*a.pitch (t+1) = a.pitch t := by
  unfold pitch
  rw [show a.J+2-t = a.J+2-(t+1)+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]

theorem stepY (t i) (ht : t ≤ a.J+1) : 2*a.Y (t+1) i = a.Y t i+a.U (t+1) := by
  unfold Y
  rw [Nat.mul_add,← Nat.mul_assoc 2 (a.pitch _),a.stepPitch _ ht,a.avg _ ht]; omega

theorem D4 : a.D % 4 = 0 := by
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2
    (show 2 ≤ a.J+12 by omega)) (Nat.dvd_mul_right ..))

theorem Y4 (t i) (ht : t ≤ a.J+2) : a.Y t i % 4 = 0 := by
  obtain ⟨z,h⟩ := Nat.dvd_of_mod_eq_zero a.D4
  have := a.F4 t ht
  unfold Y pitch
  rw [h,← Nat.mul_assoc 250,Nat.mul_right_comm 250 4 z,
    ← Nat.mul_assoc,Nat.mul_right_comm _ 4]; omega

theorem pitchLo (t) : 250*a.D ≤ a.pitch t :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem offset (t i) (hi : i < 2*a.m) :
    a.F t ≤ a.Y t i ∧ a.Y t i ≤ a.F t + 101*(a.unit*a.m) := by
  have hi' : a.index i ≤ 101*a.m := by unfold index; split <;> omega
  have hp : a.pitch t ≤ a.unit := by
    rw [← a.pitch0]
    unfold pitch
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have := Nat.mul_le_mul hp hi'
  rw [Nat.mul_left_comm a.unit 101] at this
  unfold Y; omega

theorem space (t i j) (h : i < j) : a.Y t i + 250*a.D ≤ a.Y t j := by
  have lt : a.index i < a.index j := by unfold index; (repeat' split) <;> omega
  have := Nat.mul_le_mul_left (a.pitch t) lt
  rw [Nat.mul_succ] at this
  have := a.pitchLo t
  unfold Y; omega

theorem bandY (t i) (ht : t ≤ a.J+1) (hi : i < 2*a.m) :
    100*a.U t + 4974*a.gap t < 100*a.Y (t+1) i ∧
    100*a.Y (t+1) i < 100*a.U t + 4976*a.gap t := by
  have := a.age t (by omega)
  have := a.avg t ht
  have := a.offset (t+1) i hi
  have := a.room t
  rw [a.Ustep] at *; omega

theorem digitFacts (i) (hi : i < a.m) :
    a.digit i = 2*a.M*(i/2)+i%2 ∧ a.digit i < a.K := by
  have h := a.even
  have hM := a.Mpos
  have eq : a.K/a.m = a.M := by rw [a.defK,Nat.mul_div_cancel_left _ a.mpos]
  have bound := Nat.mul_le_mul_left (2*a.M) (show i/2 < a.m/2 by omega)
  rw [Nat.mul_succ,show 2*a.M*(a.m/2) = a.K by
    rw [a.defK,Nat.mul_right_comm,← h]] at bound
  unfold Layout.digit; rw [eq]; omega

theorem digitInj (i j) (hi : i < a.m) (hj : j < a.m)
    (e : a.digit i = a.digit j) : i = j := by
  have mono (x y : Nat) (h : x/2 < y/2) :
      2*a.M*(x/2)+x%2 < 2*a.M*(y/2)+y%2 := by
    have := Nat.mul_le_mul_left (2*a.M) h
    rw [Nat.mul_succ] at this
    have := a.Mpos; omega
  rw [(a.digitFacts _ hi).1,(a.digitFacts _ hj).1] at e
  have : i/2 = j/2 := by
    by_cases h : i/2 < j/2
    · have := mono _ _ h; omega
    by_cases h' : j/2 < i/2
    · have := mono _ _ h'; omega
    omega
  rw [this] at e; omega

def cost (i : Nat) := if i < a.m then 4*a.K-2*a.digit i else a.digit (i-a.m)
def coeff (t : Nat) := 2^(a.J-(t+1))*32*a.wt t
def Z (t i : Nat) := a.U (t+1) - a.coeff t*a.cost i

theorem lastZ (i) : a.Z (a.J-1) i = a.last i := by
  have := a.Jpos
  simp [Z,coeff,cost,Layout.last,Layout.u,a.final,show a.J-1+1=a.J by omega]

theorem costBound (i) (hi : i < 2*a.m) : a.cost i ≤ 4*a.K := by
  unfold cost
  split
  · omega
  have := (a.digitFacts (i-a.m) (by omega)).2; omega

theorem costInj (i j) (hi : i < 2*a.m) (hj : j < 2*a.m)
    (e : a.cost i = a.cost j) : i = j := by
  unfold cost at e
  split at e <;> rename_i p <;> split at e <;> rename_i q
  · have := (a.digitFacts _ p).2
    have := (a.digitFacts _ q).2
    exact a.digitInj i j p q (by omega)
  · have := (a.digitFacts _ p).2
    have := (a.digitFacts (j-a.m) (by omega)).2; omega
  · have := (a.digitFacts _ q).2
    have := (a.digitFacts (i-a.m) (by omega)).2; omega
  have := a.digitInj _ _ (by omega) (by omega) e; omega

theorem budget : 128*(2^a.J*(a.K*a.total)) < a.D ∧
    16*a.R^3 < a.D ∧ 16*(a.K*a.total) < a.D := by
  have hl := Nat.mul_le_mul_left a.K (Nat.le_of_lt a.small)
  have hr := Nat.le_mul_of_pos_left (a.R^3) a.Kpos
  have hu := Nat.le_mul_of_pos_left (a.K*a.R^3) (Nat.pow_pos (by decide : 0 < 2) (n := a.J))
  have := Nat.mul_le_mul_left (2^a.J) hl
  have := a.small
  unfold Layout.D
  rw [Nat.pow_add,Nat.mul_comm (2^a.J) (2^12),Nat.mul_assoc]
  omega

theorem Zband (t i) (ht : t < a.J) (hi : i < 2*a.m) :
    a.U (t+1)-a.D ≤ a.Z t i ∧ a.Z t i ≤ a.U (t+1) ∧
    a.Z t i + a.coeff t*a.cost i = a.U (t+1) := by
  have bd := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_right 32 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le a.J (t+1)))) (a.weight _ ht).2) (a.costBound _ hi)
  rw [show 2^a.J*32*a.total*(4*a.K) = 128*(2^a.J*(a.K*a.total)) by
    rw [show 128 = 32*4 by decide]; ac_rfl] at bd
  have := a.budget
  have := a.room (t+1)
  unfold Z coeff; omega

theorem coeffPos (t) (ht : t < a.J) : 0 < a.coeff t :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) (a.weight _ ht).1

theorem Zinj (t i j) (ht : t < a.J) (hi : i < 2*a.m) (hj : j < 2*a.m)
    (e : a.Z t i = a.Z t j) : i = j := by
  have := a.Zband t i ht hi
  have := a.Zband t j ht hj
  exact a.costInj i j hi hj (Nat.eq_of_mul_eq_mul_left (a.coeffPos t ht) (by omega))

def endU := a.U (a.J+2)
def endG := a.gap (a.J+2)
theorem endEq : a.endU = a.u+10100*a.g ∧ a.endG = 10000*a.g ∧
    a.s = a.endU+100*a.endG+1 := by
  unfold endU endG Layout.u Layout.g Layout.s
  rw [a.Ustep,a.Ustep,Layout.nextGap,Layout.nextGap,Layout.nextGap]; unfold Layout.u Layout.g; omega

def alpha (i v : Nat) := a.A i-16*v
def beta (i v : Nat) := a.X i - 16*(a.K*a.total) + 8*v
def C (i : Nat) := (a.A i+a.s+1)/2+a.beta i 0
def site (i v : Nat) := a.alpha i v + a.s

theorem alpha_age (i v) (hi : i < a.m) (hv : v < a.R^3) :
    a.alpha i v + 16*v = a.A i ∧
    1000*a.alpha i v + 1010*a.endG < 1000*a.endU ∧
    1000*a.endU < 1000*a.alpha i v + 1011*a.endG := by
  have := a.offset a.J (a.m+i) (by omega)
  have := a.age a.J (by omega)
  have := a.room a.J
  have := a.budget
  have e := a.endEq
  unfold Layout.u Layout.g at e
  unfold alpha A; omega

theorem beta_age (i v) (hi : i < a.m) (hv : v < a.R^3) :
    a.beta i v + 16*(a.K*a.total) = a.X i + 8*v ∧
    1000*a.beta i v + 499*a.endG < 1000*a.endU ∧
    1000*a.endU < 1000*a.beta i v + 507*a.endG := by
  have := a.offset (a.J+2) i (by omega)
  have := a.age (a.J+2) (by omega)
  have := a.room (a.J+2)
  have := a.budget
  unfold endG endU beta X; omega

theorem endParity : a.s % 4 = 1 ∧ a.c % 2 = 0 := by
  have := a.parity (a.J+2)
  have e := a.endEq
  unfold endG endU at e; unfold Layout.c; omega

theorem Cband (i) (hi : i < a.m) :
    2*a.endU+48*a.endG < a.C i ∧ a.C i < 2*a.endU+50*a.endG ∧
    a.C i % 2 = 1 ∧ 2*a.C i = a.A i+a.s+1+2*a.beta i 0 := by
  have hv : 0 < a.R^3 := Nat.lt_of_le_of_lt (Nat.zero_le _) a.small
  have h := a.alpha_age i 0 hi hv
  simp only [alpha,Nat.mul_zero,Nat.sub_zero] at h
  have := a.beta_age i 0 hi hv
  have := a.endParity
  have p : a.A i % 4 = 0 := a.Y4 _ _ (by omega)
  have q : a.X i % 4 = 0 := a.Y4 _ _ (by omega)
  have := a.endEq
  have : a.beta i 0 % 2 = 0 := by unfold beta; omega
  unfold C; omega

theorem Cspace (i j) (hi : i < j) (hj : j < a.m) :
    a.C j = a.C i + 750*a.D*(j-i) := by
  have h := (a.Cband i (by omega)).2.2.2
  have h' := (a.Cband j hj).2.2.2
  have hv : 0 < a.R^3 := Nat.lt_of_le_of_lt (Nat.zero_le _) a.small
  have b := (a.beta_age i 0 (by omega) hv).1
  have b' := (a.beta_age j 0 hj hv).1
  have u (z) (hz : z < a.m) : a.A z = a.F a.J + 1000*(a.D*(100*a.m+z+1)) ∧
      a.X z = a.F (a.J+2)+250*(a.D*(z+1)) := by
    simp only [A,X,Y,pitch,index,if_neg (by omega : ¬a.m+z < a.m),if_pos hz,
      show 99*a.m+(a.m+z)+1 = 100*a.m+z+1 by omega,
      show a.J+2-a.J = 2 by omega,Nat.sub_self,Nat.pow_zero,Nat.one_mul,
      Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a.D 100]
    simp only [show (2:Nat)^2 = 4 by rfl,and_true]; omega
  have p := u i (by omega)
  have q := u j hj
  simp only [Nat.mul_add,Nat.mul_one] at p q
  rw [Nat.mul_assoc,Nat.mul_sub]
  have := Nat.mul_le_mul_left a.D (Nat.le_of_lt hi)
  omega

theorem siteBand (i v) (hi : i < a.m) (hv : v < a.R^3) :
    2*a.endU+98*a.endG < a.site i v ∧ a.site i v + 1 < 2*a.endU+100*a.endG ∧
    a.site i v % 4 = 1 := by
  have := a.alpha_age i v hi hv
  have := a.endEq
  have := a.endParity
  have := a.Y4 a.J (a.m+i) (by omega)
  have : a.A i % 4 = 0 := this
  have p := a.room (a.J+2)
  unfold endG at *; unfold site; omega

theorem siteUnique (i j v w) (hi : i < a.m) (hj : j < a.m)
    (hv : v < a.R^3) (hw : w < a.R^3) (e : a.site i v = a.site j w) :
    i = j ∧ v = w := by
  have h := (a.alpha_age i v hi hv).1
  have g := (a.alpha_age j w hj hw).1
  have := a.budget
  unfold site at e
  have sep (x y : Nat) (lt : x < y) : a.A x + 250*a.D ≤ a.A y :=
    a.space _ _ _ (by omega)
  by_cases lt : i < j
  · have := sep i j lt; omega
  by_cases gt : j < i
  · have := sep j i gt; omega
  have : i = j := by omega
  subst j; omega
end Plan
end Visits
