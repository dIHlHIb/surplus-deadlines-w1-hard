import Advance
/- dIHlHIb. Integer displacements, including the two final halvings. -/
namespace Visits
open List
theorem sumLe {n f g} (e : ∀ i, i < n → f i ≤ g i) :
    totalTo n f ≤ totalTo n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumMore,sumMore]
    exact Nat.add_le_add (ih (by intro i hi; apply e; omega)) (e _ (by omega))

theorem sumMono {m n} (f) (h : m ≤ n) : totalTo m f ≤ totalTo n f := by
  rw [show n=m+(n-m) by omega,sumSplit]; omega

namespace Plan
variable (a : Plan) (d : Nat → Nat → Nat)
def debit (t i : Nat) :=
  if i < a.m then 4*a.K-2*d t i else d t (i-a.m)
def bill (t i : Nat) := totalTo t (fun j => a.wt j*a.debit d j i)
def chosen (t i : Nat) := a.U (t+1)-a.coeff t * a.debit d t i
def loss (t i : Nat) := 2^(a.J-t)*16*a.bill d t i
def valueAt (t i : Nat) := a.Y t i-a.loss d t i

theorem chosenPerm (h : a.columns d) (t) (ht : t < a.J) :
    (series (2*a.m) (a.chosen d t)).Perm (series (2*a.m) (a.Z t)) := by
  let f (z : Nat) := a.U (t+1)-a.coeff t*(4*a.K-2*z)
  let g (z : Nat) := a.U (t+1)-a.coeff t*z
  have eq (k : Nat → Nat) :
      series (2*a.m) (fun i => if i < a.m then f (k i) else g (k (i-a.m))) =
        (series a.m k).map f ++ (series a.m k).map g := by
    rw [Nat.two_mul,seriesPlus]
    simp only [series,map_map,Function.comp_def]
    congr 1
    · exact map_congr_left (by intro i hi; simp [mem_range.mp hi])
    exact map_congr_left (by intro i hi; simp [Nat.add_sub_cancel_left,show ¬ a.m+i < a.m by omega])
  have p := ((h t ht).map f).append ((h t ht).map g)
  rw [← eq,← eq] at p
  have x : a.chosen d t = (fun i => if i < a.m then f (d t i) else g (d t (i-a.m))) := by
    funext i; unfold chosen debit; split <;> rfl
  have y : a.Z t = (fun i => if i < a.m then f (a.digit i) else g (a.digit (i-a.m))) := by
    funext i; unfold Z cost; split <;> rfl
  rw [x,y]; exact p

theorem chooseBounds (h : a.columns d) (t i) (ht : t < a.J) (hi : i < 2*a.m) :
    a.U (t+1)-a.D ≤ a.chosen d t i ∧ a.chosen d t i ≤ a.U (t+1) ∧
    a.chosen d t i + a.coeff t * a.debit d t i = a.U (t+1) := by
  obtain ⟨j,hj,eq⟩ := mem_series.mp ((a.chosenPerm _ h t ht).mem_iff.mp
    (mem_series.mpr ⟨i,hi,rfl⟩))
  have := a.Zband _ _ ht hj
  have := a.room (t+1)
  unfold chosen at *; omega

theorem lossBound (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (t i) (ht : t ≤ a.J) (hi : i < 2*a.m) : a.loss d t i < a.D := by
  have lim : a.bill d t i ≤ 4*a.K*a.total := by
    rw [← sum,← sumMul]
    apply Nat.le_trans _ (sumMono _ ht)
    apply sumLe
    intro j hj
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul_right
    unfold debit
    split
    · omega
    have := a.digitSmall h (show j < a.J by omega) (show i-a.m < a.m by omega); omega
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_right 16
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show a.J-t ≤ a.J by omega))) lim
  rw [show 2^a.J*16*(4*a.K*a.total) = 64*(2^a.J*(a.K*a.total)) by
    rw [show 64 = 16*4 by decide]; ac_rfl] at hh
  have := a.budget; unfold loss; omega

theorem valueBounds (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (t i) (ht : t ≤ a.J) (hi : i < 2*a.m) :
    a.valueAt d t i + a.loss d t i = a.Y t i ∧
    a.valueAt d t i ≤ a.U t ∧ a.Y t i ≤ a.valueAt d t i+a.D := by
  have := a.lossBound _ h sum _ _ ht hi
  have := a.room t
  have := a.offset t _ hi
  have := a.age t (by omega)
  unfold valueAt; omega

theorem valueStep (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (t i) (ht : t < a.J) (hi : i < 2*a.m) :
    a.valueAt d t i + a.chosen d t i = 2*a.valueAt d (t+1) i := by
  have l : 2*a.loss d (t+1) i = a.loss d t i + a.coeff t * a.debit d t i := by
    unfold loss bill coeff
    rw [sumMore,Nat.mul_add,Nat.mul_add,show a.J-t=a.J-(t+1)+1 by omega,Nat.pow_succ]
    congr 1
    · ac_rfl
    rw [show 32 = 2*16 by decide]
    ac_rfl
  have := a.stepY t i (by omega)
  have := a.chooseBounds _ h t i ht hi
  have := a.valueBounds _ h sum t i (by omega) hi
  have := a.valueBounds _ h sum (t+1) i ht hi
  omega

theorem finalLoss (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (i) (hi : i < a.m) :
    a.loss d a.J (a.m+i) = 16*a.dot d i ∧
    a.loss d a.J i + 32*a.dot d i = 64*(a.K*a.total) := by
  have s : a.bill d a.J (a.m+i) = a.dot d i := by
    apply sumEq
    intro t _
    simp [debit,show ¬ a.m+i < a.m by omega,Nat.add_sub_cancel_left]
  have b : a.bill d a.J i + 2*a.dot d i = 4*a.K*a.total := by
    unfold bill dot
    rw [← sum,← sumMul,← sumAdd,← sumMul]
    apply sumEq
    intro t ht
    have := a.digitSmall h ht hi
    rw [debit,if_pos hi,Nat.mul_left_comm 2,← Nat.mul_add,
      show 4*a.K-2*d t i+2*d t i = 4*a.K by omega,Nat.mul_comm]
  simp only [loss,Nat.sub_self,Nat.pow_zero,Nat.one_mul,s,Nat.mul_assoc] at *
  exact ⟨True.intro,by omega⟩

-- t = J, J+1 or J+2. The B row alone is refreshed.
def restLoss (t i : Nat) := 2^(a.J+2-t)*4*a.bill d a.J i
def freshVal (t i : Nat) := a.Y t i - a.restLoss d t i
theorem freshStart : a.freshVal d a.J = a.valueAt d a.J := by
  funext i
  simp [freshVal,valueAt,restLoss,loss,show a.J+2-a.J = 2 by omega]

theorem freshBounds (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (t i) (lo : a.J ≤ t) (ht : t ≤ a.J+2) (hi : i < a.m) :
    a.freshVal d t i + a.restLoss d t i = a.Y t i ∧
    a.freshVal d t i ≤ a.U t ∧ a.Y t i ≤ a.freshVal d t i+a.D := by
  have b := a.lossBound _ h sum a.J i (by omega) (by omega)
  simp only [loss,Nat.sub_self,Nat.pow_zero,Nat.one_mul] at b
  have q : 2^(a.J+2-t)*4 ≤ 16 := by
    have : 2^(a.J+2-t) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have := Nat.mul_le_mul_right (a.bill d a.J i) q
  have := a.room t
  have := a.offset t i (by omega)
  have := a.age t ht
  unfold freshVal restLoss; omega

theorem refreshStep (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (t i) (lo : a.J ≤ t) (ht : t ≤ a.J+1) (hi : i < a.m) :
    a.freshVal d t i + a.U (t+1) = 2*a.freshVal d (t+1) i := by
  have l : 2*a.restLoss d (t+1) i = a.restLoss d t i := by
    unfold restLoss
    rw [show a.J+2-t=a.J+2-(t+1)+1 by omega,Nat.pow_succ]
    ac_rfl
  have := a.stepY t i ht
  have := a.freshBounds _ h sum t i lo (by omega) hi
  have := a.freshBounds _ h sum (t+1) i (by omega) (by omega) hi
  omega

theorem atTerminal (h : a.ArrayOK d) (sum : totalTo a.J a.wt = a.total)
    (i) (hi : i < a.m) :
    a.valueAt d a.J (a.m+i) = a.alpha i (a.dot d i) ∧
    a.freshVal d (a.J+2) i = a.beta i (a.dot d i) := by
  have e := a.finalLoss _ h.1 sum i hi
  have b := (a.freshBounds _ h.1 sum (a.J+2) i (by omega) (by omega) hi).1
  have := (a.beta_age _ _ hi (a.legal _ _ (h.2 _ hi))).1
  constructor
  · rw [valueAt,e.1]; rfl
  simp only [loss,restLoss,Nat.sub_self,Nat.pow_zero,Nat.one_mul,X] at *; omega
end Plan
end Visits
