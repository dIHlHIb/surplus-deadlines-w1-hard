import Propagation
/- dIHlHIb. Nonnegative integer sums. The endpoint split is forced by
   comparing the two equal-sized halves with the threshold between types. -/
namespace Visits
open List

theorem sumPerm {l r : List Nat} (e : l.Perm r) : l.sum = r.sum := by
  induction e with
  | nil => rfl
  | cons x h ih => rw [sum_cons,sum_cons,ih]
  | swap x y l => simp only [sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem sumConst (n c) : totalTo n (fun _ => c) = n*c := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumMore,ih,Nat.succ_mul]

theorem sumTight {n : Nat} {f g : Nat → Nat} (le : ∀ i, i < n → f i ≤ g i)
    (e : totalTo n g ≤ totalTo n f) : ∀ i, i < n → f i = g i := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have p (i) (hi : i < n) := le i (by omega)
    have := sumLe p
    have := le n (by omega)
    rw [sumMore,sumMore] at e
    intro i hi
    by_cases eq : i=n
    · subst i; omega
    exact ih p (by omega) _ (by omega)

theorem mapSumLe {α : Type} {l : List α} {f g : α → Nat}
    (e : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [map_cons,map_cons,sum_cons,sum_cons]
    exact Nat.add_le_add (e _ (mem_cons_self ..)) (ih (fun i hi => e _ (mem_cons_of_mem _ hi)))

theorem domSum {x y : List Nat} (len : x.length = y.length)
    (h : ∀ i, leCount x i ≤ leCount y i) : y.sum ≤ x.sum := by
  obtain ⟨l,hx,hy,le⟩ := dominate id len (by simpa using h)
  rw [← sumPerm hx,← sumPerm hy]; exact mapSumLe le

theorem capSmall (n b : Nat) (x : Nat → Nat) :
    totalTo n (fun i => min (x i) b) ≤ n*b := by
  rw [← sumConst]; exact sumLe (fun _ _ => Nat.min_le_right ..)

theorem bestHalf {n} {f g : Nat → Nat} (perm : (series (2*n) f).Perm (series (2*n) g))
    {b} (low : ∀ i, i < n → g i < b) (high : ∀ i, i < n → b ≤ g (n+i)) :
    totalTo n (fun i => f (n+i)) ≤ totalTo n (fun i => g (n+i)) ∧
    (totalTo n (fun i => g (n+i)) ≤ totalTo n (fun i => f (n+i)) →
      (series n (fun i => f (n+i))).Perm (series n (fun i => g (n+i)))) := by
  have sum := sumPerm perm
  change totalTo (2*n) f = totalTo (2*n) g at sum
  rw [Nat.two_mul,sumSplit,sumSplit n n g] at sum
  have q := sumPerm (perm.map (fun x => min x b))
  simp only [series,map_map,Function.comp_def] at q
  change totalTo (2*n) (fun i => min (f i) b) = totalTo (2*n) (fun i => min (g i) b) at q
  rw [Nat.two_mul,sumSplit,sumSplit n n (fun i => min (g i) b),
    sumEq (f := fun i => min (g i) b) (g := g) (by intro i hi; exact Nat.min_eq_left (Nat.le_of_lt (low i hi))),
    sumEq (f := fun i => min (g (n+i)) b) (g := fun _ => b)
      (by intro i hi; exact Nat.min_eq_right (high i hi))] at q
  have l := sumLe (n := n) (f := fun i => min (f i) b) (g := f) (fun _ _ => Nat.min_le_left ..)
  have h := capSmall n b (fun i => f (n+i))
  rw [← sumConst] at h
  refine ⟨by omega,?_⟩
  intro mx
  have ge := sumTight (n := n) (f := fun i => min (f (n+i)) b) (g := fun _ => b)
    (fun _ _ => Nat.min_le_right ..) (by omega)
  rw [Nat.two_mul,seriesPlus,seriesPlus n n g] at perm
  have p := perm_append_comm.trans perm
  have z := p.filter (fun x => decide (b ≤ x))
  have all : (series n (fun i => f (n+i))).filter (fun x => decide (b ≤ x)) =
      series n (fun i => f (n+i)) := by
    apply filter_eq_self.mpr
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have g : min (f (n+i)) b = b := ge i hi; exact decide_eq_true (by omega)
  have all' : (series n (fun i => g (n+i))).filter (fun x => decide (b ≤ x)) =
      series n (fun i => g (n+i)) := by
    apply filter_eq_self.mpr
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx; exact decide_eq_true (high i hi)
  have no : (series n g).filter (fun x => decide (b ≤ x)) = [] := by
    apply filter_eq_nil_iff.mpr
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx; simp [low i hi]
  rw [filter_append,filter_append,all,all',no,nil_append] at z
  have k := z.length_eq
  rw [length_append,series_len,series_len] at k
  rw [length_eq_zero_iff.mp (by omega : ((series n f).filter (fun x => decide (b ≤ x))).length = 0),
    append_nil] at z; exact z

namespace Plan
variable (a : Plan)

def amount (x : Nat → Nat) := totalTo a.m (fun i => x i+2*x (a.m+i))
def debt (t : Nat) := 2^(a.J-t)*64*(a.m*a.K*totalTo t a.wt)
def encodeA (t) (x : Nat → Nat) :=
  ∃ d, a.columns d ∧ ∀ i, i < a.m →
    x (a.m+i) + 2^(a.J-t)*16*totalTo t (fun b => a.wt b*d b i) = a.Y t (a.m+i)

theorem amountFull (x) : a.amount x = totalTo (2*a.m) x + totalTo a.m (fun i => x (a.m+i)) := by
  rw [amount,sumAdd,sumMul,Nat.two_mul a.m,sumSplit]; omega

theorem types (t) (ht : t < a.J) :
    (∀ i, i < a.m → a.Z t i < a.U (t+1) - a.coeff t*a.K) ∧
    (∀ i, i < a.m → a.U (t+1) - a.coeff t*a.K ≤ a.Z t (a.m+i)) := by
  constructor
  · intro i hi
    have x := (a.digitFacts i hi).2
    have c : a.K < a.cost i := by rw [cost,if_pos hi]; omega
    have z := Nat.mul_le_mul_left (a.coeff t) c
    rw [Nat.mul_succ] at z
    have := a.coeffPos _ ht; have := a.Zband t i ht (by omega); omega
  intro i hi
  have c : a.cost (a.m+i) ≤ a.K := by
    rw [cost,if_neg (by omega : ¬a.m+i < a.m),Nat.add_sub_cancel_left]
    exact Nat.le_of_lt (a.digitFacts i hi).2
  have := Nat.mul_le_mul_left (a.coeff t) c
  have := a.Zband t (a.m+i) ht (by omega); omega

theorem splitBest {t z} (ht : t < a.J)
    (p : (series (2*a.m) z).Perm (series (2*a.m) (a.Z t))) :
    a.amount z ≤ a.amount (a.Z t) ∧
    (a.amount (a.Z t) ≤ a.amount z → ∃ d, (series a.m d).Perm (series a.m a.digit) ∧
      ∀ i, i < a.m → z (a.m+i) + a.coeff t*d i = a.U (t+1)) := by
  have total : totalTo (2*a.m) z = totalTo (2*a.m) (a.Z t) := sumPerm p
  obtain ⟨b,h⟩ := bestHalf p (a.types t ht).1 (a.types t ht).2
  rw [amountFull,amountFull,total]
  refine ⟨by omega,?_⟩
  intro ge
  let f (v) := (a.U (t+1)-v)/a.coeff t
  have d (i) (hi : i < a.m) : a.Z t (a.m+i) + a.coeff t*a.digit i = a.U (t+1) := by
    have q := (a.Zband t (a.m+i) ht (by omega)).2.2
    rw [cost,if_neg (by omega : ¬a.m+i < a.m),Nat.add_sub_cancel_left] at q; exact q
  have v (i) (hi : i < a.m) : f (a.Z t (a.m+i)) = a.digit i := by
    have := d i hi
    unfold f
    rw [show a.U (t+1)-a.Z t (a.m+i)=a.coeff t*a.digit i by omega,
      Nat.mul_div_cancel_left _ (a.coeffPos _ ht)]
  have eq := h (by omega)
  refine ⟨fun i => f (z (a.m+i)),?_,?_⟩
  · have q := eq.map f
    rw [show (series a.m (fun i => a.Z t (a.m+i))).map f = series a.m a.digit by
      unfold series; rw [map_map]; exact map_congr_left (fun i hi => v _ (mem_range.mp hi))] at q
    simpa only [series,map_map,Function.comp_def] using q
  intro i hi
  obtain ⟨j,hj,e⟩ := mem_series.mp (eq.mem_iff.mp (mem_series.mpr ⟨i,hi,rfl⟩))
  dsimp only; rw [← e,v _ hj]; exact d j hj

theorem amountAdd (x y : Nat → Nat) :
    a.amount (fun i => x i+y i) = a.amount x+a.amount y := by
  unfold amount
  rw [← sumAdd]
  apply sumEq; intro i _; dsimp only; omega

theorem amountTwice (x : Nat → Nat) :
    a.amount (fun i => 2*x i) = 2*a.amount x := by
  simp only [Nat.two_mul,amountAdd]

theorem amountMono {x y : Nat → Nat} (p : ∀ i, i < 2*a.m → x i ≤ y i) :
    a.amount x ≤ a.amount y ∧ (a.amount y ≤ a.amount x → ∀ i, i < 2*a.m → x i = y i) := by
  have q (i) (hi : i < a.m) : x i+2*x (a.m+i) ≤ y i+2*y (a.m+i) := by
    have := p i (by omega); have := p (a.m+i) (by omega); omega
  refine ⟨sumLe q,?_⟩
  intro e i hi
  have r := sumTight q e
  by_cases h : i < a.m
  · have := r i h; have := p i hi; have := p (a.m+i) (by omega); omega
  have v := r (i-a.m) (by omega)
  rw [show a.m+(i-a.m)=i by omega] at v
  have := p (i-a.m) (by omega); have := p i hi; omega

theorem payStep (t) (ht : t < a.J) :
    2*a.amount (a.Y (t+1)) + a.debt t =
      a.amount (a.Y t) + a.amount (a.Z t) + 2*a.debt (t+1) := by
  have u : 2*a.amount (a.Y (t+1)) =
      a.amount (a.Y t) + totalTo a.m (fun _ => 3*a.U (t+1)) := by
    rw [← amountTwice,amount,amount,← sumAdd]
    apply sumEq; intro i _
    have := a.stepY t i (by omega)
    have := a.stepY t (a.m+i) (by omega); omega
  have v : a.amount (a.Z t) + a.m * (a.coeff t*(4*a.K)) =
      totalTo a.m (fun _ => 3*a.U (t+1)) := by
    rw [← sumConst,amount,← sumAdd]
    apply sumEq; intro i hi
    have e := (a.Zband t i ht (by omega)).2.2
    have f := (a.Zband t (a.m+i) ht (by omega)).2.2
    rw [cost,if_pos hi] at e
    rw [cost,if_neg (by omega : ¬a.m+i < a.m),Nat.add_sub_cancel_left] at f
    have := (a.digitFacts i hi).2
    have g : a.coeff t*(4*a.K) =
        a.coeff t*(4*a.K-2*a.digit i) + 2*(a.coeff t*a.digit i) := by
      rw [Nat.mul_left_comm 2,← Nat.mul_add,show 4*a.K-2*a.digit i+2*a.digit i=4*a.K by omega]
    omega
  have k : 2*a.debt (t+1) = a.debt t+a.m * (a.coeff t*(4*a.K)) := by
    unfold debt coeff
    rw [sumMore,show a.J-t=a.J-(t+1)+1 by omega,Nat.pow_succ]
    simp only [Nat.mul_add]
    congr 1
    · ac_rfl
    rw [show 64 = 2*32 by decide,show 4=2*2 by decide]
    ac_rfl
  omega

theorem Trace.exact {a : Plan} {t x} (h : a.Trace t x) :
    a.amount x+a.debt t ≤ a.amount (a.Y t) ∧
    (a.amount (a.Y t) ≤ a.amount x+a.debt t → a.encodeA t x) := by
  induction h with
  | base =>
    refine ⟨by simp [debt],fun _ => ⟨fun _ => a.digit,fun _ _ => Perm.refl _,?_⟩⟩
    intro i _; simp
  | @step t x y z ht pre bd p le ih =>
    have r := a.payStep _ ht
    have s := a.splitBest ht p
    have q := a.amountMono (x := fun i => 2*y i) (y := fun i => x i+z i) le
    rw [amountTwice,amountAdd] at q
    refine ⟨by omega,?_⟩
    intro eq
    obtain ⟨d,h,rep⟩ := ih.2 (by omega)
    obtain ⟨c,perm,e⟩ := s.2 (by omega)
    let d' (j i) := if j=t then c i else d j i
    refine ⟨d',?_,?_⟩
    · intro j hj
      by_cases g : j=t
      · simpa [d',g] using perm
      simpa [d',g] using h j hj
    intro i hi
    have past : totalTo t (fun j => a.wt j*d' j i) = totalTo t (fun j => a.wt j*d j i) := by
      exact sumEq (fun j hj => by simp [d',show j ≠ t by omega])
    have v := q.2 (by omega) (a.m+i) (by omega)
    have u := a.stepY t (a.m+i) (by omega)
    have p' := rep i hi
    have z' := e i hi
    have cost :
        2*(2^(a.J-(t+1))*16*totalTo (t+1) (fun j => a.wt j*d' j i)) =
        2^(a.J-t)*16*totalTo t (fun j => a.wt j*d j i) + a.coeff t*c i := by
      rw [sumMore,past,show d' t i=c i by simp [d'],show a.J-t=a.J-(t+1)+1 by omega,
        Nat.pow_succ,Nat.mul_add,Nat.mul_add,coeff,show 32=2*16 by decide]
      congr 1 <;> ac_rfl
    dsimp only at v; omega
end Plan
end Visits
