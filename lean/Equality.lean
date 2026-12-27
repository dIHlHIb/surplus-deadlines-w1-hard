import Weigh
/- dIHlHIb. Closing the weighted inequality with the actual terminal comparisons. -/
namespace Visits
open List Path
namespace Plan
variable (a : Plan)
def constantPart := a.U (a.J+1)+2*a.endU

theorem targetTotal (sum : totalTo a.J a.wt = a.total) :
    4*totalTo a.m a.C + a.debt a.J =
      a.amount (a.Y a.J) + a.m*(a.constantPart+2*a.s+2) := by
  have d : a.debt a.J = totalTo a.m (fun _ => 64*(a.K*a.total)) := by
    rw [debt,sum,Nat.sub_self,Nat.pow_zero,Nat.one_mul,sumConst]; ac_rfl
  rw [d,amount,← sumMul,← sumAdd,← sumConst a.m (a.constantPart+2*a.s+2),← sumAdd]
  apply sumEq
  intro i hi
  have := (a.Cband i hi).2.2.2
  have := (a.beta_age i 0 hi (by have := a.small; omega)).1
  have := a.stepY a.J i (by omega)
  have := a.stepY (a.J+1) i (by omega)
  unfold constantPart endU
  simp only [A,X,show a.J+2=a.J+1+1 by rfl] at *; omega

theorem toMenu {i v} (hi : i < a.m) (hv : v ≤ a.K*a.total)
    (site : a.A i-16*v+a.s ∈ a.dips) : a.allowed i v = true := by
  obtain ⟨j,hj,w,h,e⟩ := (a.mem_dips _).mp site
  have hw := a.legal j w h
  have p := (a.alpha_age j w hj hw).1
  have b := a.budget
  have r : 16*v ≤ a.A i := by
    have := a.offset a.J (a.m+i) (by omega)
    have := a.age a.J (by omega)
    have := a.room a.J
    unfold A; omega
  have z (x y) (lt : x < y) : a.A x + 250*a.D ≤ a.A y :=
    a.space _ _ _ (by omega)
  unfold Plan.site at e
  by_cases lt : i < j
  · have := z _ _ lt; omega
  by_cases gt : j < i
  · have := z _ _ gt; omega
  have : j = i := by omega
  subst j
  rw [show v=w by omega]; exact h

variable {a} {ps : List Path}
namespace Routing
variable (g : a.Routing ps)
include g

theorem refreshRanks {t x} (lo : a.J ≤ t) (ht : t ≤ a.J+1) (k : a.Tight t ps)
    (p : ((a.late t ps).map (pos (a.U t))).Perm (series a.m x))
    (b : ∀ i, i < a.m → x i ≤ a.Y t i) :
    ∃ y, ((a.early t ps).map (pos (a.U (t+1)))).Perm (series a.m y) ∧
      (∀ i, i < a.m → y i ≤ a.Y (t+1) i) ∧
      ∀ i, i < a.m → 2*y i ≤ x i + a.U (t+1) := by
  have w : a.width t = a.m := if_neg (by omega : ¬ t < a.J)
  have e : ((a.late t ps).map (pos (a.ceiling t))).Perm (series (a.width t) x) := by
    have q : (a.late t ps).map (pos (a.ceiling t)) = (a.late t ps).map (pos (a.U t)) :=
      map_congr_left (fun p hp => (g.oldRefresh lo ht
        ((g.refreshInput lo ht k).mem_iff.mpr (mem_append_left _ hp))).2)
    rw [q,w]; exact p
  obtain ⟨y,z,bd,q,r,l⟩ := g.rankStep ht k e (by
    intro i hi; rw [w] at hi; have := b _ hi; rw [a.stepY _ _ ht]; omega)
  rw [w] at bd q r l
  refine ⟨y,q,fun i hi => (bd i hi).2,?_⟩
  intro i hi
  obtain ⟨p,hp,v⟩ := mem_map.mp (r.mem_iff.mp (mem_series.mpr ⟨i,hi,rfl⟩))
  have zle : z i ≤ a.U (t+1) := v ▸ ((Window.inL _ _ _).mp hp).2
  exact Nat.le_trans (l i hi) (Nat.add_le_add_left zle _)

theorem finalBounds {x : Nat → Nat} (trace : a.Trace a.J x)
    (p : (front a.u ps).Perm (series a.m x ++ series a.m (fun i => x (a.m+i)))) :
    ((a.lateEnd ps).map (pos a.endU)).Perm (series a.m (fun i => x (a.m+i))) ∧
    4*((a.earlyEnd ps).map (pos a.endU)).sum ≤
      totalTo a.m x + a.m*a.constantPart := by
  obtain ⟨l,k⟩ := g.waitSplit trace p
  constructor
  · have q := (g.endRoles.2.trans g.sameWait.2.symm).map (pos a.endU)
    rw [map_congr_left (fun p hp => g.fixedWait hp :
         ∀ p ∈ a.kept a.J ps, pos a.endU p = pos a.u p)] at q
    exact q.trans k
  obtain ⟨u,e,b,h⟩ := g.refreshRanks (by omega) (by omega) g.tightFirst l
    (fun i hi => (trace.upper i (by omega)).2)
  obtain ⟨v,f,_,r⟩ := g.refreshRanks (by omega) (by omega) g.tightSecond
    ((g.sameWait.1.symm.map _).trans e) b
  rw [sumPerm ((g.endRoles.1.map (pos a.endU)).trans f)]
  change 4*totalTo a.m v ≤ _
  rw [← sumMul,← sumConst a.m a.constantPart,← sumAdd]
  apply sumLe
  intro i hi; have := h i hi; have := r i hi; unfold constantPart endU; rw [show a.J+2=a.J+1+1 by rfl]; omega

theorem earlyTotal :
    totalTo a.m a.C ≤ ((a.earlyEnd ps).map (Path.bill a.endU)).sum := by
  apply domSum (x := (a.earlyEnd ps).map (Path.bill a.endU)) (y := series a.m a.C)
  · rw [length_map,series_len]; exact g.endCounts.1
  intro h
  have hv : 0 < a.endG := by have := a.room (a.J+2); unfold endG; omega
  have b := a.Cband 0 a.mpos
  by_cases low : h < 2*a.endU
  · rw [noneBefore (by
      intro x hx; obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
      have := (g.terminalTests.reach ((Window.inE _ _ _).mp hp).1).1
      simp only [finalWindow] at this; omega)]
    omega
  by_cases high : 2*a.endU+50*a.endG ≤ h
  · rw [full (l := series a.m a.C) (by
      intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx; have := a.Cband i hi; omega),series_len]
    apply Nat.le_trans (le_bound ..)
    rw [length_map]; exact Nat.le_of_eq g.endCounts.1
  have e := g.endCover h (by omega) (by omega) (by intro m; have := a.dipBounds m; omega)
  exact g.terminalTests.firstTest (by simp only [finalWindow]; omega) _ (fun _ _ v => v) _ e

theorem recover (sum : totalTo a.J a.wt = a.total) :
    ∃ d, a.ArrayOK d := by
  obtain ⟨x,trace,prep⟩ := g.traceAtJ
  obtain ⟨late,early⟩ := g.finalBounds trace prep
  obtain ⟨E,T,ep,tp,paired⟩ := g.endPairs
  change (tab a.m E).Perm (a.earlyEnd ps) at ep
  let c (i) := Path.bill a.endU (E i)
  let r (i) := pos a.endU (T i)
  let p (i) := pos a.endU (E i)
  have low : totalTo a.m a.C ≤ totalTo a.m c := by
    have u := g.earlyTotal
    rw [← sumPerm (ep.map (Path.bill a.endU)),tabMap] at u
    exact u
  have rl : totalTo a.m r = totalTo a.m (fun i => x (a.m+i)) := by
    have eq := (tp.map _).trans late
    rw [tabMap] at eq; exact sumPerm eq
  have pl : 4*totalTo a.m p ≤ totalTo a.m x+a.m*a.constantPart := by
    rw [← sumPerm (ep.map (pos a.endU)),tabMap] at early
    exact early
  have endle (i) (hi : i < a.m) : dest a.endU (T i) ≤ a.s := by
    have m := inActive.mp ((Window.inL _ _ _).mp (tabMem tp hi)).1.1
    exact Nat.le_trans (cut m.2).2.2.2.2
      (mem_slots.mp (a.sinkFacts.2.1 _ (g.support m.1).2).1).2
  let right (i) := 4*p i+2*r i+(2*a.s+2)
  have le (i) (hi : i < a.m) : 4*c i ≤ right i := by
    have q := (paired i hi).1
    have := endle i hi
    unfold right p r c; unfold Path.bill at *; omega
  have h := sumLe le
  have eq : totalTo a.m right = 4*totalTo a.m p + 2*totalTo a.m r + a.m*(2*a.s+2) := by
    unfold right; rw [sumAdd,sumAdd,sumMul,sumMul,sumConst]
  have upper : totalTo a.m right ≤ a.amount x + a.m*(a.constantPart+2*a.s+2) := by
    rw [eq,rl,amount,sumAdd,sumMul,Nat.add_assoc a.constantPart,Nat.mul_add a.m a.constantPart]; omega
  have left : totalTo a.m (fun i => 4*c i) = 4*totalTo a.m c := sumMul ..
  have target := a.targetTotal sum
  have cost := trace.exact
  obtain ⟨d,hd,actual⟩ := cost.2 (by omega)
  have sharp := sumTight le (by omega)
  have paid (i) (hi : i < a.m) : r i+a.s ∈ a.dips := by
    have m := paired i hi
    have := endle i hi
    have v := sharp i hi
    have eq : 2*dest a.endU (E i) = Path.bill a.endU (T i)+1 ∧
        Path.bill a.endU (T i) = r i+a.s := by
      unfold right p r c at *
      unfold Path.bill at *; omega
    rw [← eq.2]; exact m.2.1 eq.1
  refine ⟨d,hd,?_⟩
  intro i hi
  have value : x (a.m+i)+16*a.dot d i = a.A i := by
    simpa [dot,A] using actual i hi
  have lim : a.dot d i ≤ a.K*a.total := by
    rw [← sum,← sumMul]
    apply sumLe
    intro j hj
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (a.digitSmall hd hj hi))
  apply a.toMenu hi lim
  have q := (tp.map _).trans late
  rw [tabMap] at q
  obtain ⟨j,hj,e⟩ := mem_series.mp (q.mem_iff.mpr (mem_series.mpr ⟨i,hi,rfl⟩))
  rw [show a.A i-16*a.dot d i=r j by unfold r; omega]
  exact paid j hj

end Routing
end Plan
end Visits
