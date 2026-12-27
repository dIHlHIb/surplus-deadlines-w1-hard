import Reduction
/- dIHlHIb. Witnesses on the complete graph with three vertices. -/
namespace Visits
open List Path

theorem completeThree : ∃ ps, triPlan.Routing ps ∧
    (triPlan.entering 0 ps).length = 24 ∧
    (triPlan.early 0 ps).length = 12 ∧ (triPlan.late 0 ps).length = 12 ∧
    triPlan.kept 0 ps = [] ∧
    (triPlan.kept triPlan.J ps).length = 6 ∧
    (triPlan.kept (triPlan.J+1) ps).length = 6 ∧
    (triPlan.earlyEnd ps).length = 6 ∧ (triPlan.lateEnd ps).length = 6 ∧
    ∃ d, triPlan.ArrayOK d := by
  obtain ⟨ps,g⟩ := triPlan.paths.mp triangleSchedule
  have pos := triPlan.Jpos
  have k := g.noRetention _ pos
  have d := g.divide (by omega) k.1
  have h := g.divide (by omega) g.tightFirst
  have v := g.divide (by omega) g.tightSecond
  have s : (triPlan.entering triPlan.J ps).length = triPlan.sizeIn triPlan.J :=
    g.input _ (by omega)
  have s' : (triPlan.entering (triPlan.J+1) ps).length = triPlan.sizeIn (triPlan.J+1) :=
    g.input _ (by omega)
  have init : (triPlan.entering 0 ps).length = triPlan.sizeIn 0 := g.input 0 (by omega)
  have m : triPlan.m = 6 := rfl
  simp only [Plan.sizeIn,Plan.width,if_pos pos,if_neg (by omega : ¬triPlan.J < triPlan.J),
    if_neg (by omega : ¬triPlan.J+1 < triPlan.J),m] at init s s' d h v
  exact ⟨ps,g,init,by omega,by omega,k.2,by omega,by omega,
    g.endCounts.1,g.endCounts.2.1,g.recover (weightSum _ _)⟩

example : ∃ x, triPlan.Trace triPlan.J x ∧ triPlan.encodeA triPlan.J x := by
  obtain ⟨ps,g⟩ := triPlan.paths.mp triangleSchedule
  obtain ⟨d,h⟩ := g.recover (weightSum _ _)
  -- Exhibit the exact intended values, independently of any extra moves.
  have sum : totalTo triPlan.J triPlan.wt = triPlan.total := weightSum _ _
  have trace (t) (ht : t ≤ triPlan.J) : triPlan.Trace t (triPlan.valueAt d t) := by
    induction t with
    | zero =>
      have e : triPlan.valueAt d 0 = triPlan.Y 0 := by
        funext i; simp [Plan.valueAt,Plan.loss,Plan.bill,totalTo]
      rw [e]; exact .base
    | succ t ih =>
      refine .step ht (ih (by omega)) ?_ (triPlan.chosenPerm d h.1 t ht) ?_
      · intro i hi
        have := triPlan.valueBounds d h.1 sum (t+1) i ht hi; omega
      intro i hi
      exact Nat.le_of_eq (triPlan.valueStep d h.1 sum t i ht hi).symm
  refine ⟨_,trace _ (Nat.le_refl _),d,h.1,?_⟩
  intro i hi
  have e := (triPlan.valueBounds d h.1 sum triPlan.J (triPlan.m+i) (by omega) (by omega)).1
  rw [(triPlan.finalLoss d h.1 sum i hi).1] at e
  simpa [Plan.dot] using e
#print axioms completeThree
end Visits
