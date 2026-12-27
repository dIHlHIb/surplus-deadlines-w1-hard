import Refreshes
/- dIHlHIb. Carry the age bound back across the two refreshes and all J generations. -/
namespace Visits
open List Path
namespace Plan
variable (a : Plan)
def earlyEnd (ps) := a.finalWindow.early (active a.endU ps)
def lateEnd (ps) := a.finalWindow.late (active a.endU ps)
variable {a} {ps : List Path}
namespace Routing
variable (g : a.Routing ps)
include g

theorem endRoles :
    (a.earlyEnd ps).Perm (a.early (a.J+1) ps) ∧
    (a.lateEnd ps).Perm (a.kept (a.J+1) ps) := by
  have k := g.tightSecond
  have p := g.refreshOutput (by omega) (by omega) k
  have s := a.finalWindow.parts (active a.endU ps)
  rw [length_eq_zero_iff.mp g.endCounts.2.2.1,append_nil] at s
  have e : (a.earlyEnd ps ++ a.lateEnd ps).Perm
      (a.early (a.J+1) ps ++ a.kept (a.J+1) ps) := s.trans p
  let b := a.U (a.J+1)+3*a.gap (a.J+1)
  have eq : a.endU = a.U (a.J+1)+100*a.gap (a.J+1) := a.Ustep _
  have eg : a.endG = 100*a.gap (a.J+1) := a.nextGap _
  have r := a.room (a.J+1)
  have all (q) (hq : q ∈ active a.endU ps) :
      2*pos a.endU q ≤ b+a.endU := by
    rcases mem_append.mp (p.mem_iff.mp hq) with m|m
    · have := (g.maxSimple (by omega) k m).2
      have := a.ceilBand (a.J+1)
      unfold b; change 2*pos (a.U (a.J+1+1)) q ≤ _ + a.U (a.J+1+1); omega
    have h := (a.entryLemmas (by omega) m).2.2
    change pos a.endU q ≤ b at h; unfold b at *; omega
  apply selectPaths e _ (fun p => decide (b < pos a.endU p))
  · intro p hp
    obtain ⟨E,T,hx,hy,age⟩ := g.ageBound
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (hx.mem_iff.mpr hp)
    have ih := mem_range.mp hi
    have := (age i ih).2
    have := all _ ((Window.inL _ _ _).mp (tabMem hy ih)).1.1
    exact decide_eq_true (by unfold b at *; omega)
  · intro q m; exact decide_eq_false (Nat.not_lt_of_ge (a.entryLemmas (by omega) m).2.2)
  exact g.endCounts.1.trans ((g.divide (by omega) k).1.trans (by simp [width, show ¬a.J+1 < a.J by omega])).symm

theorem fixedWait {p} (m : p ∈ a.kept a.J ps) :
    pos a.endU p = pos a.u p := by
  have k := g.sameWait.2.mem_iff.mp m
  have b := (a.entryLemmas (by omega) m).1
  have h := (g.refreshInput (by omega) (by omega) g.tightFirst).mem_iff.mpr
    (mem_append_right _ m)
  exact (a.entryLemmas (by omega) k).2.1.trans
    ((g.oldRefresh (by omega) (by omega) b).2.trans
      ((a.entryLemmas (by omega) m).2.1.trans
        (g.oldRefresh (by omega) (by omega) h).2))

theorem twiceMax {B} (mx : ∀ p ∈ active a.u ps, pos a.u p ≤ B)
    {p} (hp : p ∈ a.earlyEnd ps) :
    4*pos a.endU p ≤ B+a.U (a.J+1)+2*a.endU := by
  have one {p} (m : p ∈ a.early a.J ps) :
      2*pos (a.U (a.J+1)) p ≤ B+a.U (a.J+1) := by
    refine (g.maxOut (by omega) g.tightFirst ?_ m).2
    intro q hq
    have e := (g.refreshInput (by omega) (by omega) g.tightFirst).mem_iff.mpr
      (mem_append_left _ hq)
    rw [(g.oldRefresh (by omega) (by omega) e).2]
    exact mx q e
  have two (q) (hq : q ∈ a.late (a.J+1) ps) :
      pos (a.ceiling (a.J+1)) q ≤ (B+a.U (a.J+1))/2 := by
    have e := (g.refreshInput (by omega) (by omega) g.tightSecond).mem_iff.mpr
      (mem_append_left _ hq)
    rw [(g.oldRefresh (by omega) (by omega) e).2]
    have := one (g.sameWait.1.mem_iff.mpr hq); omega
  have h := (g.maxOut (by omega) g.tightSecond two (g.endRoles.1.mem_iff.mp hp)).2
  change 4*pos (a.U (a.J+1+1)) p ≤ B+a.U (a.J+1)+2*a.U (a.J+1+1); omega

theorem retainedBound {B} (mx : ∀ p ∈ active a.u ps, pos a.u p ≤ B)
    {p} (hp : p ∈ a.kept a.J ps) :
    2*a.A 0 + a.B 0 ≤ 2*pos a.u p + B + 64*(a.K*a.total) := by
  obtain ⟨E,T,e,t,age⟩ := g.ageBound
  have m := g.endRoles.2.mem_iff.mpr (g.sameWait.2.mem_iff.mp hp)
  obtain ⟨i,hi,rfl⟩ := mem_map.mp (t.mem_iff.mpr m)
  have h := mem_range.mp hi
  have b := (age i h).1
  rw [g.fixedWait hp] at b
  have := g.twiceMax mx (tabMem e h)
  have x : 4*a.X 0 = a.B 0+a.U (a.J+1)+2*a.endU := by
    have := a.stepY a.J 0 (by omega)
    have := a.stepY (a.J+1) 0 (by omega)
    change 4*a.Y (a.J+1+1) 0 = a.Y a.J 0+a.U (a.J+1)+2*a.U (a.J+1+1); omega
  have := (a.beta_age 0 0 a.mpos (by have := a.small; omega)).1
  omega

theorem recent : ∀ p ∈ active a.u ps, a.u < pos a.u p + a.g := by
  intro p hp
  have r := a.room a.J
  have e : 0 < a.g := by unfold Layout.g; omega
  rcases mem_append.mp ((g.refreshInput (by omega) (by omega) g.tightFirst).mem_iff.mp hp) with h|h
  · have := g.refreshLate (by omega) (by omega) g.tightFirst h
    unfold Layout.u Layout.g; omega
  have b := g.retainedBound (B := a.u) (fun _ m => (cut (inActive.mp m).2).2.2.1) h
  have m := a.mpos
  have := a.offset a.J a.m (by omega)
  have := a.offset a.J 0 (by omega)
  have := a.age a.J (by omega)
  have := a.budget
  simp only [A,B,Nat.add_zero,Layout.u,Layout.g] at *; omega

theorem genRecent {t} (ht : t < a.J) (k : a.Tight t ps) :
    ∀ p ∈ active (a.U t) ps, a.U t < pos (a.U t) p + a.gap t := by
  have h := g.divide (by omega) k
  have u : (a.entering t ps).length = a.sizeIn t := g.input _ (by omega)
  have z : a.kept t ps = [] := by
    simp only [sizeIn,width,if_pos ht] at h u
    exact length_eq_zero_iff.mp (by omega)
  have e := (a.window t).parts (a.entering t ps)
  change (a.early t ps ++ a.late t ps ++ a.kept t ps).Perm (a.entering t ps) at e
  rw [z,append_nil] at e
  have c : a.ceiling t = a.U t := if_pos ht
  have w := a.room t
  intro p hp
  have m : p ∈ a.entering t ps := by unfold entering; rw [c]; exact hp
  rcases mem_append.mp (e.mem_iff.mpr m) with early|late
  · have b := (g.maxSimple (by omega) k early).2
    have x := (g.stageTests _ (by omega : t ≤ a.J+1)).reach m
    have y := ((Window.inE _ _ _).mp early).2
    have l := (inActive.mp (g.maxSimple (by omega) k early).1).2
    have d := a.dropFacts t 0 (by omega) (a.widthPos _)
    have := a.Ustep t
    have step := moved (inActive.mp m).2 l (by simp only [window] at y; omega)
    simp only [window,c,Path.bill] at *; omega
  have := (g.lateAge (by omega) k late).1
  rw [c] at this; omega

theorem noRetention (t) (ht : t < a.J) : a.Tight t ps ∧ a.kept t ps = [] := by
  suffices aux : ∀ j, j ≤ a.J → ∀ p ∈ active (a.U j) ps, a.U j < pos (a.U j) p + a.gap j by
    have z : a.kept t ps = [] := by
      by_cases e : a.kept t ps = []
      · exact e
      obtain ⟨p,hp⟩ := exists_mem_of_ne_nil _ e
      have b := a.entryLemmas (by omega) hp
      have r := aux (t+1) ht _ b.1
      have q := (cut (inActive.mp ((Window.inK _ _ _).mp hp).1.1).2).2.2.1
      simp only [ceiling,if_pos ht] at q b
      have := a.Ustep t; have := a.nextGap t; omega
    refine ⟨?_,z⟩
    unfold Tight entering; rw [z,g.input _ (by omega)]; simp [sizeIn,width,ht]; omega
  intro j hj
  induction hn : a.J-j using Nat.strongRecOn generalizing j with
  | ind n ih =>
    by_cases last : j=a.J
    · subst j; exact g.recent
    have r := ih _ (by omega : a.J-(j+1) < n) (j+1) (by omega) rfl
    have z : a.kept j ps = [] := by
      by_cases e : a.kept j ps = []
      · exact e
      obtain ⟨p,hp⟩ := exists_mem_of_ne_nil _ e
      have b := a.entryLemmas (by omega) hp
      have v := r _ b.1
      have q := (cut (inActive.mp ((Window.inK _ _ _).mp hp).1.1).2).2.2.1
      simp only [ceiling,if_pos (by omega : j<a.J)] at q b
      have := a.Ustep j; have := a.nextGap j; omega
    apply g.genRecent (by omega)
    unfold Tight entering; rw [z,g.input _ (by omega)]
    simp [sizeIn,width,show j < a.J by omega]; omega
end Routing
end Plan
end Visits
