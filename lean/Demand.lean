import Windows
/- dIHlHIb. The two absences bounds for the actual paths, at every stage. -/
namespace Visits
open List Path
namespace Plan
variable (a : Plan)

theorem grows (t i j) (ht : t ≤ a.J+1) (lt : i < j) (hj : j < a.width t) :
    a.dropAt t i < a.dropAt t j := by
  have := a.dropFacts _ i ht (by omega)
  have := a.dropFacts _ j ht hj
  have := a.space (t+1) i j lt
  have := a.Dpos; omega

theorem bornCount (t) (ht : t ≤ a.J+1) :
    leCount a.sources (a.ceiling t) = leCount a.sinks (a.ceiling t) + a.sizeIn t := by
  have b := a.countsAt t (by omega)
  have w := a.windowFacts _ ht
  by_cases e : t < a.J
  · simpa only [ceiling,sizeIn,e,↓reduceIte] using b
  have r := a.room a.J
  have hv : a.ceiling t = a.U t+3*a.gap t := by simp [ceiling,e]
  have same : leCount a.sinks (a.ceiling t) = leCount a.sinks (a.U t) := by
    unfold leCount
    apply congrArg List.length
    apply filter_congr
    intro x hx
    have := a.sinkStage _ ht hx
    simp only [window] at this
    simp; omega
  have x0 : leCount a.first (a.U t) = a.first.length := by
    apply full
    intro i hi; obtain ⟨j,hj,rfl⟩ := mem_series.mp hi
    exact Nat.le_trans (a.initFacts _ hj).2.1 (a.monoU (Nat.zero_le _))
  have x1 : leCount a.first (a.ceiling t) = a.first.length := by
    apply full
    intro i hi; obtain ⟨j,hj,rfl⟩ := mem_series.mp hi
    have := (a.initFacts _ hj).2.1; have := a.monoU (Nat.zero_le t); omega
  have before (s u) (hs : a.J ≤ s) (hu : u ≤ a.U s) :
      leCount (series a.m (a.birth s)) u = 0 := by
    apply noneBefore
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have := a.birthFacts _ _ hs hi; omega
  have after (s u) (hs : a.J ≤ s) (hu : a.U s+3*a.gap s ≤ u) :
      leCount (series a.m (a.birth s)) u = a.m := by
    rw [full,series_len]
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have := a.birthFacts _ _ hs hi; omega
  rw [same,sizeIn,if_neg e]
  rw [if_neg e] at b
  have sr : a.sources = a.first ++ series a.m (a.birth a.J) ++
      series a.m (a.birth (a.J+1)) := rfl
  rw [sr,le_append,le_append,x0] at b
  rw [sr,le_append,le_append,x1]
  have q := a.Ustep a.J
  have : t = a.J ∨ t = a.J+1 := by omega
  rcases this with rfl|rfl
  · rw [before _ _ (by omega) (by omega),before _ _ (by omega) (by omega)] at b
    rw [after a.J _ (by omega) (by omega),before _ _ (by omega) (by omega)]; omega
  rw [after a.J _ (by omega) (by omega),before _ _ (by omega) (by omega)] at b
  rw [after a.J _ (by omega) (by omega),after _ _ (by omega) (by omega)]; omega

variable {a} {ps : List Path}

theorem Routing.input (g : a.Routing ps) (t) (ht : t ≤ a.J+1) :
    (active (a.ceiling t) ps).length = a.sizeIn t := by
  have := a.bornCount _ ht; have := g.lengthAt (a.ceiling t); omega

theorem Routing.stageCover (g : a.Routing ps) (t) (ht : t ≤ a.J+1)
    (h) (lo : 2*a.ceiling t ≤ h) (hi : h ≤ 2*a.U (t+1)) :
    (active (a.ceiling t) ps).length + (if t+1 < a.J then leCount (a.stage t).up h else 0)
      ≤ liveCount h (active (a.ceiling t) ps) + leCount (a.stage t).down h := by
  have b := a.windowFacts _ ht
  have c : a.U t ≤ a.ceiling t := b.1
  have s : a.U (t+1) < a.s := b.2.2.2.2.2.2.2.2.2.2.2.2
  have e := g.demand (u := a.ceiling t) (h := h) (by omega) (by
    intro p hp no
    have := a.sourceStage t ht (g.support hp).1
    unfold Active at no; omega)
  obtain ⟨eu,ed⟩ := a.past (t+1) h (by omega) hi
  obtain ⟨f,len⟩ := a.goodThrough t (by omega)
  rw [eu,ed,through] at e
  simp only [Events.join,le_append] at e
  rw [full (l := (a.through t).up) (by intro i m; have := f.rise i m; omega),
    full (l := (a.through t).down) (by intro i m; have := f.drop i m; omega)] at e
  rw [g.input t ht,sizeIn]
  by_cases gen : t < a.J
  · rw [if_pos gen] at len ⊢
    split <;> omega
  have x : leCount (a.stage t).up h = a.m := by
    simp only [stage,gen,↓reduceIte]
    rw [full,series_len]
    intro i m
    obtain ⟨j,hj,rfl⟩ := mem_series.mp m
    have := a.birthFacts t j (by omega) hj
    unfold ceiling at lo; split at lo <;> omega
  rw [if_neg gen,if_neg (by omega : ¬t+1 < a.J)]
  rw [if_neg gen] at len
  omega

theorem Routing.stageDue (g : a.Routing ps) (t) (ht : t ≤ a.J+1)
    (h) (lo : 2*a.ceiling t ≤ h) (hi : h ≤ 2*a.U (t+1)) :
    (active (a.ceiling t) ps).length ≤ liveCount h (active (a.ceiling t) ps) + a.width t := by
  have := g.stageCover _ ht _ lo hi
  have b := le_bound (a.stage t).down h
  simp only [stage,series_len] at b this; omega

theorem Routing.stageTests (g : a.Routing ps) (t) (ht : t ≤ a.J+1) :
    (a.window t).Demand (active (a.ceiling t) ps) := by
  have wf := a.windowFacts _ ht
  simp only [window] at wf
  refine ⟨fun _ m => (inActive.mp m).2,?_,?_,?_,?_⟩
  · simp only [window]; omega
  · intro h lo hi
    change h < a.dropAt t 0 at hi
    have e := g.stageCover t ht h lo (by omega)
    rw [noneBefore (l := (a.stage t).down) (by
      intro i m
      obtain ⟨j,hj,rfl⟩ := mem_series.mp m
      by_cases z : j=0
      · subst j; exact hi
      have := a.grows t 0 j ht (by omega) hj; omega)] at e
    omega
  · apply g.stageDue t ht <;> simp only [window] <;> omega
  apply g.stageDue t ht <;> simp only [window] <;> omega

theorem Routing.flowCounts (g : a.Routing ps) (t) (ht : t ≤ a.J+1) :
    let w := a.window t
    let l := active (a.ceiling t) ps
    l.length = a.sizeIn t ∧ (w.early l).length ≤ a.width t ∧
      (w.late l).length ≤ a.width t ∧ a.sizeIn t ≤ (w.kept l).length + 2*a.width t := by
  have h := (g.stageTests t ht).count
  rw [g.input t ht] at h
  exact ⟨g.input t ht,h⟩

theorem Routing.endSize (g : a.Routing ps) : (active a.endU ps).length = 2*a.m := by
  have := g.lengthAt a.endU
  have e := a.countsAt (a.J+2) (by omega)
  rw [if_neg (by omega : ¬ a.J+2 < a.J)] at e
  unfold endU at *; omega

theorem Routing.endCover (g : a.Routing ps) (h) (lo : 2*a.endU ≤ h)
    (hi : h ≤ 2*(a.endU+52*a.endG)) (no : h ∉ a.dips) :
    (active a.endU ps).length ≤ liveCount h (active a.endU ps) + leCount (series a.m a.C) h := by
  have e := g.demand (u := a.endU) (h := h) (by have := a.endEq; omega) (by
    intro p hp out
    have := a.sourceAtEnd (g.support hp).1; unfold Active at out; omega)
  obtain ⟨f,len⟩ := a.goodThrough (a.J+2) (by omega)
  have last : leCount (series a.m (fun i => 2*(a.endU+60*a.endG+i)+1)) h = 0 := by
    apply noneBefore
    intro i m; obtain ⟨j,hj,rfl⟩ := mem_series.mp m; omega
  have same : leCount a.dips h = leCount (a.dips.map (·+1)) h := by
    unfold leCount
    rw [filter_map,length_map]
    exact congrArg length (filter_congr (by
      intro i m
      have : i ≠ h := by intro e; subst i; contradiction
      simp; omega))
  have lo' : 2*a.U (a.J+2) ≤ h := lo
  simp only [events,Events.join,terminal,le_append] at e
  rw [full (l := (a.through (a.J+2)).up) (by intro i m; have := f.rise i m; omega),
    full (l := (a.through (a.J+2)).down) (by intro i m; have := f.drop i m; omega)] at e
  rw [if_neg (by omega : ¬a.J+2 < a.J)] at len
  rw [g.endSize]; omega

theorem Routing.terminalTests (g : a.Routing ps) :
    a.finalWindow.Demand (active a.endU ps) := by
  have c := a.Cband 0 a.mpos
  have s := a.endEq
  have p : 0 < a.endG := by have := a.room (a.J+2); unfold endG; omega
  have bound (h) (lo : 2*a.endU ≤ h) (hi : h ≤ 2*(a.endU+52*a.endG))
      (no : h ∉ a.dips) : (active a.endU ps).length ≤ liveCount h (active a.endU ps) + a.m := by
    have := g.endCover _ lo hi no
    have b := le_bound (series a.m a.C) h; rw [series_len] at b; omega
  refine ⟨fun _ m => (inActive.mp m).2,?_,?_,?_,?_⟩
  · simp only [finalWindow]; omega
  · intro h lo hi
    change h < a.C 0 at hi
    have e := g.endCover h lo (by omega) (by intro m; have := a.dipBounds m; omega)
    rw [noneBefore (l := series a.m a.C) (by
      intro i m; obtain ⟨j,hj,rfl⟩ := mem_series.mp m
      by_cases z : j=0
      · subst j; exact hi
      rw [a.Cspace 0 j (by omega) hj]; omega)] at e
    omega
  · apply bound <;> simp only [finalWindow] <;> first | omega | (intro m; have := a.dipBounds m; omega)
  apply bound <;> simp only [finalWindow] <;> first | omega | (intro m; have := a.dipBounds m; omega)

theorem Routing.endCounts (g : a.Routing ps) :
    let w := a.finalWindow
    let l := active a.endU ps
    (w.early l).length = a.m ∧ (w.late l).length = a.m ∧
      (w.kept l).length = 0 ∧ ∀ p ∈ w.late l, 2*w.L ≤ Path.bill a.endU p := by
  have z : (a.finalWindow.kept (active a.endU ps)).length = 0 := by
    by_cases e : (a.finalWindow.kept (active a.endU ps)) = []
    · simp [e]
    obtain ⟨p,hp⟩ := exists_mem_of_ne_nil _ e
    obtain ⟨⟨m,_⟩,u⟩ := (Window.inK _ _ _).mp hp
    obtain ⟨m,j⟩ := inActive.mp m
    have := (cut j).2.2.2.2
    have := (mem_slots.mp (a.sinkFacts.2.1 _ (g.support m).2).1).2
    simp only [finalWindow] at u; omega
  have a' := g.terminalTests.tight (by rw [z,g.endSize]; simp [finalWindow])
  exact ⟨a'.1,a'.2.1,z,a'.2.2.2⟩
end Plan
end Visits
