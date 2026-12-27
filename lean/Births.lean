import Retention
/- dIHlHIb. While every born path is needed, no arrival is possible. -/
namespace Visits
open List Path

theorem noMove {ps : List Path} {p u v} (m : p ∈ active v ps)
    (h : ∀ r, u ≤ r → r < v → (active r ps).length ≤ liveCount (2*r+1) (active r ps)) :
    pos v p ≤ max u p.src := by
  obtain ⟨mp,b⟩ := inActive.mp m
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨x,hx,le,miss⟩ := jump b (h := 2*max u p.src) (by omega) (by omega)
  have k := liveFull (h (x-1) (by omega) (by omega)) p
    (inActive.mpr ⟨mp,by unfold Active at *; omega⟩)
  have := miss (2*(x-1)+1) (by omega) (by omega)
  omega

namespace Plan
variable (a : Plan)
theorem sourceRefresh (t) (lo : a.J ≤ t) (ht : t ≤ a.J+1) {u}
    (hu : a.U t ≤ u) (up : u ≤ a.ceiling t) :
    leCount a.sources u = leCount a.sources (a.U t) + leCount (series a.m (a.birth t)) u := by
  have e : a.sources = a.first ++ series a.m (a.birth a.J) ++ series a.m (a.birth (a.J+1)) := rfl
  have f (v) (hv : a.U t ≤ v) : leCount a.first v = a.first.length := by
    rw [full]
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have := a.initFacts _ hi; have := a.monoU (Nat.zero_le t); omega
  rw [e,le_append,le_append,le_append,le_append,f _ hu,f _ (by omega)]
  have before (s v) (hs : a.J ≤ s) (hv : v ≤ a.U s) :
      leCount (series a.m (a.birth s)) v = 0 := by
    apply noneBefore
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx; have := a.birthFacts _ _ hs hi; omega
  have last (v) (hv : a.U (a.J+1) ≤ v) :
      leCount (series a.m (a.birth a.J)) v = a.m := by
    rw [full,series_len]
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have := a.birthFacts a.J _ (by omega) hi; rw [a.Ustep] at hv; omega
  have := a.ceilBand t
  have := a.Ustep a.J
  have : t=a.J ∨ t=a.J+1 := by omega
  rcases this with rfl|rfl
  · rw [before (a.J+1) u (by omega) (by omega),
      before a.J (a.U a.J) (by omega) (by omega),before (a.J+1) _ (by omega) (by omega)]
    omega
  rw [last u hu,last _ (by omega),before (a.J+1) (a.U (a.J+1)) (by omega) (by omega)]
  omega

namespace Routing
variable {a} {ps : List Path} (g : a.Routing ps)
include g

theorem whole (r) (hr : r < a.s)
    (e : leCount a.events.up (2*r+1) + leCount a.sinks r =
      leCount a.sources r + leCount a.events.down (2*r+1)) :
    (active r ps).length ≤ liveCount (2*r+1) (active r ps) := by
  have := g.demand (u := r) (h := 2*r+1) (by omega) (by
    intro p _ h; unfold Active at h; omega)
  have := g.lengthAt r; omega

theorem earliest (p) (hp : p ∈ active (a.U 0) ps) : pos (a.U 0) p = p.src := by
  have eq (r) (_ : 0 ≤ r) (hr : r < a.U 0) :
      (active r ps).length ≤ liveCount (2*r+1) (active r ps) := by
    have lt := a.beforeLast a.Jpos
    have := a.endEq
    apply g.whole r (by omega)
    obtain ⟨u,d⟩ := a.past 0 (2*r+1) (by omega) (by omega)
    have zero : leCount a.sinks r = 0 := noneBefore (by
      intro i hi; have := a.sinkZone hi; omega)
    have b (t) (ht : a.J ≤ t) : leCount (series a.m (a.birth t)) r = 0 := by
      apply noneBefore
      intro i hi; obtain ⟨j,hj,rfl⟩ := mem_series.mp hi
      have := a.birthFacts t _ ht hj; have := a.monoU (Nat.zero_le t); omega
    have init : (a.through 0).up = twice a.first := by simp [through,initial,first]
    rw [u,d,init,twiceAt,show (2*r+1)/2=r by omega,zero,sources,le_append,le_append,
      b a.J (by omega),b _ (by omega)]
    rfl
  have := noMove hp eq
  have := cut (inActive.mp hp).2; omega

theorem refreshStill (t) (lo : a.J ≤ t) (ht : t ≤ a.J+1)
    (p) (hp : p ∈ a.entering t ps) :
    pos (a.ceiling t) p ≤ max (a.U t) p.src := by
  refine noMove hp ?_
  intro r hr hu
  have wf := a.windowFacts t ht
  simp only [window] at wf
  apply g.whole r (by omega)
  obtain ⟨u,d⟩ := a.past (t+1) (2*r+1) (by omega) (by omega)
  obtain ⟨f,len⟩ := a.goodThrough t (by omega)
  have sr := a.sourceRefresh t lo ht hr (by omega)
  have si : leCount a.sinks r = leCount a.sinks (a.U t) := by
    unfold leCount
    apply congrArg length
    apply filter_congr
    intro i hi; have e := a.sinkStage _ ht hi; simp only [window] at e; simp; omega
  rw [u,d,through,si,sr]
  simp only [Events.join,le_append]
  have su : (a.stage t).up = twice (series a.m (a.birth t)) := by
    simp [stage,show ¬ t < a.J by omega]
  rw [full (l := (a.through t).up) (by intro i m; have := f.rise i m; omega),
    full (l := (a.through t).down) (by intro i m; have := f.drop i m; omega),
    su,twiceAt,show (2*r+1)/2=r by omega]
  rw [noneBefore (l := (a.stage t).down) (by
    intro x hx; obtain ⟨j,hj,rfl⟩ := mem_series.mp hx
    have := a.dropFacts _ _ ht hj; have := a.ceilBand t; omega)]
  have := a.countsAt t (by omega)
  omega

theorem oldRefresh {t} (lo : a.J ≤ t) (ht : t ≤ a.J+1)
    {p} (hp : p ∈ active (a.U t) ps) :
    p ∈ a.entering t ps ∧ pos (a.ceiling t) p = pos (a.U t) p := by
  obtain ⟨m,l⟩ := inActive.mp hp
  have := a.sinkStage _ ht (g.support m).2
  have := a.ceilBand t
  have b : Active (a.ceiling t) p := by
    simp only [window,Active] at *; omega
  have e := inActive.mpr ⟨m,b⟩
  have z := g.refreshStill t lo ht _ e
  have no : a.ceiling t < dest (a.U t) p := by
    by_cases yes : dest (a.U t) p ≤ a.ceiling t
    · have := moved l b yes; have := cut l; unfold Active at l; omega
    omega
  exact ⟨e,(stable l (by omega) no).1⟩
end Routing
end Plan
end Visits
