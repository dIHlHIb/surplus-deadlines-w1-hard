import Padding
/- dIHlHIb. Section 3, deleting and restoring loops. -/
namespace Visits
open List

def lit (h : Nat) (i : Arc) : Bool := 2*i.1 ≤ h && h < cap i
def credit (l : List Arc) (h : Nat) := (l.filter (lit h)).length

@[simp] theorem creditAppend (l r : List Arc) (h) :
    credit (l++r) h = credit l h + credit r h := by simp [credit]

theorem creditPerm {l r : List Arc} (e : l.Perm r) (h) :
    credit l h = credit r h := (e.filter _).length_eq

theorem delay {l : List Arc} (up : ∀ i ∈ l, i.1 ≤ i.2) (h) :
    leCount (l.map cap) h + credit l h = leCount (l.map Prod.fst) (h/2) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have := ih (fun j hj => up j (by simp [hj]))
    have := up i (mem_cons_self ..)
    have e : credit (i::l) h = credit l h + if lit h i then 1 else 0 := by
      cases g : lit h i <;> simp [credit,g]
    rw [e,map_cons,map_cons,le_cons,le_cons]
    simp only [lit,Bool.and_eq_true,decide_eq_true_eq,cap]
    (repeat' split) <;> omega

theorem complement {α : Type} [DecidableEq α] {l r : List α} (a : l.Nodup) (b : r.Nodup)
    (sub : ∀ i ∈ l, i ∈ r) : ∃ c, (l++c).Perm r := by
  let z := r.filter (fun i => decide (i ∈ l))
  have p : l.Perm z := by
    apply permND a (Pairwise.filter _ b)
    intro i; simp only [z,mem_filter,decide_eq_true_eq]; exact ⟨fun h => ⟨sub _ h,h⟩,And.right⟩
  exact ⟨_,(p.append_right _).trans (filter_append_perm _ r)⟩

namespace Plan
variable (a : Plan)

def covers (l : List Arc) := ∀ h, h ≤ 2*a.s →
  leCount a.events.up h ≤ credit l h + leCount a.events.down h

structure Flow (l : List Arc) : Prop where
  nd : (l.map Prod.fst).Nodup
  valid : ∀ i ∈ l, 1 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ a.s
  degrees : (l.map Prod.fst ++ a.sinks).Perm (l.map Prod.snd ++ a.sources)
  test : a.covers l

theorem coverIff {l : List Arc} (p : (l.map Prod.fst).Perm (slots a.s))
    (up : ∀ i ∈ l, i.1 ≤ i.2) :
    (∀ h, leCount (l.map cap) h ≤ leCount a.targets h) ↔ a.covers l := by
  have eq (h) (hh : h ≤ 2*a.s) :
      leCount (l.map cap) h ≤ leCount a.targets h ↔
        leCount a.events.up h ≤ credit l h + leCount a.events.down h := by
    have := a.exactTargets.2.2.2 _ hh
    have z := delay up h
    rw [le_perm p,slotCount] at z; omega
  refine ⟨fun e h hh => (eq h hh).mp (e h),?_⟩
  intro e h
  by_cases hh : h ≤ 2*a.s
  · exact (eq h hh).mpr (e h hh)
  have n := p.length_eq
  rw [length_map,slotLen] at n
  rw [full (l := a.targets) (by intro i hi; have := a.exactTargets.2.2.1 i hi; omega),
    a.exactTargets.1]
  have := le_bound (l.map cap) h
  rw [length_map] at this; omega

theorem degreeEq {x y c} (p : (x++c).Perm (slots a.s)) :
    (x++a.sinks).Perm (y++a.sources) ↔ (y++c).Perm a.core := by
  have u := a.eraseSources
  simp only [perm_iff_count,count_append,core] at *
  constructor <;> intro h i <;> have := h i <;> have := p i <;> have := u i <;> omega

theorem flowIff : Feasible a.deadlines ↔ ∃ l, a.Flow l := by
  rw [a.padding]
  constructor
  · rintro ⟨w,g⟩
    let pred (i : Arc) := decide (i.1 < i.2)
    let l := w.filter pred
    let z := w.filter (fun i => !pred i)
    have p : (l++z).Perm w := filter_append_perm _ _
    have zl (i) (hi : i ∈ z) : i.1 = i.2 := by
      obtain ⟨hw,e⟩ := mem_filter.mp hi
      have := g.up _ hw
      simp [pred] at e; omega
    have ze : z.map Prod.fst = z.map Prod.snd := map_congr_left zl
    have s := (p.map Prod.fst).trans g.starts
    have t := (p.map Prod.snd).trans g.ends
    rw [map_append,ze] at s
    rw [map_append] at t
    refine ⟨l,(pairwise_append.mp (s.symm.nodup (slotsND _))).1,?_,
      (a.degreeEq s).mpr t,?_⟩
    · intro i hi
      obtain ⟨hw,e⟩ := mem_filter.mp hi
      have := mem_slots.mp (g.starts.mem_iff.mp (mem_map_of_mem hw))
      have := a.coreFacts.2.1 _ (g.ends.mem_iff.mp (mem_map_of_mem hw))
      exact ⟨by omega,of_decide_eq_true e,by omega⟩
    intro h hh
    have e := (a.coverIff g.starts g.up).mp g.cover h hh
    have no : credit z h = 0 := by
      unfold credit
      rw [filter_eq_nil_iff.mpr]
      · rfl
      intro i hi; have := zl i hi; simp [lit,cap]; omega
    rw [← creditPerm p,creditAppend,no,Nat.add_zero] at e; exact e
  rintro ⟨l,g⟩
  obtain ⟨c,p⟩ := complement g.nd (slotsND a.s) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have := g.valid i hi; rw [mem_slots]; omega)
  let z := c.map (fun i => (i,i))
  have s : ((l++z).map Prod.fst).Perm (slots a.s) := by
    simpa [z,Function.comp_def] using p
  have t : ((l++z).map Prod.snd).Perm a.core := by
    simpa [z,Function.comp_def] using (a.degreeEq p).mp g.degrees
  have up (i) (hi : i ∈ l++z) : i.1 ≤ i.2 := by
    rcases mem_append.mp hi with m|m
    · have := g.valid i m; omega
    obtain ⟨x,_,rfl⟩ := mem_map.mp m; exact Nat.le_refl _
  refine ⟨l++z,s,t,up,(a.coverIff s up).mpr ?_⟩
  intro h hh; rw [creditAppend]; have := g.test h hh; omega

#print axioms flowIff
end Plan
end Visits
