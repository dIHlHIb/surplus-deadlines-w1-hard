import Blocks
/- dIHlHIb. The actual three blocks in the expanded multiset. -/
namespace Visits
open List

theorem shiftND {l : List Nat} (c) (nd : l.Nodup) : (shift c l).Nodup :=
  mapND nd (by intro i _ j _ e; omega)

theorem mem_shift {c l x} : x ∈ shift c l ↔ c ≤ x ∧ x-c ∈ l := by
  rw [shift,mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩; simp [hy,Nat.add_sub_cancel_left]
  rintro ⟨h,g⟩; exact ⟨_,g,by omega⟩

theorem nd3 {x y z : List Nat} (nx : x.Nodup) (ny : y.Nodup) (nz : z.Nodup)
    (c b : Nat) (cb : c ≤ b) (l : ∀ i ∈ x, i ≤ c) (m : ∀ i ∈ y, c < i ∧ i ≤ b)
    (r : ∀ i ∈ z, b < i) : (x++y++z).Nodup := by
  refine pairwise_append.mpr ⟨pairwise_append.mpr ⟨nx,ny,?_⟩,nz,?_⟩
  · intro i hi j hj; have := l i hi; have := m j hj; omega
  intro i hi j hj
  have := r j hj
  rcases mem_append.mp hi with h|h
  · have := l i h; omega
  have := m i h; omega

namespace Plan
variable (a : Plan)

def normal := (slots a.s).filter (fun x => !a.born x)
def core := a.sinks ++ a.normal
def low := series (a.c/2) (fun i => 2*i+1)
def evens := series (a.c/2) (fun i => 2*i+2)
def high := (slots (2*a.b)).filter (fun x => a.b < x && !(a.events.target (x-2*a.c)))
def mid := shift a.c (slots a.s)
def translated := shift (2*a.c) a.targets
def top := shift (2*a.b) (slots a.c)
def prim := a.low ++ a.mid ++ a.high
def sec := a.evens ++ a.translated ++ a.top
def grouped := a.low ++ shift a.c a.core ++ a.high

theorem eraseSources : (a.sources ++ a.normal).Perm (slots a.s) := by
  apply permND _ (slotsND _)
  · intro i
    have m := a.sourceFacts.2.2 i
    simp only [normal,mem_append,mem_filter,Bool.not_eq_true,mem_slots,a.source_iff] at *
    cases h : a.born i <;> simp [h] at * <;> assumption
  exact pairwise_append.mpr ⟨a.sourceFacts.1,Pairwise.filter _ (slotsND _),by
    intro i hi j hj e; subst j
    have p := (a.source_iff _).mp hi
    simp [normal,p] at hj⟩

theorem coreFacts : a.core.length = a.s ∧ (∀ x ∈ a.core, 1 ≤ x ∧ x ≤ a.s) ∧
    ∀ h, leCount a.core h ≤ leCount (slots a.s) h := by
  constructor
  · have := a.eraseSources.length_eq
    rw [length_append,a.sourceFacts.2.1,slotLen] at this
    rw [core,length_append,a.sinkFacts.1]; exact this
  constructor
  · intro x hx
    rcases mem_append.mp hx with hx|hx
    · exact mem_slots.mp (a.sinkFacts.2.1 _ hx).1
    exact mem_slots.mp (mem_filter.mp hx).1
  intro h
  rw [core,← le_perm a.eraseSources,le_append,le_append]
  exact Nat.add_le_add_right (a.sinkFacts.2.2 h) _

theorem mem_low (x) : x ∈ a.low ↔ 1 ≤ x ∧ x ≤ a.c ∧ x%2=1 := by
  have := a.endParity
  rw [low,mem_series]
  constructor
  · rintro ⟨i,h,rfl⟩; omega
  intro h; exact ⟨x/2,by omega,by omega⟩

theorem mem_evens (x) : x ∈ a.evens ↔ 1 ≤ x ∧ x ≤ a.c ∧ x%2=0 := by
  have := a.endParity
  rw [evens,mem_series]
  constructor
  · rintro ⟨i,h,rfl⟩; omega
  intro h; exact ⟨x/2-1,by omega,by omega⟩

theorem mem_mid (x) : x ∈ a.mid ↔ a.c < x ∧ x ≤ a.b := by
  rw [mid,mem_shift,mem_slots,Layout.b]; omega

theorem mem_trans (x) : x ∈ a.translated ↔
    a.b < x ∧ x ≤ 2*a.b ∧ a.events.target (x-2*a.c) = true := by
  rw [translated,mem_shift,targets,mem_filter,mem_slots]
  have b : a.b+1 = 2*a.c := by unfold Layout.b Layout.c; omega
  have z : a.events.target 0 = false := rfl
  have : a.b = a.c+a.s := rfl
  by_cases h : x-2*a.c = 0
  · simp [h,z]
  cases a.events.target (x-2*a.c) <;> simp <;> omega

theorem mem_high (x) : x ∈ a.high ↔
    a.b < x ∧ x ≤ 2*a.b ∧ a.events.target (x-2*a.c) = false := by
  cases h : a.events.target (x-2*a.c) <;> simp [high,h] <;> omega

theorem mem_top (x) : x ∈ a.top ↔ 2*a.b < x ∧ x ≤ 2*a.b+a.c := by
  rw [top,mem_shift,mem_slots]; omega

theorem lhND : a.low.Nodup ∧ a.high.Nodup :=
  ⟨seriesND (by intro i j _ _ h; omega),Pairwise.filter _ (slotsND _)⟩

theorem highLen : a.high.length = a.c := by
  have tr := shiftND (2*a.c) a.exactTargets.2.1
  have e : (a.high++a.translated).Perm (shift a.b (slots a.b)) := by
    refine permND (pairwise_append.mpr ⟨a.lhND.2,tr,?_⟩) (shiftND _ (slotsND _)) ?_
    · intro i hi j hj eq; subst j
      have := (a.mem_trans i).mp hj
      have := (a.mem_high i).mp hi; simp_all
    intro x
    rw [mem_append,a.mem_high,a.mem_trans,mem_shift,mem_slots]
    cases a.events.target (x-2*a.c) <;> simp <;> omega
  have := e.length_eq
  rw [length_append,translated,shiftLen,shiftLen,slotLen,a.exactTargets.1,Layout.b] at this
  omega

theorem basicND {l : List Nat} (nd : l.Nodup) (sub : ∀ x ∈ l, x ∈ slots a.s) :
    (a.low ++ shift a.c l ++ a.high).Nodup := by
  apply nd3 a.lhND.1 (shiftND _ nd) a.lhND.2 a.c a.b (by unfold Layout.b; omega)
  · exact fun i hi => ((a.mem_low i).mp hi).2.1
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    have := mem_slots.mp (sub j hj)
    unfold Layout.b; omega
  exact fun i hi => ((a.mem_high i).mp hi).1

theorem grouped_perm : a.deadlines.Perm a.grouped := by
  have e : (a.base a.events.target).Perm (a.low ++ shift a.c a.normal ++ a.high) := by
    apply permND (Pairwise.filter _ (slotsND _)) (a.basicND
      (Pairwise.filter _ (slotsND _)) (fun _ hx => (mem_filter.mp hx).1))
    intro x
    change x ∈ ((slots (2*a.b)).filter _) ↔ _
    simp only [mem_filter,mem_slots,mem_append,a.mem_low,mem_shift,normal,a.mem_high]
    have : a.b = a.c+a.s := rfl
    split
    · simp; omega
    · split
      · cases h : a.born (x-a.c) <;> simp [h] <;> omega
      · cases h : a.events.target (x-2*a.c) <;> simp [h] <;> omega
  have h := Perm.append (Perm.refl (shift a.c a.sinks)) e
  apply h.trans
  unfold grouped core shift
  rw [map_append,← append_assoc,← append_assoc,← append_assoc]
  exact ((perm_append_comm.append_right _).append_right _)

theorem taskCount : a.deadlines.length = a.c/2+a.s+a.c := by
  rw [a.grouped_perm.length_eq,grouped,length_append,length_append,low,series_len,shiftLen,
      a.coreFacts.1,a.highLen]

theorem partition : (a.prim ++ a.sec).Perm (slots (2*a.deadlines.length)) := by
  have b : a.b = a.c+a.s := rfl
  have eq : 2*a.deadlines.length = 2*a.b+a.c := by
    have := a.endParity; rw [a.taskCount]; omega
  have main : a.prim.Nodup := a.basicND (slotsND _) (fun _ h => h)
  have side : a.sec.Nodup := by
    apply nd3 (seriesND (by intro i j _ _ h; omega))
      (shiftND _ a.exactTargets.2.1) (shiftND _ (slotsND _)) a.c (2*a.b) (by omega)
    · exact fun i hi => ((a.mem_evens i).mp hi).2.1
    · intro i hi; have := (a.mem_trans _).mp hi; omega
    exact fun i hi => ((a.mem_top _).mp hi).1
  apply permND (pairwise_append.mpr ⟨main,side,?_⟩) (slotsND _)
  · intro x
    simp only [prim,sec,mem_append,a.mem_low,a.mem_mid,a.mem_high,a.mem_evens,
      a.mem_trans,a.mem_top,mem_slots]
    cases a.events.target (x-2*a.c) <;> simp <;> omega
  intro i hi j hj e; subst j
  simp only [prim,sec,mem_append,a.mem_low,a.mem_mid,a.mem_high,a.mem_evens,
    a.mem_trans,a.mem_top] at hi hj
  cases h : a.events.target (i-2*a.c) <;> simp [h] at hi hj <;> omega

theorem primaryProfile : Profile a.deadlines a.prim := by
  have len : a.prim.length = a.deadlines.length := by
    simp only [prim,mid,low,length_append,series_len,shiftLen,slotLen,a.highLen,a.taskCount]
  have md (x) (hx : x ∈ shift a.c a.core) : a.c < x ∧ x ≤ a.b := by
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    have := a.coreFacts.2.1 y hy; unfold Layout.b; omega
  refine ⟨a.basicND (slotsND _) (fun _ h => h),len,?_,?_,?_⟩
  · intro x hx
    exact mem_slots.mp (a.partition.mem_iff.mp (mem_append_left _ hx))
  · intro h
    rw [le_perm a.grouped_perm]
    simp only [grouped,prim,mid,le_append]
    have := shiftBound a.c a.coreFacts.2.2 h; omega
  intro h _ no
  have cut : h < a.c ∨ a.b ≤ h := by
    simp only [prim,mem_append,a.mem_mid] at no; omega
  rw [le_perm a.grouped_perm]
  simp only [grouped,prim,le_append]
  rcases cut with sm|lg
  · rw [noneBefore (l := a.mid) (by intro x hx; have := (a.mem_mid x).mp hx; omega),
      noneBefore (l := shift a.c a.core) (by intro x hx; have := md _ hx; omega)]
  rw [full (l := a.mid) (by intro x hx; have := (a.mem_mid x).mp hx; omega),
      full (l := shift a.c a.core) (by intro x hx; have := md _ hx; omega),
      mid,shiftLen,shiftLen,slotLen,a.coreFacts.1]

theorem padding : Feasible a.deadlines ↔ Match a.core (slots a.s) a.targets := by
  have cb : a.c ≤ a.b := by unfold Layout.b; omega
  have dl (x) (hx : x ∈ shift a.c a.core) : a.c < x ∧ x ≤ a.b := by
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    have := a.coreFacts.2.1 y hy; unfold Layout.b; omega
  have ll (x) (hx : x ∈ a.low) := ((a.mem_low _).mp hx).2.1
  have hh (x) (hx : x ∈ a.high) := ((a.mem_high _).mp hx).1
  have el (x) (hx : x ∈ a.evens) := ((a.mem_evens _).mp hx).2.1
  have tt (x) (hx : x ∈ a.translated) := (a.mem_trans _).mp hx
  have eq : a.evens.length = a.low.length := by simp [low,evens]
  have len : (a.low ++ a.mid).length = (a.low ++ shift a.c a.core).length := by
    simp [mid,a.coreFacts.1]
  have len' : (a.evens ++ a.translated).length = (a.low ++ shift a.c a.core).length := by
    simp [translated,eq,a.coreFacts.1,a.exactTargets.1]
  rw [positions a.primaryProfile a.partition,Match.permute a.grouped_perm (.refl _) (.refl _)]
  unfold grouped prim sec
  rw [splitBlock a.b len len' (by
    intro x hx; rcases mem_append.mp hx with h|h
    · have := ll _ h; omega
    exact ((a.mem_mid x).mp h).2) hh (by
    intro x hx; rcases mem_append.mp hx with h|h
    · have := ll _ h; omega
    exact (dl x h).2) hh (by
    intro x hx; rcases mem_append.mp hx with h|h
    · have := el _ h; omega
    exact (tt x h).2.1) (fun x hx => ((a.mem_top x).mp hx).1)]
  have bh : Match a.high a.high a.top := by
    have p := highPad a.b a.lhND.2 hh
    rw [a.highLen] at p; exact p
  rw [and_iff_left bh,splitBlock a.c rfl eq ll (fun x h => ((a.mem_mid x).mp h).1) ll
    (fun x h => (dl x h).1) (by intro x h; have := el x h; omega)
    (by intro x h; have e := mem_shift.mp h; have := a.exactTargets.2.2.1 _ e.2; omega),
    and_iff_right (show Match a.low a.low a.evens from lowPad _),mid,translated,shiftMatch]

theorem surplusCount : surplus a.deadlines = 6*a.m := by
  apply Layout.count _ a.mpos a.Dpos a.Jpos
  rw [← a.final]
  exact Nat.le_trans (a.weight _ (by have := a.Jpos; omega)).2 (Nat.le_of_lt a.small)

theorem sizeExact : a.deadlines.length = a.c/2+a.s+a.c ∧
    ∀ x ∈ a.deadlines, 1 ≤ x ∧ x ≤ 2*a.deadlines.length := by
  refine ⟨a.taskCount,?_⟩
  intro x hx
  have b : a.b = a.c+a.s := rfl
  rw [a.taskCount]
  have e := a.grouped_perm.mem_iff.mp hx
  simp only [grouped,mem_append,a.mem_low,a.mem_high,mem_shift] at e
  rcases e with (h|h)|h
  · omega
  · have := a.coreFacts.2.1 _ h.2; omega
  omega

example : Feasible triPlan.deadlines ↔ Match triPlan.core (slots triPlan.s) triPlan.targets :=
  triPlan.padding
example : surplus triPlan.deadlines = 36 := triPlan.surplusCount
example : triPlan.deadlines.length = triPlan.c/2+triPlan.s+triPlan.c := triPlan.sizeExact.1
#print axioms padding
#print axioms surplusCount
#print axioms sizeExact
end Plan
end Visits
