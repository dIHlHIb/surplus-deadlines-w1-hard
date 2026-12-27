import Events
/- dIHlHIb. Prefix counts. Events are changes of demand, not target slots. -/
namespace Visits
def slots (n : Nat) := List.range' 1 n
@[simp] theorem slotLen (n) : (slots n).length = n := by simp [slots]
@[simp] theorem mem_slots {i n} : i ∈ slots n ↔ 1 ≤ i ∧ i ≤ n := by
  rw [slots,List.mem_range'_1]; omega
theorem slotsND (n) : (slots n).Nodup := List.nodup_range' _

def leCount (l : List Nat) (h : Nat) := (l.filter (· ≤ h)).length

@[simp] theorem le_append (x y : List Nat) (h) :
    leCount (x++y) h = leCount x h + leCount y h := by simp [leCount]

theorem full {l : List Nat} {h} (b : ∀ x ∈ l, x ≤ h) : leCount l h = l.length := by
  unfold leCount; rw [List.filter_eq_self.mpr (by simpa using b)]

theorem noneBefore {l : List Nat} {h} (b : ∀ x ∈ l, h < x) : leCount l h = 0 := by
  simp [leCount,List.filter_eq_nil_iff]; exact b

theorem countNext {l : List Nat} (nd : l.Nodup) (h : Nat) :
    leCount l (h+1) = leCount l h + if h+1 ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [leCount]
  | cons x l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have e (t) : leCount (x::l) t = leCount l t + if x ≤ t then 1 else 0 := by
      by_cases hx : x ≤ t <;> simp [leCount,hx]
    rw [e,e,ih nd]
    by_cases eq : h+1=x
    · subst x; simp [no]
    simp only [List.mem_cons,eq,false_or]
    (repeat' split) <;> omega

theorem leSlots (T : Nat → Bool) (s h) (b : h ≤ s) :
    leCount ((slots s).filter T) h = ((slots h).filter T).length := by
  induction h with
  | zero =>
    rw [noneBefore]
    · simp [slots]
    intro i hi; exact (mem_slots.mp (List.mem_filter.mp hi).1).1
  | succ h ih =>
    rw [countNext (List.Pairwise.filter T (slotsND _)),ih (by omega)]
    simp only [List.mem_filter,mem_slots,show 1 ≤ h+1 by omega,b,true_and]
    unfold slots
    rw [List.range'_1_concat,List.filter_append,List.length_append,Nat.add_comm 1]
    cases he : T (h+1) <;> simp [he]

namespace Events
def target (e : Events) (x : Nat) : Bool :=
  if x = 0 then false else if x%2 = 0 then decide (x ∉ e.up) else decide (x ∈ e.down)

theorem equation {e : Events} {s} (ok : Good 0 (2*s) e) (h) (b : h ≤ 2*s) :
    leCount ((slots (2*s)).filter e.target) h + leCount e.up h =
      h/2 + leCount e.down h := by
  induction h with
  | zero =>
    rw [leSlots _ _ _ b,noneBefore (fun x hx => (ok.rise x hx).1),
      noneBefore (fun x hx => (ok.drop x hx).1)]
    rfl
  | succ h ih =>
    have := ih (by omega)
    rw [countNext (List.Pairwise.filter _ (slotsND _)),countNext ok.upND,countNext ok.downND]
    simp only [List.mem_filter,mem_slots,show 1 ≤ h+1 by omega,b,true_and,target,Nat.succ_ne_zero,↓reduceIte]
    by_cases ev : (h+1)%2=0
    · have no : h+1 ∉ e.down := fun hd => by have := ok.drop _ hd; omega
      simp only [ev,↓reduceIte,no,decide_eq_true_eq]
      by_cases u : h+1 ∈ e.up <;> simp [u] <;> omega
    have no : h+1 ∉ e.up := fun hu => by have := ok.rise _ hu; omega
    simp only [ev,↓reduceIte,no,decide_eq_true_eq]
    (repeat' split) <;> omega
end Events

namespace Plan
variable (a : Plan)

def targets := (slots (2*a.s)).filter a.events.target
def deadlines := a.toLayout.deadlines a.events.target

theorem exactTargets :
    a.targets.length = a.s ∧ a.targets.Nodup ∧
    (∀ x ∈ a.targets, 1 ≤ x ∧ x ≤ 2*a.s) ∧
    ∀ h, h ≤ 2*a.s → leCount a.targets h + leCount a.events.up h =
      h/2 + leCount a.events.down h := by
  have ⟨g,e⟩ := a.eventLayout
  have eq := Events.equation g
  have b (x) (hx : x ∈ a.targets) := mem_slots.mp (List.mem_filter.mp hx).1
  refine ⟨?_,List.Pairwise.filter _ (slotsND _),b,eq⟩
  have h := eq (2*a.s) (by omega)
  change leCount a.targets _ + _ = _ at h
  rw [full (l := a.targets) (fun x hx => (b x hx).2),
    full (fun x hx => (g.rise x hx).2.1),full (fun x hx => (g.drop x hx).2.1)] at h
  omega

-- Stage by stage source list. Its doubled entries are exactly the birth events.
def sources := series (4*a.m) a.initPos ++ series a.m (a.birth a.J) ++
  series a.m (a.birth (a.J+1))

theorem source_iff (x) : x ∈ a.sources ↔ a.born x = true := by
  have hh := a.room 0
  have hu : a.U 0 = 2*a.G := rfl
  have he := a.Ustep a.J
  have hg := a.nextGap a.J
  have hm := a.mpos
  have eq (t) (ht : a.J ≤ t) :
      x ∈ series a.m (a.birth t) ↔
        a.U t+3*a.gap t-a.m < x ∧ x ≤ a.U t+3*a.gap t := by
    have := a.room t
    rw [mem_series]
    constructor
    · rintro ⟨i,hi,rfl⟩; have := a.birthFacts _ _ ht hi; omega
    intro h
    let i := x+a.m-(a.U t+3*a.gap t)-1
    have hi : i < a.m := by unfold i; omega
    refine ⟨i,hi,?_⟩
    have := a.birthFacts _ _ ht hi
    unfold i at *; omega
  simp only [sources,List.mem_append,eq a.J (by omega),eq (a.J+1) (by omega),he,hg,
    Layout.born,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    beq_iff_eq,Layout.u,Layout.g,List.mem_range'_1]
  rw [show a.U a.J + 100*a.gap a.J + 3*(100*a.gap a.J) =
    a.U a.J + 400*a.gap a.J by omega]
  apply or_congr _ Iff.rfl
  apply or_congr _ Iff.rfl
  rw [mem_series]
  constructor
  · rintro ⟨i,hi,rfl⟩
    unfold initPos; split
    next lt =>
      left
      simp only [Y,F,a.pitch0,index]
      split
      · exact ⟨i+1,⟨by omega,by omega⟩,Or.inl rfl⟩
      · exact ⟨i+1-a.m,⟨by omega,by omega⟩,
          Or.inr (by rw [show 99*a.m+i+1 = 100*a.m+(i+1-a.m) by omega])⟩
    right; omega
  rintro (⟨i,hi,h|h⟩|h)
  · refine ⟨i-1,by omega,?_⟩
    simp only [initPos,Y,F,a.pitch0,index,if_pos (by omega : i-1 < 2*a.m),
      if_pos (by omega : i-1 < a.m),show i-1+1=i by omega]; exact h.symm
  · refine ⟨a.m+i-1,by omega,?_⟩
    simp only [initPos,Y,F,a.pitch0,index,if_pos (by omega : a.m+i-1 < 2*a.m),
      if_neg (by omega : ¬a.m+i-1 < a.m),show 99*a.m+(a.m+i-1)+1=100*a.m+i by omega]
    exact h.symm
  exact ⟨4*a.m-1-(2*a.G-x),by omega,by unfold initPos; split <;> omega⟩

theorem sourceFacts :
    a.sources.Nodup ∧ a.sources.length = 6*a.m ∧
    ∀ x ∈ a.sources, 1 ≤ x ∧ x ≤ a.s := by
  have p := a.room a.J
  have q := a.room (a.J+1)
  have g : a.U 0 ≤ a.U a.J := by
    have : 100*a.G ≤ a.gap a.J := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 100) a.Jpos)
    rw [Layout.U]; omega
  have h := a.Ustep a.J
  have hg := a.nextGap a.J
  have hs : a.s = a.U a.J + 1010100*a.gap a.J+1 := rfl
  have b (i) (hi : i < a.m) := a.birthFacts a.J i (by omega) hi
  have c (i) (hi : i < a.m) := a.birthFacts (a.J+1) i (by omega) hi
  have nd (t) (ht : a.J ≤ t) : (series a.m (a.birth t)).Nodup := by
    apply seriesND
    intro i j hi hj eq
    have := a.birthFacts _ _ ht hi; have := a.birthFacts _ _ ht hj; omega
  have n0 : (series (4*a.m) a.initPos).Nodup := by
    have v := a.initGood.upND
    unfold initial series at *
    exact List.Pairwise.imp (fun ne eq => ne (by rw [eq])) (List.pairwise_map.mp v)
      |> fun z => List.pairwise_map.mpr z
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨n0,nd _ (by omega),?_⟩,
    nd _ (by omega),?_⟩,by simp [sources]; omega,?_⟩
  · intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := mem_series.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_series.mp hj
    have := b v hv; have := a.initFacts _ hu; omega
  · intro i hi j hj
    obtain ⟨v,hv,rfl⟩ := mem_series.mp hj
    have := c v hv
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨u,hu,rfl⟩ := mem_series.mp hi
      have := a.initFacts _ hu; omega
    obtain ⟨u,hu,rfl⟩ := mem_series.mp hi
    have := b u hu; omega
  intro x hx
  simp only [sources,List.mem_append,mem_series] at hx
  rcases hx with (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩
  · have := a.initFacts i hi; omega
  · have := b i hi; omega
  have := c i hi; omega


theorem sinkFacts : a.sinks.length = 6*a.m ∧
    (∀ x ∈ a.sinks, x ∈ slots a.s ∧ a.born x = false) ∧
    ∀ h, leCount a.sinks h ≤ leCount a.sources h := by
  have p := a.room a.J
  have q := a.room (a.J+1)
  have g : a.U 0 < a.u-a.D := by
    have : 100*a.G ≤ a.gap a.J := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 100) a.Jpos)
    have := a.room 0
    unfold Layout.u; rw [Layout.U]; omega
  have h := a.Ustep a.J
  have hg := a.nextGap a.J
  have hs : a.s = a.U a.J + 1010100*a.gap a.J+1 := rfl
  have b (i) (hi : i < a.m) := a.birthFacts a.J i (by omega) hi
  have c (i) (hi : i < a.m) := a.birthFacts (a.J+1) i (by omega) hi
  have z (i) (hi : i < 2*a.m) : a.u-a.D ≤ a.last i ∧ a.last i ≤ a.u := by
    have := a.Jpos
    have zz := a.Zband (a.J-1) i (by omega) hi
    rw [a.lastZ,show a.J-1+1=a.J by omega] at zz
    exact ⟨zz.1,zz.2.1⟩
  have sizes : a.sinks.length = 6*a.m := by simp [Layout.sinks]; omega
  refine ⟨sizes,?_,?_⟩
  · intro x hx
    have zone : (a.u-a.D ≤ x ∧ x ≤ a.u) ∨ x = a.u+100*a.g ∨
        x = a.u+10100*a.g ∨ x = a.s := by
      simp only [Layout.sinks,List.mem_append,List.mem_map,List.mem_range,List.mem_replicate] at hx
      rcases hx with ((⟨i,hi,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
      · exact Or.inl (z _ hi)
      all_goals simp
    unfold Layout.u Layout.g at zone; unfold Layout.u at g
    rw [mem_slots]
    refine ⟨by omega,?_⟩
    apply Bool.eq_false_iff.mpr
    intro e
    have hx' := (a.source_iff x).mpr e
    simp only [sources,List.mem_append,mem_series] at hx'
    rcases hx' with (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩
    · have := a.initFacts _ hi; omega
    · have := b _ hi; omega
    have := c _ hi; omega
  intro t
  by_cases small : t < a.u-a.D
  · rw [noneBefore (l := a.sinks)]
    · omega
    intro x hx
    simp only [Layout.sinks,List.mem_append,List.mem_map,List.mem_range,List.mem_replicate] at hx
    rcases hx with ((⟨i,hi,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
    · have := z _ hi; omega
    all_goals unfold Layout.s at *; omega
  by_cases large : a.u+10100*a.g ≤ t
  · rw [full (l := a.sources)]
    · have e : leCount a.sinks t ≤ a.sinks.length := List.length_filter_le ..
      rw [a.sourceFacts.2.1]; omega
    unfold Layout.u Layout.g at large
    intro x hx
    simp only [sources,List.mem_append,mem_series] at hx
    rcases hx with (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩
    · have := a.initFacts _ hi; omega
    · have := b _ hi; omega
    have := c _ hi; omega
  have m : leCount (series (4*a.m) a.initPos) t = 4*a.m := by
    rw [full,series_len]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx; have := a.initFacts _ hi; omega
  have ub (l : List Nat) : leCount l t ≤ l.length := List.length_filter_le ..
  have u := ub ((List.range (2*a.m)).map a.last)
  have v := ub (List.replicate a.m (a.u+100*a.g))
  simp only [List.length_map,List.length_range,List.length_replicate] at u v
  simp only [sources,Layout.sinks,le_append,m]
  rw [noneBefore (l := List.replicate a.m (a.u+10100*a.g)) (by
       intro i hi; rw [(List.mem_replicate.mp hi).2]; omega),
      noneBefore (l := List.replicate (2*a.m) a.s) (by
       intro i hi; rw [(List.mem_replicate.mp hi).2,Layout.s]; omega)]
  omega

end Plan

noncomputable def triPlan := makePlan (k := 3) (by decide) (@Menus.complete 3)
example : triPlan.events.up.length = triPlan.events.down.length := triPlan.eventLayout.2
example : triPlan.targets.length = triPlan.s := triPlan.exactTargets.1
example : triPlan.sources.length = 36 ∧ triPlan.sinks.length = 36 :=
  ⟨triPlan.sourceFacts.2.1,triPlan.sinkFacts.1⟩

#print axioms Plan.exactTargets
#print axioms Plan.source_iff
#print axioms Plan.sourceFacts
#print axioms Plan.sinkFacts
end Visits
