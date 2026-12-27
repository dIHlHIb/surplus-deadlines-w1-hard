import Geometry
/- dIHlHIb. Section 4. Closed upper ends and open lower ends at stage cuts. -/
namespace Visits

def series (n : Nat) (f : Nat → Nat) := (List.range n).map f

@[simp] theorem series_len (n f) : (series n f).length = n := by simp [series]
@[simp] theorem mem_series {n f x} : x ∈ series n f ↔ ∃ i, i < n ∧ f i = x := by
  simp [series]

theorem mapND {α β} {l : List α} {f : α → β} (nd : l.Nodup)
    (inj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp_of_mem (fun hx hy ne eq => ne (inj _ hx _ hy eq)))

theorem seriesND {n f} (inj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    (series n f).Nodup :=
  mapND List.nodup_range (fun i hi j hj => inj i j (List.mem_range.mp hi) (List.mem_range.mp hj))

structure Events where
  up : List Nat
  down : List Nat
namespace Events

def join (e f : Events) := Events.mk (e.up ++ f.up) (e.down ++ f.down)

structure Good (l r : Nat) (e : Events) : Prop where
  upND : e.up.Nodup
  downND : e.down.Nodup
  rise : ∀ x ∈ e.up, l < x ∧ x ≤ r ∧ x%2 = 0
  drop : ∀ x ∈ e.down, l < x ∧ x ≤ r ∧ x%2 = 1

theorem Good.join {l b r e f} (g : Good l b e) (h : Good b r f) (lb : l ≤ b)
    (br : b ≤ r) : Good l r (e.join f) := by
  constructor
  · exact List.pairwise_append.mpr ⟨g.upND,h.upND,fun i hi j hj => by
      have := g.rise _ hi; have := h.rise _ hj; omega⟩
  · exact List.pairwise_append.mpr ⟨g.downND,h.downND,fun i hi j hj => by
      have := g.drop _ hi; have := h.drop _ hj; omega⟩
  · intro x hx
    rcases List.mem_append.mp hx with u|u
    · have := g.rise _ u; omega
    have := h.rise _ u; omega
  intro x hx
  rcases List.mem_append.mp hx with u|u
  · have := g.drop _ u; omega
  have := h.drop _ u; omega
end Events

namespace Plan
open Events
variable (a : Plan)

def initPos (i : Nat) :=
  if i < 2*a.m then a.Y 0 i else a.U 0 - (4*a.m-1-i)
def initial : Events := ⟨series (4*a.m) (fun i => 2*a.initPos i),[]⟩

theorem initFacts (i) (hi : i < 4*a.m) :
    0 < a.initPos i ∧ a.initPos i ≤ a.U 0 ∧
    (i < 2*a.m → 100*a.initPos i + 49*a.gap 0 < 100*a.U 0) ∧
    (2*a.m ≤ i → a.U 0 + 1 - 2*a.m ≤ a.initPos i) := by
  have h := a.room 0
  unfold initPos
  split
  next e =>
    have := a.offset 0 i e
    simp only [F,Layout.U,Layout.gap,Nat.pow_zero,Nat.one_mul] at *
    omega
  omega

theorem initGood : Good 0 (2*a.U 0) a.initial := by
  refine ⟨seriesND ?_,by simp [initial],?_,by simp [initial]⟩
  · intro i j hi hj eq
    have h := a.initFacts i hi
    have g := a.initFacts j hj
    have r := a.room 0
    have v (i j : Nat) (lt : i < j) : a.Y 0 i < a.Y 0 j := by
      have := a.space 0 _ _ lt; omega
    have same : i < 2*a.m ↔ j < 2*a.m := by omega
    unfold initPos at eq
    split at eq <;> split at eq <;> first | omega |
      (by_cases p : i < j
       · have := v i j p; omega
       by_cases p : j < i
       · have := v j i p; omega
       omega)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
  have := a.initFacts i hi; omega

def ceiling (t : Nat) := if t < a.J then a.U t else a.U t + 3*a.gap t
def width (t : Nat) := if t < a.J then 2*a.m else a.m
def birth (t i : Nat) := a.ceiling t - (a.m-1-i)
def dropAt (t i : Nat) := a.ceiling t + a.Y (t+1) i - 4*a.D + 1
def stage (t : Nat) : Events :=
  ⟨if t < a.J then
      if t+1 < a.J then series (2*a.m) (fun i => 2*a.Z t i) else []
    else series a.m (fun i => 2*a.birth t i),
   series (a.width t) (a.dropAt t)⟩
def through : Nat → Events
  | 0 => a.initial
  | t+1 => (through t).join (a.stage t)

theorem birthFacts (t i) (ht : a.J ≤ t) (hi : i < a.m) :
    a.U t < a.birth t i ∧ a.birth t i ≤ a.U t + 3*a.gap t ∧
    a.birth t i + (a.m-1-i) = a.U t + 3*a.gap t := by
  have := a.room t
  unfold birth ceiling; split <;> omega

theorem dropFacts (t i) (ht : t ≤ a.J+1) (hi : i < a.width t) :
    100*a.ceiling t+100*a.U t+4973*a.gap t < 100*a.dropAt t i ∧
    100*a.dropAt t i < 100*a.ceiling t+100*a.U t+4976*a.gap t ∧
    a.dropAt t i % 2 = 1 ∧
    a.dropAt t i + 4*a.D = a.ceiling t + a.Y (t+1) i + 1 := by
  have := a.room t
  have := a.bandY t i ht (by unfold width at hi; split at hi <;> omega)
  have := a.Y4 (t+1) i (by omega)
  have := a.parity t
  unfold dropAt ceiling; split <;> omega

theorem goodStage (t) (ht : t ≤ a.J+1) : Good (2*a.U t) (2*a.U (t+1)) (a.stage t) := by
  have r := a.room t
  have e := a.Ustep t
  constructor
  · simp only [stage]
    split
    next lt =>
      split
      · exact seriesND (fun i j hi hj eq => a.Zinj t i j lt hi hj (by omega))
      simp
    next ge =>
      apply seriesND
      intro i j hi hj eq
      have := a.birthFacts t _ (by omega) hi
      have := a.birthFacts t _ (by omega) hj
      omega
  · apply seriesND
    intro i j hi hj eq
    have := a.dropFacts t i ht hi
    have := a.dropFacts t j ht hj
    by_cases p : i < j
    · have := a.space (t+1) i j p; omega
    by_cases p : j < i
    · have := a.space (t+1) j i p; omega
    omega
  · intro x hx
    simp only [stage] at hx
    split at hx
    next lt =>
      split at hx
      · obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
        have := a.Zband t i lt hi; omega
      contradiction
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have := a.birthFacts t i (by omega) hi; omega
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
  have := a.dropFacts t i ht hi
  unfold ceiling at this
  split at this <;> omega

theorem goodThrough (t) (ht : t ≤ a.J+2) : Good 0 (2*a.U t) (a.through t) ∧
    (a.through t).up.length = (a.through t).down.length +
      if t < a.J then 4*a.m else 2*a.m := by
  induction t with
  | zero => exact ⟨a.initGood,by simp [through,initial,a.Jpos]⟩
  | succ t ih =>
    have ⟨g,len⟩ := ih (by omega)
    rw [through]
    refine ⟨g.join (a.goodStage t (by omega)) (by omega) (by rw [a.Ustep]; omega),?_⟩
    simp only [join,stage,width,List.length_append]
    split at len <;> (repeat' split) <;> simp only [series_len,List.length_nil] <;> omega

def dips := (List.range a.m).flatMap (fun i =>
  ((List.range (a.R^3)).filter (a.allowed i)).map (a.site i))
def terminal : Events :=
  ⟨a.dips.map (·+1), series a.m a.C ++ a.dips ++
    series a.m (fun i => 2*(a.endU+60*a.endG+i)+1)⟩
def events := (a.through (a.J+2)).join a.terminal

theorem mem_dips (x) : x ∈ a.dips ↔
    ∃ i, i < a.m ∧ ∃ v, a.allowed i v = true ∧ a.site i v = x := by
  simp only [dips,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨i,hi,v,⟨_,hv⟩,e⟩; exact ⟨i,hi,v,hv,e⟩
  rintro ⟨i,hi,v,hv,e⟩; exact ⟨i,hi,v,⟨a.legal _ _ hv,hv⟩,e⟩

theorem dipsND : a.dips.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    apply mapND (List.Pairwise.filter _ List.nodup_range)
    intro v hv w hw e
    exact (a.siteUnique i i v w (List.mem_range.mp hi) (List.mem_range.mp hi)
      (List.mem_range.mp (List.mem_filter.mp hv).1)
      (List.mem_range.mp (List.mem_filter.mp hw).1) e).2
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj neq x hx y hy e
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  exact neq (a.siteUnique _ _ _ _ (List.mem_range.mp hi) (List.mem_range.mp hj)
    (List.mem_range.mp (List.mem_filter.mp hv).1)
    (List.mem_range.mp (List.mem_filter.mp hw).1) e).1

theorem dipBounds {x} (h : x ∈ a.dips) :
    2*a.endU+98*a.endG < x ∧ x+1 < 2*a.endU+100*a.endG ∧ x%4 = 1 := by
  obtain ⟨i,hi,v,hv,rfl⟩ := (a.mem_dips x).mp h
  exact a.siteBand i v hi (a.legal _ _ hv)

theorem isolated (x) (h : x ∈ a.dips) : x+1 ∉ a.dips := by
  intro g; have := a.dipBounds h; have := a.dipBounds g; omega

theorem terminalGood : Good (2*a.endU) (2*a.s) a.terminal := by
  let b := 2*a.endU+60*a.endG
  let d := 2*a.endU+100*a.endG
  have sz : 2*a.m < a.endG ∧ 0 < a.D := by
    have := a.room (a.J+2)
    unfold endG; omega
  have s := a.endEq
  have e (x) (hx : x ∈ series a.m a.C) :
      2*a.endU < x ∧ x ≤ b ∧ x%2=1 := by
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have := a.Cband i hi; unfold b; omega
  have f (x) (hx : x ∈ a.dips) : b < x ∧ x+1 < d ∧ x%2=1 := by
    have := a.dipBounds hx; unfold b d; omega
  have g (x) (hx : x ∈ series a.m (fun i => 2*(a.endU+60*a.endG+i)+1)) :
      d < x ∧ x ≤ 2*a.s ∧ x%2=1 := by
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx; unfold d; omega
  have nd : (series a.m a.C).Nodup := by
    have lt (i j) (h : i < j) (hj : j < a.m) : a.C i < a.C j := by
      rw [a.Cspace _ _ h hj]
      have := Nat.mul_pos (by omega : 0 < 750*a.D) (by omega : 0 < j-i)
      omega
    apply seriesND
    intro i j hi hj eq
    by_cases h : i < j
    · have := lt i j h hj; omega
    by_cases h : j < i
    · have := lt j i h hi; omega
    omega
  have b1 : 2*a.endU ≤ b := by unfold b; omega
  have b2 : b ≤ d := by unfold b d; omega
  have b3 : d ≤ 2*a.s := by unfold d; omega
  constructor
  · exact mapND a.dipsND (by intros; omega)
  · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨nd,a.dipsND,?_⟩,
      seriesND ?_,?_⟩
    · intro i hi j hj; have := e i hi; have := f j hj; omega
    · intro i j _ _ eq; omega
    intro x hx y hy
    have := g y hy
    rcases List.mem_append.mp hx with m|m
    · have := e _ m; omega
    have := f _ m; omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := f i hi; omega
  intro x hx
  simp only [terminal,List.mem_append] at hx
  rcases hx with (hx|hx)|hx
  · have := e _ hx; omega
  · have := f _ hx; omega
  have := g _ hx; omega

theorem eventLayout : Good 0 (2*a.s) a.events ∧ a.events.up.length = a.events.down.length := by
  obtain ⟨h,e⟩ := a.goodThrough (a.J+2) (by omega)
  refine ⟨h.join a.terminalGood (by omega) (by change 2*a.endU ≤ _; have := a.endEq; omega),?_⟩
  simp only [events,join,terminal,List.length_map,series_len,List.length_append]
  split at e <;> omega

#print axioms eventLayout
#print axioms siteUnique
end Plan
end Visits
