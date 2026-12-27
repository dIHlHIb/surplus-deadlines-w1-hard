import Values
/- dIHlHIb. Generation and refresh itineraries. -/
namespace Visits
open List
theorem seriesConst (n c) : series n (fun _ => c) = List.replicate n c := by
  unfold series; rw [show (fun _ : Nat => c) = Function.const Nat c by rfl,map_const,length_range]

namespace Plan
variable (a : Plan) (d : Nat → Nat → Nat)

def first := series (4*a.m) a.initPos
def guard (t i : Nat) := if t = 0 then a.initPos (2*a.m+i) else a.Z (t-1) i
def guards (t) := if t < a.J then series (2*a.m) (a.guard t) else []
def lastEnds := series (2*a.m) a.last
def retired (t) := if t < a.J then [] else a.lastEnds

theorem guardBounds (t i) (ht : t < a.J) (hi : i < 2*a.m) :
    a.U t-a.D ≤ a.guard t i ∧ a.guard t i ≤ a.U t := by
  unfold guard
  split
  next e =>
    subst t
    have := a.room 0
    have := a.initFacts (2*a.m+i) (by omega)
    omega
  have h := a.Zband (t-1) i (by omega) hi
  rw [show t-1+1=t by omega] at h; omega

theorem firstEq : a.first = series (2*a.m) (a.valueAt d 0) ++ a.guards 0 := by
  rw [first,show 4*a.m=2*a.m+2*a.m by omega,seriesPlus,guards,if_pos a.Jpos]
  congr 1
  · exact seriesEq (by intro i hi; simp [initPos,hi,valueAt,loss,bill])

theorem nearND {t n : Nat} {y : Nat → Nat}
    (h : ∀ i, i < n → y i ≤ a.Y t i ∧ a.Y t i ≤ y i+a.D) :
    (series n y).Nodup := by
  have lt (i j) (p : i < j) (hj : j < n) : y i < y j := by
    have := a.space t i j p
    have := a.Dpos
    have := h i (by omega); have := h j hj; omega
  apply seriesND; intro i j hi hj e
  by_cases p : i < j
  · have := lt i j p hj; omega
  by_cases p : j < i
  · have := lt j i p hi; omega
  omega

theorem gen (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (t) (ht : t ≤ a.J) :
    Progress (a.U t) (a.through t) a.first (a.retired t)
      (series (2*a.m) (a.valueAt d t) ++ a.guards t) := by
  induction t with
  | zero =>
    have n := (pairwise_append.mp (pairwise_append.mp a.sourceFacts.1).1).1
    rw [← a.firstEq,retired,if_pos a.Jpos,through]
    have b (x) (hx : x ∈ a.first) : 1 ≤ x ∧ x ≤ a.U 0 := by
      obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
      have := a.initFacts _ hi; omega
    have := Progress.start a.first n b
    rw [show a.initial = ⟨twice a.first,[]⟩ by simp [initial,first]]
    exact this
  | succ t ih =>
    have prev := ih (by omega)
    have gz : a.guard (t+1) = a.Z t := by funext i; simp [guard]
    have uv : a.U t ≤ a.U (t+1) := by rw [a.Ustep]; omega
    have z : (a.retired (t+1) ++ a.guards (t+1)).Perm
        (series (2*a.m) (a.chosen d t)) := by
      apply Perm.trans _ (a.chosenPerm d h t ht).symm
      unfold retired guards
      split
      · simp [gz]
      next no =>
        have e : t=a.J-1 := by omega
        subst t
        rw [append_nil,lastEnds]
        have eq := seriesEq (n := 2*a.m) (f := a.Z (a.J-1)) (g := a.last)
          (fun i _ => a.lastZ i)
        rw [eq]
    have token (i) (hi : i < 2*a.m) :
        a.U t < a.valueAt d (t+1) i ∧ a.valueAt d (t+1) i ≤ a.U t+51*a.gap t := by
      have := a.bandY t i (by omega) hi
      have := a.valueBounds d h sum _ _ ht hi
      have := a.room t; omega
    have bound (x) (hx : x ∈ a.guards (t+1)) :
        a.U t+51*a.gap t < x ∧ x ≤ a.U (t+1) := by
      unfold guards at hx
      split at hx
      · obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
        have := a.guardBounds (t+1) i (by omega) hi
        have := a.room t; rw [a.Ustep] at *; omega
      contradiction
    have n : ([] ++ series (2*a.m) (a.valueAt d (t+1)) ++ a.guards (t+1)).Nodup := by
      rw [nil_append]
      apply pairwise_append.mpr
      refine ⟨a.nearND (t := t+1) (by
        intro i hi; have := a.valueBounds _ h sum _ _ ht hi; omega),?_,?_⟩
      · unfold guards
        split
        · rw [gz]
          exact seriesND (fun i j hi hj => a.Zinj _ i j ht hi hj)
        simp
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
      have := token i hi; have := bound y hy; omega
    have b (x) (hx : x ∈ [] ++ series (2*a.m) (a.valueAt d (t+1)) ++ a.guards (t+1)) :
        a.U t < x ∧ x ≤ a.U (t+1) := by
      rw [nil_append] at hx
      rcases mem_append.mp hx with hx|hx
      · obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
        have := token i hi; rw [a.Ustep]; omega
      have := bound _ hx; omega
    have e := Progress.exchange (X := a.valueAt d t) (G := a.guard t)
      (wait := []) (C := a.dropAt t) (extra := (a.stage t).up)
      prev uv (by simp [guards,show t < a.J by omega]) z n b
    have q := e (by
      intro i hi
      have := a.room t
      have := a.valueBounds _ h sum t i (by omega) hi
      have := a.chooseBounds _ h t i ht hi
      have := a.guardBounds t i ht hi
      have := token i hi
      have := a.valueBounds _ h sum (t+1) i ht hi
      have := a.valueStep _ h sum t i ht hi
      have dr := a.dropFacts t i (by omega) (by simp [width,show t < a.J by omega,hi])
      simp only [ceiling,if_pos (show t < a.J by omega)] at dr
      have := a.Ustep t
      omega) (by
        simp only [stage,if_pos (show t < a.J by omega),guards,nil_append]
        split <;> simp [guard,twiceSeries]; rfl)
    have endPrev : a.retired t = [] := if_pos (show t < a.J by omega)
    simpa only [through,endPrev,nil_append,append_nil,stage,width,
      if_pos (show t < a.J by omega)] using q

def waitA := series a.m (fun i => a.valueAt d a.J (a.m+i))

theorem refresh {src dst} (h : a.columns d) (sum : totalTo a.J a.wt = a.total)
    (t) (lo : a.J ≤ t) (ht : t ≤ a.J+1)
    (prev : Progress (a.U t) (a.through t) src dst
      (series a.m (a.freshVal d t) ++ a.waitA d)) :
    Progress (a.U (t+1)) (a.through (t+1)) (src++series a.m (a.birth t))
      (dst++replicate a.m (a.U (t+1)))
      (series a.m (a.freshVal d (t+1)) ++ a.waitA d) := by
  have uv : a.U t ≤ a.U (t+1) := by rw [a.Ustep]; omega
  have r := a.room t
  have token (i) (hi : i < a.m) : a.U t+3*a.gap t < a.freshVal d (t+1) i ∧
      a.freshVal d (t+1) i ≤ a.U (t+1) := by
    have := a.bandY t i ht (by omega)
    have := a.freshBounds d h sum (t+1) i (by omega) (by omega) hi; omega
  have n : (series a.m (a.birth t) ++ series a.m (a.freshVal d (t+1)) ++ []).Nodup := by
    rw [append_nil]
    refine pairwise_append.mpr ⟨seriesND ?_,a.nearND (t := t+1) ?_,?_⟩
    · intro i j hi hj e
      have := a.birthFacts _ _ lo hi; have := a.birthFacts _ _ lo hj; omega
    · intro i hi
      have := a.freshBounds _ h sum (t+1) i (by omega) (by omega) hi; omega
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_series.mp hy
    have := a.birthFacts _ _ lo hi; have := token _ hj; omega
  have e := Progress.exchange (X := a.freshVal d t) (G := a.birth t)
    (wait := a.waitA d) (C := a.dropAt t) (extra := (a.stage t).up)
    (Z := fun _ => a.U (t+1)) (sink := replicate a.m (a.U (t+1)))
    prev uv (by rw [append_assoc,append_assoc]; exact perm_append_comm.append_left _)
    (by rw [append_nil,seriesConst]) n
  have q := e (by
    intro x hx
    rw [append_nil] at hx
    rcases mem_append.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
      have := a.birthFacts _ _ lo hi; rw [a.Ustep]; omega
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx; have := token _ hi; omega) (by
      intro i hi
      have := token i hi
      have := a.birthFacts _ _ lo hi
      have := a.freshBounds _ h sum t i lo (by omega) hi
      have := a.freshBounds _ h sum (t+1) i (by omega) (by omega) hi
      have := a.refreshStep _ h sum t i lo ht hi
      have dr := a.dropFacts t i ht (by simp [width,show ¬ t < a.J by omega,hi])
      simp only [ceiling,if_neg (show ¬ t < a.J by omega)] at dr
      have := a.Ustep t; dsimp only; omega) (by simp [stage,show ¬t < a.J by omega])
  simpa only [through,append_nil,stage,width,if_neg (show ¬ t < a.J by omega)] using q
end Plan
end Visits
