import Births
/- dIHlHIb. Retention is forced in the two refresh stages. -/
namespace Visits
open List Path

theorem filterFull {α : Type} {p : α → Bool} {l : List α}
    (e : (l.filter p).length = l.length) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [filter_cons] at e ⊢
    have := length_filter_le p l
    split at e <;> simp_all only [length_cons,↓reduceIte,cons.injEq,true_and] <;> first | omega | exact ih (by omega)

theorem pathCancel {x y u v : List Path}
    (e : (x++y).Perm (u++v)) (p : x.Perm u) : y.Perm v := by
  classical
  exact cancel p e

theorem selectPaths {x y u v : List Path} (e : (x++y).Perm (u++v))
    (len : x.length = u.length)
    (f : Path → Bool) (a : ∀ p ∈ x, f p = true) (b : ∀ p ∈ v, f p = false) :
    x.Perm u ∧ y.Perm v := by
  have q := e.filter f
  rw [filter_append,filter_append,filter_eq_self.mpr a,
    (filter_eq_nil_iff (l := v)).mpr (by simpa using b),append_nil] at q
  have h := q.length_eq
  rw [length_append] at h
  have := length_filter_le f u
  rw [length_eq_zero_iff.mp (by omega : (y.filter f).length = 0),append_nil,
      filterFull (by omega : (u.filter f).length = u.length)] at q
  exact ⟨q,pathCancel e q⟩

theorem countTwo {n : Nat} {f g : Nat → Nat} {z : Nat}
    (b : ∀ i, i < n → z < f i ∨ z < g i) :
    leCount (series n f) z + leCount (series n g) z ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have more (x) : series (n+1) x = series n x ++ [x n] := by simp [series,range_succ]
    have := ih (by intro i hi; apply b; omega)
    have := b n (by omega)
    rw [more,more,le_append,le_append,le_cons,le_cons]
    have e : leCount [] z = 0 := rfl
    rw [e]; (repeat' split) <;> omega

namespace Plan
variable {a : Plan} {ps : List Path}
namespace Routing
variable (g : a.Routing ps)
include g

theorem keptBound {t} (ht : t ≤ a.J+1) :
    (a.kept t ps).length ≤ leCount (front (a.U (t+1)) ps) (a.U t+3*a.gap t) := by
  have z := (g.survives ht).map (pos (a.U (t+1)))
  unfold front
  rw [le_perm z,map_append,le_append,full (l := (a.kept t ps).map _) (by
    intro x hx; obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    exact (a.entryLemmas ht hp).2.2),length_map]; omega

theorem tightSecond : a.Tight (a.J+1) ps := by
  obtain ⟨E,T,e,t,age⟩ := g.ageBound
  let b := a.U (a.J+1)+3*a.gap (a.J+1)
  have eq : a.endU = a.U (a.J+1)+100*a.gap (a.J+1) := a.Ustep _
  have eg : a.endG = 100*a.gap (a.J+1) := a.nextGap _
  have r := a.room (a.J+1)
  have two (i) (hi : i < a.m) : b < pos a.endU (E i) ∨ b < pos a.endU (T i) := by
    have := (age i hi).2; unfold b; omega
  have d := countTwo two
  have p := a.finalWindow.parts (active a.endU ps)
  have z := length_eq_zero_iff.mp g.endCounts.2.2.1
  rw [z,append_nil] at p
  have q := ((e.append t).trans p).map (pos a.endU)
  rw [map_append,tabMap,tabMap] at q
  rw [← le_append,le_perm q] at d
  have := g.keptBound (t := a.J+1) (by omega)
  change leCount (front (a.U (a.J+1+1)) ps) (a.U (a.J+1)+3*a.gap (a.J+1)) ≤ a.m at d
  unfold Tight entering
  rw [g.input _ (by omega)]
  simp only [width,sizeIn,if_neg (by omega : ¬a.J+1 < a.J)]; omega

theorem refreshGuard {t} (lo : a.J ≤ t) (ht : t ≤ a.J+1)
    {p} (hp : p ∈ a.early t ps) : a.U t < p.src := by
  obtain ⟨m,d⟩ := (Window.inE _ _ _).mp hp
  have x := (g.stageTests _ ht).reach m
  have b := a.dropFacts t 0 ht (a.widthPos _)
  have r := g.refreshStill _ lo ht _ m
  have z := a.room t
  simp only [window,Path.bill,ceiling,if_neg (by omega : ¬ t < a.J)] at *
  omega

theorem refreshInput {t} (lo : a.J ≤ t) (ht : t ≤ a.J+1) (k : a.Tight t ps) :
    (active (a.U t) ps).Perm (a.late t ps ++ a.kept t ps) := by
  let f (p : Path) := decide (p.src ≤ a.U t)
  have eq : active (a.U t) ps = (a.entering t ps).filter f := by
    unfold entering active; rw [filter_filter]
    apply filter_congr
    intro p hp
    have := a.sinkStage _ ht (g.support hp).2
    have := a.ceilBand t
    simp only [window] at *
    apply Bool.eq_iff_iff.mpr; simp [f]; omega
  have pp := (a.window t).parts (a.entering t ps)
  rw [append_assoc] at pp
  have no : (a.early t ps).filter f = [] := by
    apply filter_eq_nil_iff.mpr
    intro p m; simp [f,g.refreshGuard lo ht m]
  have q := pp.symm.filter f
  change ((a.entering t ps).filter f).Perm ((a.early t ps++(a.late t ps++a.kept t ps)).filter f) at q
  rw [← eq,filter_append,no,nil_append] at q
  have n := q.length_eq
  have d := g.divide ht k
  have u : (a.entering t ps).length = a.sizeIn t := g.input _ ht
  have e := g.exitLen t (by omega)
  simp only [sizeIn,width,if_neg (by omega : ¬t < a.J)] at d u e
  rw [filterFull (by rw [length_append]; omega :
    ((a.late t ps++a.kept t ps).filter f).length = (a.late t ps++a.kept t ps).length)] at q
  exact q

theorem refreshOutput {t} (lo : a.J ≤ t) (ht : t ≤ a.J+1) (k : a.Tight t ps) :
    (active (a.U (t+1)) ps).Perm (a.early t ps ++ a.kept t ps) := by
  have := g.exitSplit ht k
  rw [if_neg (by omega : ¬t+1 < a.J),append_nil] at this
  exact this

theorem refreshLate {t} (lo : a.J ≤ t) (ht : t ≤ a.J+1) (k : a.Tight t ps)
    {p} (hp : p ∈ a.late t ps) :
    10*a.U t ≤ 10*pos (a.U t) p + 7*a.gap t := by
  have m := (g.refreshInput lo ht k).mem_iff.mpr (mem_append_left _ hp)
  rw [← (g.oldRefresh lo ht m).2]
  exact (g.lateAge ht k hp).1

theorem tightFirst : a.Tight a.J ps := by
  have b := g.keptBound (t := a.J) (by omega)
  have k := g.tightSecond
  have d := g.divide (by omega) k
  have u : (a.entering (a.J+1) ps).length = a.sizeIn (a.J+1) := g.input _ (by omega)
  have p := (g.refreshInput (by omega) (by omega) k).map (pos (a.U (a.J+1)))
  unfold front at b
  rw [le_perm p,map_append,le_append,noneBefore (l := (a.late (a.J+1) ps).map _) (by
    intro x hx; obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
    have h := g.refreshLate (by omega) (by omega) k hq
    have := a.room a.J
    have := a.Ustep a.J; rw [Layout.nextGap] at h
    omega)] at b
  have l := le_bound ((a.kept (a.J+1) ps).map (pos (a.U (a.J+1)))) (a.U a.J+3*a.gap a.J)
  rw [length_map] at l
  unfold Tight entering
  rw [g.input _ (by omega)]
  simp only [sizeIn,width,if_neg (by omega : ¬ a.J+1 < a.J),
    if_neg (by omega : ¬a.J < a.J)] at u d ⊢
  omega

theorem sameWait :
    (a.early a.J ps).Perm (a.late (a.J+1) ps) ∧
    (a.kept a.J ps).Perm (a.kept (a.J+1) ps) := by
  have u := g.refreshOutput (Nat.le_refl _) (by omega) g.tightFirst
  have v := g.refreshInput (by omega) (by omega) g.tightSecond
  have eq := v.symm.trans u
  have l := (g.divide (by omega) g.tightFirst).1
  have r := (g.divide (by omega) g.tightSecond).2.1
  simp [width,show ¬ a.J+1<a.J by omega] at l r
  have h := selectPaths eq (r.trans l.symm)
    (fun p => decide (a.U a.J+3*a.gap a.J < pos (a.U (a.J+1)) p))
    (by
      intro p hp
      have z := g.refreshLate (by omega) (by omega) g.tightSecond hp
      have := a.Ustep a.J; rw [Layout.nextGap] at z
      have := a.room a.J; exact decide_eq_true (by omega))
    (by intro p hp; exact decide_eq_false (Nat.not_lt_of_ge (a.entryLemmas (by omega) hp).2.2))
  exact ⟨h.1.symm,h.2.symm⟩
end Routing
end Plan
end Visits
