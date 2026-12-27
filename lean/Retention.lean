import Ordering
/- dIHlHIb. Backward forcing. All quantifiers concern arbitrary paths. -/
namespace Visits
open List Path
namespace Plan
variable (a : Plan)
def entering (t : Nat) (ps) := active (a.ceiling t) ps
def early (t : Nat) (ps) := (a.window t).early (a.entering t ps)
def late (t : Nat) (ps) := (a.window t).late (a.entering t ps)
def kept (t : Nat) (ps) := (a.window t).kept (a.entering t ps)
def Tight (t : Nat) (ps) :=
  (a.kept t ps).length + 2*a.width t ≤ (a.entering t ps).length

theorem widthPos (t) : 0 < a.width t := by have := a.mpos; unfold width; split <;> omega

theorem ceilBand (t) : a.U t ≤ a.ceiling t ∧ a.ceiling t ≤ a.U t+3*a.gap t := by
  unfold ceiling; split <;> omega

theorem entryLemmas {t p ps} (_ht : t ≤ a.J+1) (hp : p ∈ a.kept t ps) :
    p ∈ active (a.U (t+1)) ps ∧ pos (a.U (t+1)) p = pos (a.ceiling t) p ∧
      pos (a.U (t+1)) p ≤ a.U t+3*a.gap t := by
  obtain ⟨⟨m,_⟩,d⟩ := (Window.inK _ _ _).mp hp
  obtain ⟨m,b⟩ := inActive.mp m
  have e : a.U (t+1) < dest (a.ceiling t) p := d
  have u := a.ceilBand t
  have := a.Ustep t
  have c := cut b
  have := (stable b (by omega) e).1
  rw [inActive]; unfold Active at *; exact ⟨⟨m,by omega⟩,by omega⟩

variable {a} {ps : List Path}
namespace Routing
variable (g : a.Routing ps)
include g

theorem exitLen (t) (ht : t ≤ a.J+2) :
    (active (a.U t) ps).length = if t < a.J then 4*a.m else 2*a.m := by
  have := g.lengthAt (a.U t)
  have := a.countsAt t ht
  omega

theorem divide {t} (ht : t ≤ a.J+1) (k : a.Tight t ps) :
    (a.early t ps).length = a.width t ∧ (a.late t ps).length = a.width t ∧
    (a.kept t ps).length + 2*a.width t = (a.entering t ps).length ∧
    ∀ p ∈ a.late t ps, 2*(a.window t).L ≤ Path.bill (a.ceiling t) p :=
  (g.stageTests _ ht).tight k

theorem lateAge {t} (ht : t ≤ a.J+1) (k : a.Tight t ps) {p} (hp : p ∈ a.late t ps) :
    10*a.U t ≤ 10*pos (a.ceiling t) p + 7*a.gap t ∧
    a.U t+90*a.gap t < dest (a.ceiling t) p := by
  have b := (g.divide ht k).2.2.2 p hp
  obtain ⟨⟨m,_⟩,e⟩ := (Window.inL _ _ _).mp hp
  have c := cut (inActive.mp m).2
  have := a.Ustep t
  have := a.room t
  have := a.ceilBand t
  have hundred : a.gap t % 100 = 0 := by
    cases t with
    | zero => simp [Layout.gap,Layout.G]; omega
    | succ t => rw [Layout.nextGap]; omega
  simp only [window,Path.bill] at b e; omega

theorem maxOut {t} (ht : t ≤ a.J+1) (k : a.Tight t ps)
    {B} (mx : ∀ p ∈ a.late t ps, pos (a.ceiling t) p ≤ B)
    {p} (hp : p ∈ a.early t ps) :
    p ∈ active (a.U (t+1)) ps ∧ 2*pos (a.U (t+1)) p ≤ B+a.U (t+1) := by
  let w := a.window t
  have test := g.stageTests _ ht
  have b := a.windowFacts t ht
  have d := g.divide ht k
  have ne : a.late t ps ≠ [] := by
    have size := d.2.1; have := a.widthPos t
    intro e; rw [e,length_nil] at size; omega
  obtain ⟨q,m⟩ := exists_mem_of_ne_nil _ ne
  have c := d.2.2.2 _ m
  have u := mx q m
  have l := ((Window.inL _ _ _).mp m).2
  have gq := cut (inActive.mp ((Window.inL _ _ _).mp m).1.1).2
  let T := min B w.M + w.V
  have bounds : 2*w.L ≤ T ∧ T ≤ 2*w.Q := by
    unfold T w; unfold Path.bill at c; simp only [window] at *; omega
  have guard (r) (hr : r ∈ a.late t ps) : Path.bill (a.ceiling t) r ≤ T := by
    obtain ⟨⟨n,_⟩,v⟩ := (Window.inL _ _ _).mp hr
    have := mx r hr
    have := cut (inActive.mp n).2
    unfold Path.bill T w; simp only [window] at *; omega
  have z := test.maximum k (by omega) (by
    intro h lo hi; apply g.stageDue _ ht <;> simp only [window] at * <;> omega) bounds guard hp
  have m' := (inActive.mp ((Window.inE _ _ _).mp hp).1).1
  exact ⟨inActive.mpr ⟨m',z.1⟩,Nat.le_trans z.2 (Nat.add_le_add_right (Nat.min_le_left ..) _)⟩

theorem maxSimple {t} (ht : t ≤ a.J+1) (k : a.Tight t ps)
    {p} (hp : p ∈ a.early t ps) :
    p ∈ active (a.U (t+1)) ps ∧ 2*pos (a.U (t+1)) p ≤ a.ceiling t+a.U (t+1) :=
  g.maxOut ht k (fun _ m => (cut (inActive.mp ((Window.inL _ _ _).mp m).1.1).2).2.2.1) hp

theorem survives {t} (ht : t ≤ a.J+1) :
    (active (a.U (t+1)) ps).Perm
      ((a.early t ps).filter (fun p => decide (a.U (t+1) < p.dst)) ++
       (a.late t ps).filter (fun p => decide (a.U (t+1) < p.dst)) ++ a.kept t ps) := by
  let f (p : Path) := decide (a.U (t+1) < p.dst)
  have eq : active (a.U (t+1)) ps = (a.entering t ps).filter f := by
    unfold entering active; rw [filter_filter]
    apply filter_congr
    intro p hp
    have := a.sourceStage _ ht (g.support hp).1
    have := a.Ustep t; have := a.ceilBand t
    apply Bool.eq_iff_iff.mpr; simp [f]; omega
  have all : (a.kept t ps).filter f = a.kept t ps := filter_eq_self.mpr (by
    intro p m; exact decide_eq_true (inActive.mp (a.entryLemmas ht m).1).2.2)
  have p := ((a.window t).parts (a.entering t ps)).symm.filter f
  rw [filter_append,filter_append] at p
  rw [eq,← all]
  exact p

theorem exitSplit {t} (ht : t ≤ a.J+1) (k : a.Tight t ps) :
    (active (a.U (t+1)) ps).Perm (a.early t ps ++
       (if t+1 < a.J then a.late t ps else []) ++ a.kept t ps) := by
  let f (p : Path) := decide (a.U (t+1) < p.dst)
  have u : (a.early t ps).filter f = a.early t ps :=
    filter_eq_self.mpr (by intro p hp; exact decide_eq_true (inActive.mp (g.maxSimple ht k hp).1).2.2)
  have z := g.survives ht
  rw [u] at z
  split
  next gen =>
    have e : (a.late t ps).filter f = a.late t ps := by
      apply filter_eq_self.mpr
      intro p hp
      have m := (inActive.mp ((Window.inL _ _ _).mp hp).1.1).1
      have := a.sinkZone (g.support m).2
      have := a.beforeLast gen
      have := a.endEq; exact decide_eq_true (by omega)
    rw [e] at z; exact z
  next last =>
    have len := z.length_eq
    simp only [length_append,g.exitLen (t+1) (by omega),if_neg last] at len
    have b := g.divide ht k
    have h : (a.entering t ps).length = a.sizeIn t := g.input _ ht
    have nil : (a.late t ps).filter f = [] := by
      apply length_eq_zero_iff.mp
      unfold f
      simp only [sizeIn,width] at b h
      split at h <;> split at b <;> omega
    rw [nil] at z; exact z

end Routing
end Plan
end Visits
