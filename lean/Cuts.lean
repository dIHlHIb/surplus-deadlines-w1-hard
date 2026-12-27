import Cursors
/- dIHlHIb. Two-cut counting, with the entry capacity and maximum tests.
   No role information is part of the partition. -/
namespace Visits
open List Path

structure Window where
  M : Nat
  V : Nat
  L : Nat
  Q : Nat
  H : Nat
  b : Nat
  first : Nat

namespace Window
variable (w : Window)
def early (ps : List Path) := ps.filter (fun p => dest w.M p ≤ w.Q)
def rest (ps : List Path) := ps.filter (fun p => !(dest w.M p ≤ w.Q))
def late (ps : List Path) := (w.rest ps).filter (fun p => dest w.M p ≤ w.V)
def kept (ps : List Path) := (w.rest ps).filter (fun p => !(dest w.M p ≤ w.V))

theorem parts (ps) : (w.early ps ++ w.late ps ++ w.kept ps).Perm ps := by
  rw [append_assoc]
  exact ((filter_append_perm _ (w.rest ps)).append_left _).trans (filter_append_perm _ ps)

@[simp] theorem inE (p ps) : p ∈ w.early ps ↔ p ∈ ps ∧ dest w.M p ≤ w.Q := by simp [early]
@[simp] theorem inL (p ps) :
    p ∈ w.late ps ↔ (p ∈ ps ∧ w.Q < dest w.M p) ∧ dest w.M p ≤ w.V := by simp [late,rest,and_assoc,and_left_comm,and_comm]
@[simp] theorem inK (p ps) :
    p ∈ w.kept ps ↔ (p ∈ ps ∧ w.Q < dest w.M p) ∧ w.V < dest w.M p := by simp [kept,rest,and_assoc,and_left_comm,and_comm]

structure Demand (ps : List Path) : Prop where
  ready : ∀ p ∈ ps, Active w.M p
  bands : w.M < w.L ∧ w.L ≤ w.Q ∧ w.Q < w.V ∧
    w.M+w.Q < 2*w.L-1 ∧ w.M+w.V < 2*w.Q ∧
    w.M+w.L < w.first ∧ w.first < 2*w.L
  before : ∀ h, 2*w.M ≤ h → h < w.first → ps.length ≤ liveCount h ps
  lower : ps.length ≤ liveCount (2*w.L-1) ps + w.b
  upper : ps.length ≤ liveCount (2*w.Q) ps + w.b

variable {w} {ps : List Path}
namespace Demand
theorem reach (a : w.Demand ps) {p} (hp : p ∈ ps) :
    w.first ≤ bill w.M p ∧ w.L < dest w.M p := by
  have b := a.bands
  have c := cut (a.ready _ hp)
  have d : w.first ≤ bill w.M p := by
    by_cases e : bill w.M p < w.first
    · let h := max (2*w.M) (bill w.M p)
      have u := liveFull (a.before h (by unfold h; omega) (by unfold h; omega)) _ hp
      have z := gap (h := h) (a.ready _ hp) (by unfold h; omega)
        (by unfold h bill; omega)
      omega
    omega
  unfold bill at *; omega

theorem earlyOff (a : w.Demand ps) {p h} (hp : p ∈ w.early ps)
    (lo : 2*w.L-1 ≤ h) (hi : h < 2*dest w.M p) : on h p = 0 := by
  obtain ⟨m,l⟩ := (inE _ _ _).mp hp
  have := a.bands; have := cut (a.ready _ m)
  exact gap (a.ready _ m) (by unfold bill; omega) hi

theorem count (a : w.Demand ps) :
    (w.early ps).length ≤ w.b ∧ (w.late ps).length ≤ w.b ∧
    ps.length ≤ (w.kept ps).length + 2*w.b := by
  have b := a.bands
  have m := (w.parts ps).length_eq
  simp only [length_append] at m
  have x := a.lower
  have y := a.upper
  rw [← livePerm (w.parts ps),live_append,live_append,dark (ps := w.early ps)
    (by intro p hp; have := a.reach ((inE _ _ _).mp hp).1
        exact a.earlyOff hp (by omega) (by omega))] at x
  rw [← livePerm (w.parts ps),live_append,live_append,dark (ps := w.late ps)
    (by intro p hp; obtain ⟨⟨m,l⟩,u⟩ := (inL _ _ _).mp hp
        have := cut (a.ready _ m)
        exact gap (a.ready _ m) (by unfold bill; omega) (by omega))] at y
  have := liveBound (2*w.L-1) (w.late ps)
  have := liveBound (2*w.L-1) (w.kept ps)
  have := liveBound (2*w.Q) (w.early ps)
  have := liveBound (2*w.Q) (w.kept ps); omega

theorem tight (a : w.Demand ps) (k : (w.kept ps).length + 2*w.b ≤ ps.length) :
    (w.early ps).length = w.b ∧ (w.late ps).length = w.b ∧
    (w.kept ps).length + 2*w.b = ps.length ∧
    ∀ p ∈ w.late ps, 2*w.L ≤ bill w.M p := by
  have m := (w.parts ps).length_eq
  simp only [length_append] at m
  have c := a.count
  refine ⟨by omega,by omega,by omega,?_⟩
  have x := a.lower
  rw [← livePerm (w.parts ps),live_append,live_append,dark (ps := w.early ps)
    (by intro p hp; have := a.reach ((inE _ _ _).mp hp).1
        exact a.earlyOff hp (by omega) (by omega))] at x
  have := liveBound (2*w.L-1) (w.kept ps)
  intro p hp
  have e := liveFull (h := 2*w.L-1) (ps := w.late ps) (by omega) _ hp
  have b := a.bands
  obtain ⟨⟨m,l⟩,_⟩ := (inL _ _ _).mp hp
  apply Nat.le_of_not_gt
  intro h
  have := gap (h := 2*w.L-1) (a.ready _ m) (by omega) (by omega); omega

-- In the tight case, if every late capacity has expired then every
-- early path must contribute. A crossing of half the upper bound is
-- impossible, even if the crossing is beyond H.
theorem maximum (a : w.Demand ps)
    (k : (w.kept ps).length + 2*w.b ≤ ps.length)
    (far : w.Q < w.H ∧ w.Q+w.V ≤ 2*w.H ∧ w.M+w.H < 2*w.L)
    (due : ∀ h, 2*w.L ≤ h → h ≤ 2*w.H → ps.length ≤ liveCount h ps + w.b)
    {T} (range : 2*w.L ≤ T ∧ T ≤ 2*w.Q)
    (mx : ∀ p ∈ w.late ps, bill w.M p ≤ T)
    {p} (hp : p ∈ w.early ps) : Active w.V p ∧ 2*pos w.V p ≤ T := by
  obtain ⟨ne,nl,nk,ge⟩ := a.tight k
  have b := a.bands
  have need (h) (lo : T ≤ h) (hi : h ≤ 2*w.H) : on h p = 1 := by
    have u := due h (by omega) hi
    have e : liveCount h (w.late ps) = 0 := by
      apply dark
      intro q hq
      have m := ((inL _ _ _).mp hq).1.1
      have := ge _ hq
      have := mx _ hq
      have := cut (a.ready _ m)
      exact gap (a.ready _ m) (by omega) (by unfold bill at *; omega)
    rw [← livePerm (w.parts ps),live_append,live_append,e] at u
    have := liveBound h (w.kept ps)
    exact liveFull (ps := w.early ps) (by omega) _ hp
  have s := (a.ready _ ((inE _ _ _).mp hp).1).1
  have surv : Active w.V p := by
    refine ⟨by omega,?_⟩
    apply Nat.lt_of_not_ge
    intro dead
    have oh := need T (by omega) (by omega)
    have atT : Active (T/2) p := by
      refine ⟨by omega,?_⟩
      by_cases e : T/2 < p.dst
      · exact e
      have := out T p (Or.inr (by omega)); omega
    have q := cut atT
    let h := min (2*dest (T/2) p-1) (2*w.H)
    have := need h (by unfold h; omega) (by unfold h; omega)
    have := gap atT (h := h) (by unfold h bill; omega) (by unfold h; omega)
    omega
  refine ⟨surv,?_⟩
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨x,hx,le,miss⟩ := jump surv (by omega : 2*p.src ≤ T) gt
  let h := min (2*x-1) (2*w.H)
  have := need h (by unfold h; omega) (by unfold h; omega)
  have := miss h (by unfold h; omega) (by unfold h; omega); omega

end Demand
end Window
end Visits
