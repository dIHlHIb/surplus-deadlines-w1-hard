import Std
/- dIHlHIb. A local version of the rank argument, Section 8.
   Index early paths by first arrival, late paths by input, NOT by capacity. -/
namespace Visits.Ranks
open Classical
noncomputable def count (f : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + if f n then 1 else 0

private theorem lim (f : Nat → Prop) (n k : Nat)
    (h : ∀ j, k ≤ j → j < n → ¬f j) :
    count f n ≤ k ∧ (k ≤ count f n → ∀ i, i < k → f i) := by
  induction n generalizing k with
  | zero =>
    simp only [count]; constructor
    · omega
    · intros; omega
  | succ n ih =>
    rw [count]
    by_cases hn : k ≤ n
    · rw [if_neg (h _ hn (by omega)), Nat.add_zero]
      exact ih k fun j hj h' => h j hj (by omega)
    have ⟨bound,full⟩ := ih n (by intros; omega)
    split
    · refine ⟨by omega,fun h' i hi => ?_⟩
      by_cases hi' : i < n
      · exact full (by omega) i hi'
      have : i = n := by omega
      subst i; assumption
    · exact ⟨by omega,by intros; omega⟩

private theorem atLeast (f : Nat → Prop) (n k : Nat) (hk : k ≤ n)
    (h : ∀ j, j < k → f j) : k ≤ count f n := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases hn : k ≤ n
    · have := ih k hn h; omega
    rw [if_pos (h _ (by omega))]
    have := ih n (by omega) (fun j hj => h _ (by omega))
    omega

-- From the first arrival onward. The last start gets unlimited credit.
def live (a : Nat) (ps : List Nat) (h : Nat) : Prop :=
  match ps with
  | [] => 2*a ≤ h
  | p::tail => (2*a ≤ h ∧ h < a+p) ∨ live p tail h

def walk (V a : Nat) (ps : List Nat) : Prop :=
  match ps with
  | [] => a ≤ V
  | p::tail => a < p ∧ walk V p tail
def last (a : Nat) : List Nat → Nat
  | [] => a
  | p::ps => last p ps

private theorem before {V a h : Nat} {ps : List Nat}
    (w : walk V a ps) (e : live a ps h) : 2*a ≤ h := by
  induction ps generalizing a with
  | nil => exact e
  | cons p ps ih =>
    rw [live] at e
    rw [walk] at w
    rcases e with e|e
    · exact e.1
    have := ih w.2 e; omega

private theorem jump {V a t : Nat} {ps : List Nat}
    (w : walk V a ps) (ha : 2*a ≤ t) (hl : t < 2*last a ps) :
    ∃ p, t < 2*p ∧ p ≤ V ∧ ∀ h, t/2 + p ≤ h → h < 2*p → ¬live a ps h := by
  induction ps generalizing a with
  | nil => rw [last] at hl; omega
  | cons p ps ih =>
    rw [last] at hl
    rw [walk] at w
    by_cases le : 2*p ≤ t
    · obtain ⟨x,hx,hv,miss⟩ := ih w.2 le hl
      refine ⟨x,hx,hv,fun h h1 h2 e => ?_⟩
      rw [live] at e
      exact miss h h1 h2 (e.resolve_left (by omega))
    have bound {a ps} (u : walk V a ps) : a ≤ V := by
      induction ps generalizing a with
      | nil => exact u
      | cons b bs ih => rw [walk] at u; have := ih u.2; omega
    refine ⟨p,by omega,bound w.2,fun h h1 h2 e => ?_⟩
    rw [live] at e
    have := before w.2 (e.resolve_left (by omega)); omega

structure Stage where
  b : Nat
  D : Nat
  Q : Nat
  V : Nat
  H : Nat
  L : Nat
  Y : Nat → Nat
  e : Nat → Nat
  t : Nat → Nat
  moves : Nat → List Nat

namespace Stage
variable (s : Stage)
def onAt (i h : Nat) := live (s.e i) (s.moves i) h

-- In the tight two-cut case, retained paths can give at most one
-- unit each. Throughout [2L,2H] the late paths cannot contribute again.
structure Tests : Prop where
  walkOK : ∀ i, i < s.b → walk s.V (s.e i) (s.moves i)
  ordered : ∀ i j, i ≤ j → j < s.b → s.e i ≤ s.e j
  space : ∀ i j, i < j → j < s.b → s.Y i + 8*s.D + 2 ≤ s.Y j
  bounds : ∀ i, i < s.b → s.L ≤ s.e i ∧ s.e i ≤ s.Q ∧
    s.Y i ≤ s.Q ∧ 2*s.L ≤ s.t i ∧ s.t i ≤ 2*s.Y i
  far : s.Q + s.V ≤ 2*s.H ∧ s.Q < s.H
  -- At C_i - 1 every early arrival below Y_i - 4D costs an absence.
  drop : ∀ i, i < s.b → count (fun j => s.e j + 4*s.D < s.Y i) s.b ≤ i
  cover : ∀ h, 2*s.L ≤ h → h ≤ 2*s.H →
    count (fun j => s.t j ≤ h) s.b ≤ count (fun j => s.onAt j h) s.b

variable {s}
theorem low (a : s.Tests) {i : Nat} (hi : i < s.b) : s.Y i ≤ s.e i + 4*s.D := by
  apply Nat.le_of_not_gt
  intro h
  have more := atLeast ( fun j => s.e j + 4*s.D < s.Y i) _ (i+1) hi
    (by intro j hj; have := a.ordered j i (by omega) hi; omega)
  have := a.drop i hi; omega

private theorem needed (a : s.Tests) {h k : Nat} (hk : k ≤ s.b)
    (hl : 2*s.L ≤ h) (hu : h ≤ 2*s.H)
    (due : ∀ j, j < k → s.t j ≤ h)
    (later : ∀ j, k ≤ j → j < s.b → h < 2*s.e j) :
    ∀ i, i < k → s.onAt i h := by
  apply (lim (fun j => s.onAt j h) s.b k ?_).2
  · exact Nat.le_trans (atLeast _ _ _ hk due) (a.cover _ hl hu)
  intro j hj hj' on
  exact Nat.not_le_of_lt (later _ hj hj') (before (a.walkOK _ hj') on)


theorem capacity (a : s.Tests) {i : Nat} (hi : i < s.b) : 2*s.e i ≤ s.t i := by
  have bi := a.bounds _ hi
  have li := low a hi
  have far := a.far
  let h := max (s.t i) (2*(s.Y i - (8*s.D+2)))
  have h1 : 2*s.L ≤ h := by unfold h; omega
  have h2 : h ≤ 2*s.H := by unfold h; omega
  have due (j) (hj : j < i+1) : s.t j ≤ h := by
    by_cases he : j = i
    · subst j; exact Nat.le_max_left ..
    have := a.space j i (by omega) hi
    have := a.bounds j (by omega)
    unfold h; omega
  have later (j) (hj : i+1 ≤ j) (hb : j < s.b) : h < 2*s.e j := by
    have := low a hb
    have := a.space i j hj hb
    unfold h; omega
  have := before (a.walkOK _ hi) (needed a hi h1 h2 due later i (by omega))
  unfold h at this; omega

-- No upper bound on the number of extra moves.
theorem rank (a : s.Tests) {i : Nat} (hi : i < s.b) :
    s.Y i ≤ s.e i + 4*s.D ∧ s.e i ≤ last (s.e i) (s.moves i) ∧
    2*last (s.e i) (s.moves i) ≤ s.t i ∧ s.t i ≤ 2*s.Y i := by
  have le {x ps} (w : walk s.V x ps) : x ≤ last x ps := by
    induction ps generalizing x with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      rw [walk] at w; rw [last]; have := ih w.2; omega
  have bi := a.bounds _ hi
  have ci := capacity a hi
  have far := a.far
  refine ⟨low a hi,le (a.walkOK _ hi),?_,bi.2.2.2.2⟩
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨p,hp,pv,miss⟩ := jump (a.walkOK _ hi) ci gt
  have proceed (k : Nat) (ik : i < k) (kb : k ≤ s.b)
      (past : ∀ j, j < k → s.t j < 2*p) : False := by
    induction hn : s.b-k using Nat.strongRecOn generalizing k with
    | ind n ih =>
      by_cases endCase : k = s.b
      · let h := min (2*p-1) (2*s.H)
        have due (j) (hj : j < k) : s.t j ≤ h := by
          have := past j hj
          have := a.bounds j (by omega)
          unfold h; omega
        have live' := needed a kb (Nat.le_trans bi.2.2.2.1 (due _ ik))
          (by unfold h; omega) due (by intros; omega) i ik
        exact miss h (by unfold h; omega) (by unfold h; omega) live'
      have hk : k < s.b := by omega
      have bk := a.bounds _ hk
      by_cases high : s.Y k < p
      · apply ih (s.b-(k+1)) (by omega) (k+1) (by omega) (by omega) _ rfl
        intro j hj
        by_cases he : j = k
        · subst j; omega
        exact past _ (by omega)
      let h := min (2*p-1) (2*s.e k-1)
      have due (j) (hj : j < k) : s.t j ≤ h := by
        have := past j hj
        have := a.space j k hj hk
        have := low a hk
        have := a.bounds j (by omega)
        unfold h; omega
      have later (j) (hj : k ≤ j) (hb : j < s.b) : h < 2*s.e j := by
        have := a.ordered k j hj hb
        have := a.space i k ik hk
        have := low a hk
        unfold h; omega
      have live' := needed a kb (Nat.le_trans bi.2.2.2.1 (due _ ik))
        (by unfold h; omega) due later i ik
      have := low a hk
      have := a.space i k ik hk
      exact miss h (by unfold h; omega) (by unfold h; omega) live'
  apply proceed (i+1) (by omega) hi
  intro j hj
  by_cases h : j = i
  · subst j; exact hp
  have := a.space j i (by omega) hi
  have := a.bounds j (by omega)
  have := low a hi
  omega

theorem orderedCaps (a : s.Tests) {i j : Nat} (lt : i < j) (hb : j < s.b) :
    s.t i < s.t j := by
  have := a.space i j lt hb
  have := a.bounds i (by omega)
  have := low a hb
  have := capacity a hb
  omega


def sample : Stage := ⟨2,1,60,100,90,40,fun i => 45+12*i,fun i => 41+13*i,
  fun i => 86+26*i,fun i => if i = 0 then [43] else []⟩

private theorem sampleOK : sample.Tests := by
  constructor
  · intro i hi; change i < 2 at hi; simp [sample,walk]; split <;> simp [walk] <;> omega
  · simp [sample]; intros; omega
  · simp [sample]; intros; omega
  · simp [sample]; intros; omega
  · decide
  · intro i hi; change i < 2 at hi; simp [sample,count]; (repeat' split) <;> omega
  · intro h _ _
    simp [sample,count,onAt,live]
    (repeat' split) <;> omega

example : 2*last 41 [43] ≤ 86 := (rank sampleOK (i := 0) (by decide)).2.2.1
example : sample.t 0 < sample.t 1 := orderedCaps sampleOK (by decide) (by decide)
end Stage

-- Terminal cuts. A unit of missing coverage is possible only at isolated dips.
theorem terminal {b L Q : Nat} {e t : Nat → Nat} {dip : Nat → Prop}
    (isolated : ∀ h, dip h → ¬dip (h+1))
    (sortedE : ∀ i j, i ≤ j → j < b → e i ≤ e j)
    (sortedT : ∀ i j, i ≤ j → j < b → t i ≤ t j)
    (bound : ∀ i, i < b → 2*L ≤ t i ∧ e i ≤ Q)
    (cover : ∀ h, 2*L ≤ h → h ≤ 2*Q → ¬dip h →
      count (fun j => t j ≤ h) b ≤ count (fun j => 2*e j ≤ h) b)
    (i) (hi : i < b) : 2*e i ≤ t i + 1 ∧ (2*e i = t i + 1 → dip (t i)) := by
  have bd := bound i hi
  have must (h : Nat) (lo : t i ≤ h) (up : h < 2*e i) : dip h := by
    apply Classical.byContradiction
    intro no
    have a := atLeast (fun j => t j ≤ h) b (i+1) hi (by
      intro j hj; exact Nat.le_trans (sortedT _ _ (by omega) hi) lo)
    have z := (lim (fun j => 2*e j ≤ h) b i (by
      intro j hj hb; have := sortedE _ _ hj hb; dsimp; omega)).1
    have := cover h (by omega) (by omega) no
    omega
  constructor
  · apply Nat.le_of_not_gt; intro h
    exact isolated _ (must _ (Nat.le_refl _) (by omega)) (must _ (by omega) (by omega))
  · intro h; exact must _ (Nat.le_refl _) (by omega)

example : 2*46 ≤ 91 + 1 ∧ (2*46 = 91 + 1 → 91 = 91) := by
  apply terminal (b := 1) (e := fun _ => 46) (t := fun _ => 91) (L := 40)
    (Q := 52) (dip := fun h => h = 91) (i := 0)
  all_goals simp [count] <;> intros <;> (repeat' split) <;> omega

#print axioms Stage.rank
#print axioms Stage.orderedCaps
#print axioms terminal
end Visits.Ranks
