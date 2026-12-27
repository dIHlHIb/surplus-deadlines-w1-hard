import Backward
/- dIHlHIb. Derivation of the tests in Ranks from actual paths. -/
namespace Visits
open List Path

theorem pathMoves {p : Path} {r v} (s : Active r p) (endAt : Active v p)
    (le : r ≤ v) (atR : pos r p = r) :
    ∃ moves, Ranks.walk v r moves ∧ Ranks.last r moves = pos v p ∧
      ∀ h, 2*r ≤ h → on h p = 1 → Ranks.live r moves h := by
  induction hn : v-r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    by_cases stop : v < dest r p
    · exact ⟨[],le,(atR.symm.trans (stable s le stop).1.symm),fun _ lo _ => lo⟩
    have c := cut s
    let y := dest r p
    have ry : r < y := c.2.2.2.1
    have yv : y ≤ v := Nat.le_of_not_gt stop
    have sy : Active y p := ⟨by unfold Active at s; omega,by unfold Active at endAt; omega⟩
    have atY := Nat.le_antisymm (cut sy).2.2.1 (moved s sy (Nat.le_refl y))
    obtain ⟨ms,w,l,a⟩ := ih _ (by omega : v-y < n) sy yv atY rfl
    refine ⟨y::ms,⟨ry,w⟩,l,?_⟩
    intro h lo e
    rw [Ranks.live]
    by_cases hi : h < r+y
    · exact Or.inl ⟨lo,hi⟩
    by_cases low : 2*y ≤ h
    · exact Or.inr (a _ low e)
    have := gap s (h := h) (by unfold Path.bill; rw [atR]; exact Nat.le_of_not_gt hi)
      (Nat.lt_of_not_ge low)
    omega

theorem sumCountMono {f g : Nat → Prop} {n : Nat} (h : ∀ i, i < n → f i → g i) :
    Ranks.count f n ≤ Ranks.count g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (by intro i hi; apply h; omega)
    have u := h n (by omega)
    rw [Ranks.count,Ranks.count]
    by_cases e : f n
    · rw [if_pos e,if_pos (u e)]; omega
    rw [if_neg e]; split <;> omega

theorem prefixBound {n i t} {f : Nat → Nat} (h : ∀ j, i ≤ j → j < n → t < f j) :
    leCount (series n f) t ≤ i := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases e : i ≤ n
    · have m := h n e (by omega)
      have p := ih (by intro j hj hj'; apply h _ hj; omega)
      rw [show series (n+1) f = series n f ++ [f n] by simp [series,range_succ],
        le_append,noneBefore (l := [f n]) (by simp [m])]; omega
    have := le_bound (series (n+1) f) t
    rw [series_len] at this; omega

namespace Window.Demand
variable {w : Window} {ps : List Path}
theorem firstTest (a : w.Demand ps) {h : Nat} (hi : h ≤ 2*w.L)
    (p : Path → Nat) (small : ∀ q ∈ w.early ps, p q ≤ h → Path.bill w.M q ≤ h)
    (i : Nat) (due : ps.length ≤ liveCount h ps+i) :
    leCount ((w.early ps).map p) h ≤ i := by
  have x := offBound (f := p) (ps := w.early ps) (t := h) (h := h) (by
    intro q m e; have z := ((Window.inE _ _ _).mp m).1
    have := a.reach z
    exact gap (a.ready q z) (small _ m e) (by omega))
  have u := (w.parts ps).length_eq
  rw [length_append,length_append] at u
  rw [← livePerm (w.parts ps),live_append,live_append] at due
  have := liveBound h (w.late ps)
  have := liveBound h (w.kept ps); omega
end Window.Demand

namespace Plan.Routing
variable {a : Plan} {ps : List Path} (g : a.Routing ps)
include g

theorem orderedDrop {t} (ht : t ≤ a.J+1) (i) (hi : i < a.width t) :
    leCount ((a.early t ps).map (fun q => a.ceiling t + dest (a.ceiling t) q))
      (a.dropAt t i-1) ≤ i := by
  have b := a.dropFacts t i ht hi
  have w := a.windowFacts t ht
  have := a.room t
  have := a.ceilBand t
  simp only [window] at w
  apply (g.stageTests _ ht).firstTest (by simp only [window]; omega) _
  · intro q hq e
    have := cut (inActive.mp ((Window.inE _ _ _).mp hq).1).2
    unfold Path.bill; change pos (a.ceiling t) q + dest (a.ceiling t) q ≤ _
    omega
  have d := g.stageCover t ht (a.dropAt t i-1) (by omega) (by omega)
  have z : leCount (a.stage t).down (a.dropAt t i-1) ≤ i := by
    apply prefixBound
    intro j hj hj'
    by_cases eq : i = j
    · subst j; omega
    have := a.grows _ i j ht (by omega) hj'; omega
  omega

theorem localRank {t} (ht : t ≤ a.J+1) (k : a.Tight t ps)
    {E T : Nat → Path} (e : (tab (a.width t) E).Perm (a.early t ps))
    (q : (tab (a.width t) T).Perm (a.late t ps))
    (ord : Ordered (a.width t) (fun i => dest (a.ceiling t) (E i)))
    (prior : ∀ i, i < a.width t → pos (a.ceiling t) (T i) + a.U (t+1) ≤ 2*a.Y (t+1) i)
    (i) (hi : i < a.width t) :
    a.Y (t+1) i ≤ pos (a.U (t+1)) (E i) + 4*a.D ∧
      2*pos (a.U (t+1)) (E i) ≤ Path.bill (a.ceiling t) (T i) ∧
      pos (a.U (t+1)) (E i) ≤ a.Y (t+1) i := by
  let w := a.window t
  let b := a.width t
  let U := a.ceiling t
  let V := a.U (t+1)
  let y (i) := dest U (E i)
  have test := g.stageTests t ht
  have wf := a.windowFacts t ht
  have r := a.room t
  have m (i) (hi : i < b) := (Window.inE _ _ _).mp (tabMem e hi)
  have first (i) (hi : i < b) : Active U (E i) := (inActive.mp (m i hi).1).2
  have endAt (i) (hi : i < b) : Active V (E i) :=
    (inActive.mp (g.maxSimple ht k (tabMem e hi)).1).2
  have data (i) (hi : i < b) :
      ∃ ms, Ranks.walk V (y i) ms ∧ Ranks.last (y i) ms = pos V (E i) ∧
        ∀ h, 2*w.L ≤ h → on h (E i) = 1 → Ranks.live (y i) ms h := by
    have yv : y i ≤ V := Nat.le_trans (m i hi).2 (Nat.le_of_lt wf.2.2.2.1)
    have s := cut (first i hi)
    have alive := endAt i hi
    have sy : Active (y i) (E i) :=
      ⟨Nat.le_trans s.2.1 (Nat.le_trans s.2.2.1 (Nat.le_of_lt s.2.2.2.1)),Nat.lt_of_le_of_lt yv alive.2⟩
    have atY := Nat.le_antisymm (cut sy).2.2.1 (moved (first i hi) sy (Nat.le_refl _))
    obtain ⟨ms,v,l,h⟩ := pathMoves sy alive yv atY
    refine ⟨ms,v,l,?_⟩
    intro z lo u
    by_cases lt : z < 2*y i
    · have := test.earlyOff (tabMem e hi) (h := z) (by unfold w at lo; omega) lt; omega
    exact h _ (by omega) u
  let moves i := if hi : i < b then Classical.choose (data i hi) else []
  have facts (i) (hi : i < b) :
      Ranks.walk V (y i) (moves i) ∧ Ranks.last (y i) (moves i) = pos V (E i) ∧
        ∀ h, 2*w.L ≤ h → on h (E i) = 1 → Ranks.live (y i) (moves i) h := by
    unfold moves; rw [dif_pos hi]; exact Classical.choose_spec (data i hi)
  let stage : Ranks.Stage := ⟨b,a.D,w.Q,V,w.H,w.L,a.Y (t+1),y,
      fun i => Path.bill U (T i),moves⟩
  have ok : stage.Tests := by
    refine ⟨fun i hi => (facts _ hi).1,ord,?_,?_,?_,?_,?_⟩
    · intro i j lt _
      have := a.space (t+1) i j lt
      simp only [stage]; omega
    · intro j hj
      have g1 := test.reach (m j hj).1
      have g2 := (m j hj).2
      have g3 := (g.divide ht k).2.2.2 _ (tabMem q hj)
      have g4 := ((Window.inL _ _ _).mp (tabMem q hj)).2
      have g5 := prior _ hj
      change j < a.width t at hj
      have := a.bandY t j ht (by unfold width at hj; split at hj <;> omega)
      simp only [stage,w,y,U,window,Path.bill] at *; omega
    · simp only [stage,w,window,V] at *; omega
    · intro j hj
      have u := g.orderedDrop ht j hj
      rw [← le_perm (e.map _),tabMap,seriesCount] at u
      apply Nat.le_trans _ u
      apply sumCountMono
      intro z _ hz
      have := a.dropFacts _ _ ht hj
      simp only [stage,y,U] at *; omega
    intro z lo up
    have l : 2*(a.window t).L ≤ z := lo
    have u : z ≤ 2*(a.window t).H := up
    have due := g.stageDue t ht z (by simp only [window] at *; omega)
      (by simp only [window] at *; omega)
    have v := test.compare k z l (by
      intro p hp
      have := (g.lateAge ht k hp).2
      simp only [window] at u ⊢; omega) due
    change leCount ((a.late t ps).map _) z ≤ liveCount z (a.early t ps) at v
    rw [← le_perm (q.map _),tabMap,seriesCount,← livePerm e,liveSeries] at v
    exact Nat.le_trans v (sumCountMono (fun j hj => (facts j hj).2.2 z lo))
  have bound := Ranks.Stage.rank ok hi
  simp only [stage] at bound
  rw [(facts i hi).2.1] at bound
  change a.Y (t+1) i ≤ pos V (E i) + 4*a.D ∧ 2*pos V (E i) ≤ Path.bill U (T i) ∧
    pos V (E i) ≤ a.Y (t+1) i
  omega
end Plan.Routing
end Visits
