import Cuts
/- dIHlHIb. Reading the local inequalities from the global target count. -/
namespace Visits
open List Path
namespace Plan
variable (a : Plan)

def window (t : Nat) : Window :=
  ⟨a.ceiling t,a.U (t+1),a.U t+4965*a.gap t/100,a.U t+52*a.gap t,
   a.U t+90*a.gap t,a.width t,a.dropAt t 0⟩
def finalWindow : Window :=
  ⟨a.endU,a.s,a.endU+48*a.endG,a.endU+52*a.endG,a.endU+90*a.endG,a.m,a.C 0⟩
def sizeIn (t : Nat) := if t < a.J then 4*a.m else 3*a.m

theorem monoU {t r} (h : t ≤ r) : a.U t ≤ a.U r := by
  induction r with
  | zero => rw [show t=0 by omega]; omega
  | succ r ih =>
    by_cases e : t = r+1
    · rw [e]; omega
    have := ih (by omega); rw [a.Ustep]; omega

theorem beforeLast {t} (h : t < a.J) : a.U t < a.u-a.D := by
  have := a.monoU (show t+1 ≤ a.J by omega)
  have := a.Ustep t
  have := a.room t
  unfold Layout.u; omega

theorem windowFacts (t) (ht : t ≤ a.J+1) :
    let w := a.window t
    a.U t ≤ w.M ∧ w.M < w.L ∧ w.L ≤ w.Q ∧ w.Q < w.V ∧
    w.M+w.Q < 2*w.L-1 ∧ w.M+w.V < 2*w.Q ∧
    w.M+w.L < w.first ∧ w.first < 2*w.L ∧
    w.Q < w.H ∧ w.Q+w.V ≤ 2*w.H ∧ w.M+w.H < 2*w.L ∧ w.H < w.V ∧ w.V < a.s := by
  have := a.monoU (show t+1 ≤ a.J+2 by omega)
  have := a.room t
  have e : a.U (a.J+2) < a.s := by change a.endU < a.s; have := a.endEq; omega
  have m := a.mpos
  have dr := a.dropFacts t 0 ht (by unfold width; split <;> omega)
  have := a.Ustep t
  simp only [window,ceiling] at *
  split at dr <;> split <;> omega

theorem sinkZone {x} (hx : x ∈ a.sinks) :
    (a.u-a.D ≤ x ∧ x ≤ a.u) ∨ x = a.u+100*a.g ∨
       x = a.u+10100*a.g ∨ x = a.s := by
  simp only [Layout.sinks,mem_append,mem_replicate,mem_map,mem_range] at hx
  rcases hx with ((⟨i,hi,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
  · have := a.Jpos
    have b := a.Zband (a.J-1) i (by omega) hi
    rw [a.lastZ,show a.J-1+1=a.J by omega] at b
    exact Or.inl ⟨b.1,b.2.1⟩
  all_goals simp

theorem sourceZone {x} (hx : x ∈ a.sources) :
    x ≤ a.U 0 ∨ (a.u < x ∧ x ≤ a.u+3*a.g) ∨
      (a.u+100*a.g < x ∧ x ≤ a.u+400*a.g) := by
  simp only [sources,mem_append,mem_series] at hx
  rcases hx with (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩
  · exact Or.inl (a.initFacts _ hi).2.1
  · have := a.birthFacts _ _ (Nat.le_refl _) hi
    exact Or.inr (Or.inl ⟨this.1,this.2.1⟩)
  have b := a.birthFacts (a.J+1) i (by omega) hi
  rw [a.Ustep,Layout.nextGap] at b
  unfold Layout.u Layout.g; omega

theorem sinkStage (t) (ht : t ≤ a.J+1) {x} (hx : x ∈ a.sinks) :
    x ≤ a.U t ∨ (a.window t).H < x := by
  have h := a.sinkZone hx
  have p := a.room t
  have z := a.endEq
  simp only [window]
  by_cases lt : t < a.J
  · have e := a.monoU (show t+1 ≤ a.J by omega)
    rw [a.Ustep] at e
    unfold Layout.u Layout.g at *; omega
  have e : t = a.J ∨ t = a.J+1 := by omega
  rcases e with rfl|rfl <;> simp only [Layout.u,Layout.g,a.Ustep,Layout.nextGap] at * <;> omega

theorem sourceStage (t) (ht : t ≤ a.J+1) {x} (hx : x ∈ a.sources) :
    x ≤ a.ceiling t ∨ a.U (t+1) < x := by
  have h := a.sourceZone hx
  have := a.monoU (Nat.zero_le t)
  unfold ceiling; split
  next lt =>
    have e := a.monoU (show t+1 ≤ a.J by omega)
    unfold Layout.u at h; omega
  have e : t = a.J ∨ t = a.J+1 := by omega
  rcases e with rfl|rfl <;> simp only [Layout.u,Layout.g,a.Ustep,Layout.nextGap] at * <;> omega

theorem sourceAtEnd {x} (hx : x ∈ a.sources) : x ≤ a.endU := by
  have := a.sourceZone hx
  have := a.monoU (Nat.zero_le a.J)
  have := a.endEq
  unfold Layout.u at *; omega

theorem sinkAtEnd {x} (hx : x ∈ a.sinks) : x ≤ a.endU ∨ x = a.s := by
  have := a.sinkZone hx; have := a.endEq; omega

theorem countsAt (t) (ht : t ≤ a.J+2) :
    leCount a.sources (a.U t) = leCount a.sinks (a.U t) +
      if t < a.J then 4*a.m else 2*a.m := by
  let b := series a.m (a.birth a.J)
  let c := series a.m (a.birth (a.J+1))
  have hb (x) (hx : x ∈ b) : a.u < x ∧ x ≤ a.u+3*a.g := by
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have h := a.birthFacts a.J i (by omega) hi
    exact ⟨h.1,h.2.1⟩
  have hc (x) (hx : x ∈ c) : a.u+100*a.g < x ∧ x ≤ a.u+400*a.g := by
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have h := a.birthFacts (a.J+1) i (by omega) hi
    rw [a.Ustep,Layout.nextGap] at h
    unfold Layout.u Layout.g; omega
  have hi : leCount a.first (a.U t) = 4*a.m := by
    rw [full]
    · simp [first]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    exact Nat.le_trans (a.initFacts i hi).2.1 (a.monoU (Nat.zero_le _))
  have repCount (x n u) : leCount (replicate n x) u = if x ≤ u then n else 0 := by
    split
    · rw [full,length_replicate]
      intro y hy; rw [(mem_replicate.mp hy).2]; assumption
    rw [noneBefore]
    intro y hy; rw [(mem_replicate.mp hy).2]; omega
  have f : a.sources = a.first ++ b ++ c := rfl
  rw [f,le_append,le_append,hi]
  have e := a.endEq
  by_cases lt : t < a.J
  · have sm := a.beforeLast lt
    rw [if_pos lt,noneBefore (l := b) (by intro i h; have := hb i h; omega),
      noneBefore (l := c) (by intro i h; have := hc i h; omega),
      noneBefore (l := a.sinks) (by intro i h; have := a.sinkZone h; omega)]
    omega
  have u : a.u ≤ a.U t := a.monoU (by omega)
  have s : a.U t < a.s := by
    have : a.U t ≤ a.endU := a.monoU ht; omega
  rw [if_neg lt,Layout.sinks,le_append,le_append,le_append,repCount,repCount,repCount,if_neg (by omega : ¬a.s ≤ a.U t)]
  rw [full (l := (range (2*a.m)).map a.last) (by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_map.mp hx; unfold Layout.last; omega),
    length_map,length_range]
  have lb : b.length = a.m := series_len ..
  have lc : c.length = a.m := series_len ..
  have g : 0 < a.g := by have := a.room a.J; unfold Layout.g; omega
  have p : a.U t = a.u ∨ a.U t = a.u+100*a.g ∨ a.U t = a.u+10100*a.g := by
    have : t=a.J ∨ t=a.J+1 ∨ t=a.J+2 := by omega
    rcases this with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (a.Ustep _))
    exact Or.inr (Or.inr a.endEq.1)
  rcases p with eq|eq|eq
  · rw [noneBefore (l := b) (by intro i h; have := hb i h; omega),
        noneBefore (l := c) (by intro i h; have := hc i h; omega)]
    (repeat' split) <;> omega
  · rw [full (l := b) (by intro i h; have := hb i h; omega),
        noneBefore (l := c) (by intro i h; have := hc i h; omega)]
    (repeat' split) <;> omega
  rw [full (l := b) (by intro i h; have := hb i h; omega),
      full (l := c) (by intro i h; have := hc i h; omega)]
  (repeat' split) <;> omega

theorem past (t h) (ht : t ≤ a.J+2) (hh : h ≤ 2*a.U t) :
    leCount a.events.up h = leCount (a.through t).up h ∧
    leCount a.events.down h = leCount (a.through t).down h := by
  induction hn : a.J+2-t using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases z : t = a.J+2
    · subst t
      have g := a.terminalGood
      change h ≤ 2*a.endU at hh
      simp only [events,Events.join,le_append]
      rw [noneBefore (l := a.terminal.up) (by intro x hx; have := g.rise _ hx; omega),
        noneBefore (l := a.terminal.down) (by intro x hx; have := g.drop _ hx; omega)]
      simp
    have eq := ih _ (by omega : a.J+2-(t+1) < n) (t+1) (by omega)
      (by rw [a.Ustep]; omega) rfl
    have g := a.goodStage t (by omega)
    simp only [through,Events.join,le_append] at eq
    rw [noneBefore (l := (a.stage t).up) (by intro x hx; have := g.rise _ hx; omega),
      noneBefore (l := (a.stage t).down) (by intro x hx; have := g.drop _ hx; omega)] at eq
    exact eq

end Plan
end Visits
