import Stages
/- dIHlHIb. Terminal routing and the forward implication. -/
namespace Visits
open List

theorem closeProgress {a : Plan} (k : Progress a.s a.events a.sources a.sinks []) :
    Feasible a.deadlines := by
  obtain ⟨l,n,b,u,d,h⟩ := k
  rw [append_nil] at n b d
  apply a.flowIff.mpr
  refine ⟨l,n,fun i hi => ⟨(b _ (mem_map_of_mem hi)).1,u i hi⟩,d,?_⟩
  intro i _
  have q := h i
  rw [append_nil,twiceAt] at q
  have := delay (l := l) (fun x hx => Nat.le_of_lt (u x hx).1) i
  omega

theorem payDips {l r : List Nat} (nd : l.Nodup) (sub : ∀ x ∈ l, x ∈ r) (nr : r.Nodup)
    (h) : leCount (r.map (·+1)) h + leCount l h ≤ leCount (l.map (·+1)) h + leCount r h := by
  obtain ⟨c,p⟩ := complement nd nr sub
  rw [← le_perm (p.map (·+1)),← le_perm p,map_append,le_append,le_append]
  have z : leCount (c.map (·+1)) h ≤ leCount c h := by
    have := mapCount (l := c) (f := (·+1)) (g := id) (h := h)
      (by intro x _ hx; change x+1 ≤ h at hx; change x ≤ h; omega)
    simpa using this
  omega

namespace Plan
variable (a : Plan) (d : Nat → Nat → Nat)

def lateV (i) := a.alpha i (a.dot d i)
def earlyV (i) := a.beta i (a.dot d i)
def middle (i) := (a.lateV d i + a.s + 1)/2
def initialSinks := a.lastEnds ++ replicate a.m (a.u+100*a.g) ++ replicate a.m (a.u+10100*a.g)

theorem prepared (h : a.ArrayOK d) (sum : totalTo a.J a.wt = a.total) :
    Progress a.endU (a.through (a.J+2)) a.sources a.initialSinks
      (series a.m (a.earlyV d) ++ series a.m (a.lateV d)) := by
  have j := a.gen d h.1 sum a.J (by omega)
  have e : series (2*a.m) (a.valueAt d a.J) =
      series a.m (a.freshVal d a.J) ++ a.waitA d := by
    rw [Nat.two_mul,seriesPlus,freshStart]; rfl
  rw [e,guards,if_neg (by omega : ¬ a.J < a.J),append_nil,retired,if_neg (by omega)] at j
  have p := a.refresh d h.1 sum a.J (by omega) (by omega) j
  have q := a.refresh d h.1 sum (a.J+1) (by omega) (by omega) p
  have u : a.U (a.J+1) = a.u+100*a.g := a.Ustep _
  have v : a.U (a.J+2) = a.u+10100*a.g := a.endEq.1
  have y : series a.m (a.freshVal d (a.J+2)) = series a.m (a.earlyV d) :=
    seriesEq fun i hi => (a.atTerminal d h sum i hi).2
  have x : a.waitA d = series a.m (a.lateV d) :=
    seriesEq fun i hi => (a.atTerminal d h sum i hi).1
  rw [y,x,u,v] at q
  unfold endU; rw [v]; exact q

theorem terminalFacts (h : a.ArrayOK d) (i) (hi : i < a.m) :
    a.lateV d i < a.s ∧ a.earlyV d i < a.middle d i ∧
    a.endU < a.middle d i ∧ a.middle d i < a.s ∧
    2*a.middle d i = a.lateV d i + a.s + 1 ∧
    a.earlyV d i + a.middle d i = a.C i ∧
    2*(a.endU+60*a.endG+i)+1 ≤ a.middle d i + a.s := by
  have hv := a.legal _ _ (h.2 i hi)
  have s := a.siteBand i _ hi hv
  have c := a.Cband i hi
  have x := a.alpha_age i _ hi hv
  have y := a.beta_age i _ hi hv
  have y0 := a.beta_age i 0 hi (by omega)
  have r : 2*a.m < a.endG := by
    have := a.room (a.J+2); unfold endG; omega
  have := a.endEq
  unfold middle lateV earlyV
  unfold site at s; omega

theorem coversTerminal (h : a.ArrayOK d) (z) :
    let l := arrows a.m (a.earlyV d) (a.middle d) ++
        arrows a.m (a.lateV d) (fun _ => a.s) ++ arrows a.m (a.middle d) (fun _ => a.s)
    leCount a.terminal.up z + leCount (l.map cap) z ≤
      leCount (twice (series a.m (a.middle d))) z + leCount a.terminal.down z := by
  let L := series a.m (fun i => a.lateV d i + a.s)
  have inj (i j) (hi : i < a.m) (hj : j < a.m)
      (e : a.lateV d i+a.s = a.lateV d j+a.s) : i = j :=
    (a.siteUnique i j _ _ hi hj (a.legal _ _ (h.2 i hi)) (a.legal _ _ (h.2 j hj)) e).1
  have nd : L.Nodup := seriesND inj
  have sub (x) (hx : x ∈ L) : x ∈ a.dips := by
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    exact (a.mem_dips _).mpr ⟨i,hi,_,h.2 i hi,rfl⟩
  have dips := payDips nd sub a.dipsND z
  have cost : L.map (·+1) = twice (series a.m (a.middle d)) := by
    rw [twiceSeries]
    unfold L series
    rw [map_map]
    exact map_congr_left (fun i hi => (a.terminalFacts d h i (mem_range.mp hi)).2.2.2.2.1.symm)
  rw [cost,twiceSeries] at dips
  have eq : series a.m (fun i => a.earlyV d i + a.middle d i) = series a.m a.C :=
    seriesEq fun i hi => (a.terminalFacts _ h i hi).2.2.2.2.2.1
  have last : leCount (series a.m (fun i => a.middle d i+a.s)) z ≤
      leCount (series a.m (fun i => 2*(a.endU+60*a.endG+i)+1)) z :=
    mapCount fun i hi => Nat.le_trans (a.terminalFacts _ h i (mem_range.mp hi)).2.2.2.2.2.2
  simp only [terminal,map_append,capacities,eq,le_append,twiceSeries]
  unfold L at dips; omega

theorem forward (h : a.ArrayOK d) (sum : totalTo a.J a.wt = a.total) :
    Feasible a.deadlines := by
  have q := a.prepared d h sum
  let l := arrows a.m (a.earlyV d) (a.middle d) ++
      arrows a.m (a.lateV d) (fun _ => a.s) ++ arrows a.m (a.middle d) (fun _ => a.s)
  have nd : (series a.m (a.middle d)).Nodup := by
    apply seriesND
    intro i j hi hj e
    have := (a.terminalFacts d h i hi).2.2.2.2.1
    have := (a.terminalFacts d h j hj).2.2.2.2.1
    apply (a.siteUnique i j _ _ hi hj (a.legal _ _ (h.2 _ hi)) (a.legal _ _ (h.2 _ hj)) _).1
    change a.lateV d i + a.s = a.lateV d j + a.s; omega
  have fresh (x) (hx : x ∈ series a.m (a.middle d)) : a.endU < x ∧ x ≤ a.s := by
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    have := a.terminalFacts _ h i hi; omega
  have up (i) (hi : i ∈ l) : i.1 < i.2 ∧ i.2 ≤ a.s := by
    simp only [l,arrows,mem_append,mem_map,mem_range] at hi
    rcases hi with (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩ <;>
      have := a.terminalFacts _ h j hj <;> dsimp only <;> omega
  have e : (series a.m (a.middle d) ++ replicate (2*a.m) a.s).Perm
      (l.map Prod.snd ++ []) := by
    simp only [l,map_append,heads,seriesConst,Nat.two_mul,append_assoc,append_nil]
    rw [← seriesConst,seriesPlus,seriesConst]
  have t := q.advance (V := a.s) (q := []) (by have := a.endEq; omega) nd fresh up
    (by simp [l]) e (a.coversTerminal _ h)
  rw [append_nil] at t
  exact closeProgress t

#print axioms forward
end Plan

theorem schedule {k n : Nat} (hk : 3 ≤ k) (hn : 2 ≤ n) (E : Fin n → Fin n → Bool)
    (no : ∀ i, E i i = false) (g : Menus.Clique k (fun i j => E i j = true)) :
    Feasible (makePlan hk E).deadlines := by
  obtain ⟨d,h⟩ := (Menus.toArray hk hn E no).mpr g
  exact (makePlan hk E).forward d h (weightSum _ _)

theorem triangleSchedule : Feasible triPlan.deadlines :=
  schedule (k := 3) (by decide) (by decide) (@Menus.complete 3) (by decide)
    ⟨id,fun _ _ h => decide_eq_true h⟩
example : ∃ ps, triPlan.Routing ps := triPlan.paths.mp triangleSchedule
#print axioms schedule
#print axioms triangleSchedule
end Visits
