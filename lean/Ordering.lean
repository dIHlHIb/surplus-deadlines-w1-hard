import Demand
import Ranks
/- dIHlHIb. Sorting paths by one coordinate at a time. -/
namespace Visits
open List Path

instance : Inhabited Path := ⟨⟨0,0,[],.nil 0⟩⟩
def tab {α : Type} (n : Nat) (f : Nat → α) := (range n).map f
def Ordered (n : Nat) (x : Nat → Nat) := ∀ i j, i ≤ j → j < n → x i ≤ x j

theorem tabMap {α : Type} (n) (p : Nat → α) (f : α → Nat) :
    (tab n p).map f = series n (fun i => f (p i)) := by simp [tab,series,Function.comp_def]

theorem tabMem {α : Type} {p : Nat → α} {n l}
    (e : (tab n p).Perm l) {i} (hi : i < n) : p i ∈ l :=
  e.mem_iff.mp (mem_map.mpr ⟨i,mem_range.mpr hi,rfl⟩)

theorem orderBy {α : Type} [Inhabited α] (f : α → Nat) {l : List α} {n} (len : l.length = n) :
    ∃ p : Nat → α, (tab n p).Perm l ∧ Ordered n (fun i => f (p i)) := by
  let le (x y : α) := decide (f x ≤ f y)
  let s := l.mergeSort le
  have perm := mergeSort_perm l le
  have sl : s.length = n := perm.length_eq.trans len
  have pw : s.Pairwise (fun x y => le x y = true) :=
    sorted_mergeSort (le := le) (by simp [le]; intros; omega) (by simp [le]; intros; omega) l
  let p := fun i : Nat => s[i]?.getD default
  have atI (i) (hi : i < n) : p i = s[i]'(by omega) := by simp [p,getElem?_eq_getElem (show i < s.length by omega)]
  have eq : tab n p = s := by
    apply ext_getElem (by simp [tab,sl])
    intro i _ hi
    simp only [tab,getElem_map,getElem_range,atI _ (show i < n by omega)]
  refine ⟨p,eq ▸ perm,?_⟩
  intro i j h hj
  by_cases he : i = j
  · subst i; exact Nat.le_refl _
  dsimp only
  rw [atI i (by omega),atI j hj]
  exact of_decide_eq_true (pairwise_iff_getElem.mp pw i j (by omega) (by omega) (by omega))

theorem seriesCount (f : Nat → Nat) (n h) :
    leCount (series n f) h = Ranks.count (fun i => f i ≤ h) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : series (n+1) f = series n f ++ [f n] := by simp [series,range_succ]
    rw [e,le_append,ih,Ranks.count,le_cons]
    have : leCount [] h = 0 := rfl
    rw [this]; split <;> simp_all

theorem liveSeries (n p h) :
    liveCount h (tab n p) = Ranks.count (fun i => on h (p i) = 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : tab (n+1) p = tab n p ++ [p n] := by simp [tab,range_succ]
    rw [e,live_append,ih,live_cons,live_nil,Ranks.count]
    have := unit h (p n); split <;> omega

theorem onBound {ps : List Path} {f : Path → Nat} {h t}
    (off : ∀ p ∈ ps, t < f p → on h p = 0) :
    liveCount h ps ≤ leCount (ps.map f) t := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have := ih (fun q hq => off q (mem_cons_of_mem p hq))
    have := off p (mem_cons_self ..)
    have := unit h p
    rw [live_cons,map_cons,le_cons]; split <;> omega

theorem offBound {ps : List Path} {f : Path → Nat} {h t}
    (off : ∀ p ∈ ps, f p ≤ t → on h p = 0) :
    liveCount h ps + leCount (ps.map f) t ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have := ih (fun q hq => off q (mem_cons_of_mem p hq))
    have := off p (mem_cons_self ..)
    have := unit h p
    rw [live_cons,map_cons,le_cons,length_cons]; split <;> omega

namespace Window.Demand
variable {w : Window} {ps : List Path}

theorem compare (a : w.Demand ps) (k : (w.kept ps).length + 2*w.b ≤ ps.length)
    (h : Nat) (_lo : 2*w.L ≤ h)
    (bound : ∀ p ∈ w.late ps, h < 2*dest w.M p)
    (due : ps.length ≤ liveCount h ps + w.b) :
    leCount ((w.late ps).map (Path.bill w.M)) h ≤ liveCount h (w.early ps) := by
  have e := a.tight k
  have b := offBound (ps := w.late ps) (f := Path.bill w.M) (h := h) (t := h) (by
    intro p m ex
    exact gap (a.ready _ ((Window.inL _ _ _).mp m).1.1) ex (bound _ m))
  rw [← livePerm (w.parts ps),live_append,live_append] at due
  have := liveBound h (w.kept ps); omega

theorem pairTest (a : w.Demand ps) (k : (w.kept ps).length + 2*w.b ≤ ps.length)
    (h : Nat) (lo : 2*w.L ≤ h) (hi : h ≤ 2*w.Q)
    (due : ps.length ≤ liveCount h ps + w.b) :
    leCount ((w.late ps).map (Path.bill w.M)) h ≤
      leCount ((w.early ps).map (fun p => 2*dest w.M p)) h := by
  apply Nat.le_trans (a.compare k h lo (by
    intro p m; have := ((Window.inL _ _ _).mp m).1.2; omega) due)
  exact onBound (fun p m e => a.earlyOff m (by omega) e)

end Window.Demand
namespace Plan.Routing
variable {a : Plan} {ps : List Path} (g : a.Routing ps)
include g

theorem endPairs :
    let w := a.finalWindow
    let l := active a.endU ps
    ∃ E T : Nat → Path, (tab a.m E).Perm (w.early l) ∧ (tab a.m T).Perm (w.late l) ∧
      ∀ i, i < a.m → 2*dest a.endU (E i) ≤ Path.bill a.endU (T i)+1 ∧
        (2*dest a.endU (E i) = Path.bill a.endU (T i)+1 → Path.bill a.endU (T i) ∈ a.dips) ∧
        2*pos a.endU (E i) + pos a.endU (T i) + a.s + 1 ≥ 2*a.C 0 := by
  let w := a.finalWindow
  let l := active a.endU ps
  obtain ⟨ne,nt,nk,late⟩ := g.endCounts
  obtain ⟨E,e,se⟩ := orderBy (dest a.endU) ne
  obtain ⟨T,t,st⟩ := orderBy (Path.bill a.endU) nt
  refine ⟨E,T,e,t,?_⟩
  have early (i) (hi : i < a.m) := (Window.inE _ _ _).mp (tabMem e hi)
  have test := g.terminalTests
  have cover (h) (lo : 2*w.L ≤ h) (hi : h ≤ 2*w.Q) (no : h ∉ a.dips) :
      Ranks.count (fun i => Path.bill a.endU (T i) ≤ h) a.m ≤
        Ranks.count (fun i => 2*dest a.endU (E i) ≤ h) a.m := by
    have q := g.endCover h (by simp only [w,finalWindow] at lo; omega) hi no
    have b := le_bound (series a.m a.C) h
    rw [series_len] at b
    have r := test.pairTest (by rw [nk,g.endSize]; simp [finalWindow])
      h lo hi (by change _ ≤ _ + a.m; omega)
    rw [← le_perm (t.map _),← le_perm (e.map _),tabMap,tabMap,seriesCount,seriesCount] at r
    exact r
  have bound (i) (hi : i < a.m) : 2*w.L ≤ Path.bill a.endU (T i) ∧ dest a.endU (E i) ≤ w.Q :=
    ⟨late _ (tabMem t hi),(early _ hi).2⟩
  intro i hi
  have u := Ranks.terminal (b := a.m) (L := w.L) (Q := w.Q)
    (e := fun i => dest a.endU (E i)) (t := fun i => Path.bill a.endU (T i))
    (dip := fun h => h ∈ a.dips) a.isolated se st bound cover i hi
  have p := test.reach (early _ hi).1
  have hx := ((Window.inL _ _ _).mp (tabMem t hi)).1.1
  have y := inActive.mp hx
  have z := (cut y.2).2.2.2.2
  have := (mem_slots.mp (a.sinkFacts.2.1 _ (g.support y.1).2).1).2
  refine ⟨u.1,u.2,?_⟩
  simp only [finalWindow,Path.bill] at p u
  omega

theorem ageBound :
    let w := a.finalWindow
    let l := active a.endU ps
    ∃ E T : Nat → Path, (tab a.m E).Perm (w.early l) ∧ (tab a.m T).Perm (w.late l) ∧
      ∀ i, i < a.m → a.A 0 + 2*a.beta 0 0 ≤ 2*pos a.endU (E i)+pos a.endU (T i) ∧
        300*a.endU ≤ 200*pos a.endU (E i)+100*pos a.endU (T i)+204*a.endG := by
  obtain ⟨e,t,p,q,b⟩ := g.endPairs
  refine ⟨e,t,p,q,?_⟩
  intro i hi
  have := (b i hi).2.2
  have := a.Cband _ a.mpos
  have hv : 0 < a.R^3 := Nat.lt_of_le_of_lt (Nat.zero_le _) a.small
  have := a.alpha_age _ _ a.mpos hv
  have := a.beta_age _ _ a.mpos hv
  omega

end Plan.Routing
end Visits
