import Local
/- dIHlHIb. Assign the late inputs to endpoints without ordering the guards. -/
namespace Visits
open List Path

theorem assign {n : Nat} {x y : Nat → Nat}
    (b : ∀ h, leCount (series n y) h ≤ leCount (series n x) h) :
    ∃ z, (series n z).Perm (series n y) ∧ ∀ i, i < n → x i ≤ z i := by
  obtain ⟨p,pe,px,le⟩ := dominate id (xs := series n y) (ys := series n x)
    (by simp) (by simpa using b)
  obtain ⟨l,q,e⟩ := reorder px
  let z (i : Nat) := (l[i]?.getD (0,0)).1
  have len : l.length = n := by have := congrArg length e; simpa using this
  have eq : series n z = l.map Prod.fst := by
    apply ext_getElem (by simp [len])
    intro i _ hi
    rw [length_map] at hi
    simp [series,z,getElem?_eq_getElem hi]
  refine ⟨z,eq.symm ▸ (q.map Prod.fst).trans pe,?_⟩
  intro i hi
  have g : i < l.length := by omega
  have h := le _ (q.mem_iff.mp (getElem_mem g))
  have v := congrArg (fun t : List Nat => t[i]?) e
  have hx : i < (series n x).length := by simp [hi]
  simp only [getElem?_eq_getElem (show i < (l.map Prod.snd).length by simp [g]),
    getElem?_eq_getElem hx] at v
  simp only [series,getElem_map,getElem_range,Option.some.injEq] at v
  rw [← v]; simp only [z,getElem?_eq_getElem g,Option.getD_some]; exact h

namespace Plan.Routing
variable {a : Plan} {ps : List Path} (g : a.Routing ps)
include g

theorem endLimit {t} (ht : t < a.J) (x : Nat) :
    leCount (series (2*a.m) (a.Z t)) x ≤
      leCount ((a.late t ps).map (dest (a.ceiling t))) x := by
  have k := (g.noRetention _ ht).1
  have d := g.divide (by omega) k
  have n : (a.late t ps).length = 2*a.m := d.2.1.trans (if_pos ht)
  have e : (a.early t ps).length = 2*a.m := d.1.trans (if_pos ht)
  have u : (a.entering t ps).length = 4*a.m :=
    (g.input t (by omega)).trans (if_pos ht)
  have c : a.ceiling t = a.U t := if_pos ht
  have v := a.Ustep t
  have r := a.room t
  by_cases high : a.U (t+1) ≤ x
  · rw [full (l := (a.late t ps).map _) (by
      intro i hi; obtain ⟨p,hp,rfl⟩ := mem_map.mp hi
      exact Nat.le_trans ((Window.inL _ _ _).mp hp).2 high),length_map,n]
    exact Nat.le_trans (le_bound ..) (by simp)
  by_cases low : x < a.U (t+1)-a.D
  · rw [noneBefore (l := series (2*a.m) (a.Z t)) (by
      intro i hi; obtain ⟨j,hj,rfl⟩ := mem_series.mp hi
      have := a.Zband _ _ ht hj; omega)]
    omega
  by_cases last : t+1 < a.J
  · have q := g.stageCover t (by omega) (2*x) (by omega) (by omega)
    have ep := (a.window t).parts (a.entering t ps)
    change (a.early t ps ++ a.late t ps ++ a.kept t ps).Perm (a.entering t ps) at ep
    rw [(g.noRetention t ht).2,append_nil] at ep
    have rises : (a.stage t).up = twice (series (2*a.m) (a.Z t)) := by
      simp [stage,ht,last]
    rw [if_pos last,rises,twiceAt,show 2*x/2=x by omega] at q
    change (a.entering t ps).length + _ ≤ liveCount _ (a.entering t ps) + _ at q
    rw [← livePerm ep,live_append] at q
    have le := liveBound (2*x) (a.early t ps)
    have drop := le_bound (a.stage t).down (2*x)
    rw [show (a.stage t).down.length = 2*a.m by simp [stage,width,ht]] at drop
    have b := onBound (ps := a.late t ps) (f := dest (a.ceiling t)) (h := 2*x) (t := x)
      (by
        intro p m y
        obtain ⟨⟨z,_⟩,v'⟩ := (Window.inL _ _ _).mp m
        have b := (inActive.mp z).2
        have := cut b
        simp only [window] at v'
        exact gap b (by unfold Path.bill; omega) (by omega))
    omega
  have eq : t+1 = a.J := by omega
  have no : ∀ p ∈ ps, a.U t < p.dst := by
    intro p hp
    have := a.beforeLast ht
    have := a.sinkZone (g.support hp).2
    have := a.endEq; omega
  let f (p : Path) := decide (p.dst ≤ x)
  have subset : ps.filter f = (a.entering t ps).filter f := by
    unfold entering active
    rw [filter_filter]
    apply filter_congr
    intro p hp
    have := a.sourceStage t (by omega) (g.support hp).1
    have := no p hp
    have := (a.nonempty g hp)
    apply Bool.eq_iff_iff.mpr; simp [f]; omega
  have ep := (a.window t).parts (a.entering t ps)
  change (a.early t ps ++ a.late t ps ++ a.kept t ps).Perm (a.entering t ps) at ep
  rw [(g.noRetention t ht).2,append_nil] at ep
  have empty : (a.early t ps).filter f = [] := by
    apply filter_eq_nil_iff.mpr
    intro p hp
    have := (inActive.mp (g.maxSimple (by omega) k hp).1).2.2
    simp [f]; omega
  have z := ep.filter f
  rw [filter_append,empty,nil_append,← subset] at z
  have dl : leCount (ps.map Path.dst) x = leCount ((a.late t ps).map Path.dst) x := by
    simp only [leCount,filter_map,length_map]
    exact z.length_eq.symm
  have de : series (2*a.m) (a.Z t) = (range (2*a.m)).map a.last := by
    apply seriesEq
    intro i _
    rw [show t=a.J-1 by omega,a.lastZ]
  have dg : leCount ((a.late t ps).map Path.dst) x ≤
      leCount ((a.late t ps).map (dest (a.ceiling t))) x := by
    apply mapCount
    intro p hp
    exact Nat.le_trans (cut (inActive.mp ((Window.inL _ _ _).mp hp).1.1).2).2.2.2.2
  rw [le_perm g.ends,Layout.sinks,le_append,le_append,le_append] at dl
  rw [de]; omega

end Plan.Routing
end Visits
