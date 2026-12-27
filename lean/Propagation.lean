import Assign
/- dIHlHIb. Propagate the ordered bounds and identify the waiting rows. -/
namespace Visits
open List Path

theorem chooseOrder {l : List Path} {n} {x f}
    (p : (l.map f).Perm (series n x)) :
    ∃ T : Nat → Path, (tab n T).Perm l ∧ ∀ i, i < n → f (T i) = x i := by
  obtain ⟨z,t,e⟩ := reorder p
  let T := fun i : Nat => z[i]?.getD default
  have len : z.length = n := by have := congrArg length e; simpa using this
  have q : tab n T = z := by
    apply ext_getElem (by simp [tab,len])
    intro i _ hi; simp [tab,T,getElem?_eq_getElem hi]
  refine ⟨T,by rw [q]; exact t,?_⟩
  intro i hi
  have := congrArg (fun t : List Nat => t[i]?) e
  have g : i < z.length := by omega
  simp only [getElem?_eq_getElem (show i < (z.map f).length by simp [g]),
    getElem?_eq_getElem (show i < (series n x).length by simp [hi])] at this
  simp only [series,getElem_map,getElem_range,Option.some.injEq] at this
  simpa [T,getElem?_eq_getElem g] using this

theorem selectLow {x y u v : List Nat} (e : (x++y).Perm (u++v))
    (len : x.length = u.length) (b : Nat)
    (a : ∀ p ∈ x, p ≤ b) (h : ∀ p ∈ v, b < p) :
    x.Perm u ∧ y.Perm v := by
  let f (x : Nat) := decide (x ≤ b)
  have q := e.filter f
  rw [filter_append,filter_append,(filter_eq_self (l := x)).mpr (by simpa [f] using a),
    (filter_eq_nil_iff (l := v)).mpr (by simpa [f] using h),append_nil] at q
  have z := q.length_eq
  rw [length_append] at z
  have := length_filter_le f u
  rw [length_eq_zero_iff.mp (by omega : (y.filter f).length = 0),append_nil,
      filterFull (by omega : (u.filter f).length = u.length)] at q
  exact ⟨q,cancel q e⟩

namespace Plan
variable (a : Plan)
def bounded (t n : Nat) (y : Nat → Nat) :=
  ∀ i, i < n → a.Y t i ≤ y i + 4*a.D ∧ y i ≤ a.Y t i

inductive Trace : Nat → (Nat → Nat) → Prop where
  | base : Trace 0 (a.Y 0)
  | step {t x y z} (ht : t < a.J) (pre : Trace t x)
      (bd : a.bounded (t+1) (2*a.m) y)
      (perm : (series (2*a.m) z).Perm (series (2*a.m) (a.Z t)))
      (le : ∀ i, i < 2*a.m → 2*y i ≤ x i+z i) : Trace (t+1) y

theorem Trace.upper {a : Plan} {t x} (h : a.Trace t x) :
    a.bounded t (2*a.m) x := by
  cases h with
  | base => intro i hi; omega
  | step _ _ b _ _ => exact b

namespace Routing
variable {a} {ps : List Path} (g : a.Routing ps)
include g

theorem rankStep {t} (ht : t ≤ a.J+1) (k : a.Tight t ps)
    {x : Nat → Nat} (p : ((a.late t ps).map (pos (a.ceiling t))).Perm (series (a.width t) x))
    (prior : ∀ i, i < a.width t → x i + a.U (t+1) ≤ 2*a.Y (t+1) i) :
    ∃ y z, a.bounded (t+1) (a.width t) y ∧
      ((a.early t ps).map (pos (a.U (t+1)))).Perm (series (a.width t) y) ∧
      (series (a.width t) z).Perm ((a.late t ps).map (dest (a.ceiling t))) ∧
      ∀ i, i < a.width t → 2*y i ≤ x i + z i := by
  obtain ⟨T,hT,eT⟩ := chooseOrder p
  obtain ⟨E,hE,ord⟩ := orderBy (dest (a.ceiling t)) (g.divide ht k).1
  have step := g.localRank ht k hE hT ord (by
    intro i hi; rw [eT _ hi]; exact prior _ hi)
  refine ⟨fun i => pos (a.U (t+1)) (E i),fun i => dest (a.ceiling t) (T i),?_,?_,?_,?_⟩
  · intro i hi; exact ⟨(step i hi).1,(step i hi).2.2⟩
  · simpa only [tabMap] using hE.symm.map (pos (a.U (t+1)))
  · simpa only [tabMap] using hT.map (dest (a.ceiling t))
  intro i hi
  rw [← eT i hi]; exact (step i hi).2.1

theorem starts0 :
    (front (a.U 0) ps).Perm (series (2*a.m) (a.Y 0) ++ series (2*a.m) (a.guard 0)) := by
  have p := g.starts.filter (fun i => decide (i ≤ a.U 0))
  have eq : (active (a.U 0) ps).map Path.src = (ps.map Path.src).filter (· ≤ a.U 0) := by
    rw [filter_map]
    unfold active
    apply congrArg (map Path.src)
    apply filter_congr
    intro i m
    have := a.beforeLast a.Jpos
    have := a.sinkZone (g.support m).2
    have := a.endEq
    apply Bool.eq_iff_iff.mpr; simp; omega
  have e : a.sources.filter (· ≤ a.U 0) = a.first := by
    have all : a.first.filter (· ≤ a.U 0) = a.first := by
      apply filter_eq_self.mpr
      intro x hx; obtain ⟨j,hj,rfl⟩ := mem_series.mp hx
      exact decide_eq_true (a.initFacts j hj).2.1
    have none (t) (ht : a.J ≤ t) : (series a.m (a.birth t)).filter (· ≤ a.U 0) = [] := by
      apply filter_eq_nil_iff.mpr
      intro x hx; obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
      have := a.birthFacts _ _ ht hi; have := a.monoU (Nat.zero_le t); simp; omega
    unfold first at *
    rw [sources,filter_append,filter_append,all,none _ (by omega),none _ (by omega),
      append_nil,append_nil]
  have first : a.first = series (2*a.m) (a.Y 0) ++ series (2*a.m) (a.guard 0) := by
    rw [Plan.first,show 4*a.m=2*a.m+2*a.m by omega,seriesPlus]
    congr 1
    exact seriesEq (by intro i hi; simp [initPos,hi])
  unfold front
  rw [map_congr_left (g.earliest),eq,← first,← e]
  exact p

theorem lowInputs {t} (ht : t < a.J) {x : Nat → Nat} {rest : List Nat}
    (b : a.Trace t x) (p : (front (a.U t) ps).Perm (series (2*a.m) x ++ rest)) :
    ((a.late t ps).map (pos (a.ceiling t))).Perm (series (2*a.m) x) := by
  have k := (g.noRetention _ ht).1
  have u := (a.window t).parts (a.entering t ps)
  change (a.early t ps ++ a.late t ps ++ a.kept t ps).Perm _ at u
  rw [(g.noRetention t ht).2,append_nil] at u
  have c : a.ceiling t = a.U t := if_pos ht
  have e : (a.late t ps ++ a.early t ps).Perm (active (a.U t) ps) := by
    rw [← c]; exact perm_append_comm.trans u
  have q := (e.map (pos (a.U t))).trans p
  rw [map_append] at q
  rw [c]
  have r := a.room t
  have scale := a.age t (by omega)
  have d := g.divide (by omega) k
  refine (selectLow q.symm ?_ (a.U t-40*a.gap t/100) ?_ ?_).1.symm
  · rw [length_map,series_len,d.2.1,width,if_pos ht]
  · intro z hz; obtain ⟨i,hi,rfl⟩ := mem_series.mp hz
    have := a.offset t i hi
    have := b.upper i hi; omega
  intro z hz; obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
  have h := (g.maxSimple (by omega) k hj)
  have m := ((Window.inE _ _ _).mp hj).1
  have s := (g.stageTests _ (by omega : t ≤ a.J+1)).reach m
  have y := ((Window.inE _ _ _).mp hj).2
  have dr := a.dropFacts t 0 (by omega) (a.widthPos t)
  have := a.Ustep t
  have := moved (inActive.mp m).2 (inActive.mp h.1).2 (by simp only [window] at y; omega)
  simp only [window,c,Path.bill] at *; omega

theorem genStep {t} (ht : t < a.J) {x : Nat → Nat}
    (b : a.Trace t x)
    (p : ((a.late t ps).map (pos (a.ceiling t))).Perm (series (2*a.m) x)) :
    ∃ y, a.Trace (t+1) y ∧
      ((a.early t ps).map (pos (a.U (t+1)))).Perm (series (2*a.m) y) := by
  have w : a.width t = 2*a.m := if_pos ht
  have pp : ((a.late t ps).map (pos (a.ceiling t))).Perm (series (a.width t) x) := w.symm ▸ p
  obtain ⟨y,z,bd,q,r,l⟩ := g.rankStep (by omega) (g.noRetention t ht).1 pp (by
    intro i hi; rw [w] at hi
    have := b.upper i hi; have := a.stepY t i (by omega); omega)
  rw [w] at bd q r l
  obtain ⟨v,e,le⟩ := assign (n := 2*a.m) (x := z) (y := a.Z t) (by
    intro i; rw [le_perm r]; exact g.endLimit ht i)
  exact ⟨y,.step ht b bd e (fun i hi => Nat.le_trans (l _ hi) (Nat.add_le_add_left (le _ hi) _)),q⟩

theorem generations (t) (ht : t < a.J) :
    ∃ x, a.Trace (t+1) x ∧
      ((a.early t ps).map (pos (a.U (t+1)))).Perm (series (2*a.m) x) := by
  induction t with
  | zero => exact g.genStep ht .base (g.lowInputs ht .base g.starts0)
  | succ t ih =>
    obtain ⟨x,b,p⟩ := ih (by omega)
    have e := g.exitSplit (by omega) (g.noRetention t (by omega)).1
    rw [if_pos ht,(g.noRetention t (by omega)).2,append_nil] at e
    have q := e.map (pos (a.U (t+1)))
    rw [map_append] at q
    exact g.genStep ht b (g.lowInputs ht b (q.trans (p.append_right _)))

theorem traceAtJ : ∃ x, a.Trace a.J x ∧
    (front a.u ps).Perm (series a.m x ++ series a.m (fun i => x (a.m+i))) := by
  have h := a.Jpos
  have lt : a.J-1 < a.J := by omega
  obtain ⟨x,b,p⟩ := g.generations _ lt
  have e := g.exitSplit (by omega) (g.noRetention _ lt).1
  rw [if_neg (by omega : ¬a.J-1+1 < a.J),(g.noRetention _ lt).2,append_nil,append_nil] at e
  have q := (e.map _).trans p
  rw [show a.J-1+1=a.J by omega] at b q
  rw [Nat.two_mul,seriesPlus] at q
  exact ⟨x,b,q⟩

theorem waitSplit {x : Nat → Nat} (b : a.Trace a.J x)
    (p : (front a.u ps).Perm (series a.m x ++ series a.m (fun i => x (a.m+i)))) :
    ((a.late a.J ps).map (pos a.u)).Perm (series a.m x) ∧
    ((a.kept a.J ps).map (pos a.u)).Perm (series a.m (fun i => x (a.m+i))) := by
  have q := ((g.refreshInput (by omega) (by omega) g.tightFirst).symm.map (pos a.u)).trans p
  rw [map_append] at q
  have len := (g.divide (by omega) g.tightFirst).2.1
  simp only [width,if_neg (by omega : ¬ a.J < a.J)] at len
  have pitch : a.pitch a.J = 1000*a.D := by
    unfold Plan.pitch
    rw [show a.J+2-a.J=2 by omega]; omega
  have m := a.mpos
  have top (i) (hi : i < 2*a.m) :
      x i ≤ a.F a.J + 101000*(a.D*a.m) := by
    have h := (b.upper i hi).2
    have z : a.index i ≤ 101*a.m := by unfold index; split <;> omega
    have z' := Nat.mul_le_mul_left a.D z
    rw [Nat.mul_left_comm a.D 101] at z'
    rw [Y,pitch,Nat.mul_assoc] at h; omega
  have mx (q) (hq : q ∈ active a.u ps) : pos a.u q ≤ a.F a.J + 101000*(a.D*a.m) := by
    have e := p.mem_iff.mp (mem_map_of_mem hq)
    simp only [mem_append,mem_series] at e
    rcases e with ⟨i,hi,he⟩|⟨i,hi,he⟩ <;> rw [← he] <;> apply top <;> omega
  have z := selectLow q.symm (by rw [series_len,length_map,len])
    (a.F a.J+1000*(a.D*a.m)) (by
      intro v hv; obtain ⟨i,hi,rfl⟩ := mem_series.mp hv
      have e := (b.upper i (by omega)).2
      rw [Y,pitch,index,if_pos hi,Nat.mul_assoc] at e
      have := Nat.mul_le_mul_left a.D (show i+1 ≤ a.m from hi); omega) (by
        intro v hv; obtain ⟨p,hp,rfl⟩ := mem_map.mp hv
        have h := g.retainedBound mx hp
        have eq : a.A 0 = a.F a.J + 1000*(100*(a.D*a.m)+a.D) := by
          rw [A,Y,pitch,index,if_neg (by omega),show 99*a.m+(a.m+0)+1=100*a.m+1 by omega,
            Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a.D 100]
        have := a.budget
        have := Nat.le_mul_of_pos_right a.D a.mpos
        have f : a.F a.J ≤ a.B 0 := (a.offset _ 0 (by omega)).1
        have := a.Dpos; omega)
  exact ⟨z.1.symm,z.2.symm⟩
end Routing
end Plan
end Visits
