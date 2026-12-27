import Flow
/- dIHlHIb. Increasing path decomposition with arbitrary multiplicities at sinks. -/
namespace Visits
open List

inductive Chain : Nat → Nat → List Arc → Prop where
  | nil (i) : Chain i i []
  | cons {i j k l} (lt : i < j) (tail : Chain j k l) : Chain i k ((i,j)::l)

structure Path where
  src : Nat
  dst : Nat
  edges : List Arc
  chain : Chain src dst edges

def flattenPaths (ps : List Path) := ps.flatMap Path.edges

theorem Chain.bounds {i j l} (a : Chain i j l) :
    i ≤ j ∧ ∀ e ∈ l, i ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ j := by
  induction a with
  | nil => simp
  | cons lt _ ih =>
    refine ⟨by omega,?_⟩
    intro e he
    rcases mem_cons.mp he with rfl|h
    · exact ⟨Nat.le_refl _,lt,ih.1⟩
    have := ih.2 _ h; omega

theorem Chain.balance {i j l} (a : Chain i j l) (v : Nat) :
    (l.map Prod.fst).count v + (if j = v then 1 else 0) =
    (l.map Prod.snd).count v + (if i = v then 1 else 0) := by
  induction a with
  | nil => rfl
  | cons lt _ ih =>
    simp only [map_cons,count_cons,beq_iff_eq]; omega

theorem pathBalance (ps : List Path) :
    ((flattenPaths ps).map Prod.fst ++ ps.map Path.dst).Perm
      ((flattenPaths ps).map Prod.snd ++ ps.map Path.src) := by
  simp only [perm_iff_count,count_append]
  intro v
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have := p.chain.balance v
    simp only [flattenPaths,flatMap_cons,map_append,map_cons,count_append,count_cons,
      beq_iff_eq] at ih ⊢; omega

theorem beforeStart {i j l} (a : Chain i j l) {h} (lo : h < 2*i) :
    credit l h = 0 := by
  unfold credit
  rw [filter_eq_nil_iff.mpr]
  · rfl
  intro e he; have := a.bounds.2 _ he
  simp [lit]; omega

theorem Chain.unit {i j l} (a : Chain i j l) (h) : credit l h ≤ 1 := by
  induction a with
  | nil => exact Nat.zero_le _
  | @cons i mid j l lt t ih =>
    by_cases b : lit h (i,mid) = true
    · have e : h < 2*mid := by simp [lit,cap] at b; omega
      have := beforeStart t e
      unfold credit at *
      simp [b,this]
    simpa [credit,b] using ih

theorem Chain.miss {i j l} (a : Chain i j l) (x) (hx : x ∈ l.map Prod.snd) :
    credit l (2*x-1) = 0 := by
  induction a with
  | nil => contradiction
  | @cons i mid j l lt t ih =>
    rw [map_cons,mem_cons] at hx
    have miss : mid ≤ x ∧ credit l (2*x-1) = 0 := by
      rcases hx with e|m
      · change x = mid at e
        subst x; exact ⟨by omega,beforeStart t (by omega)⟩
      obtain ⟨e,he,rfl⟩ := mem_map.mp m
      have := t.bounds.2 _ he
      exact ⟨by omega,ih (mem_map_of_mem he)⟩
    have no : lit (2*x-1) (i,mid) = false := by simp [lit,cap]; omega
    unfold credit at *
    simp [no,miss.2]

private theorem pull {α : Type} {f : α → Nat} {l : List α} {x xs}
    (p : (l.map f).Perm (x::xs)) :
    ∃ u r, f u = x ∧ (u::r).Perm l ∧ (r.map f).Perm xs := by
  obtain ⟨w,h,e⟩ := reorder p
  obtain ⟨u,r,rfl,hf,hr⟩ := map_eq_cons_iff.mp e
  exact ⟨u,r,hf,h,hr ▸ Perm.refl _⟩

-- Consume an edge with smallest start. It has no incoming predecessor
-- among remaining edges. Move that source to the far end, recurse and
-- prepend the consumed edge to the path found there.
theorem decompose (l : List Arc) (src dst : List Nat)
    (up : ∀ e ∈ l, e.1 < e.2)
    (deg : (l.map Prod.fst ++ dst).Perm (l.map Prod.snd ++ src)) :
    ∃ ps : List Path, (ps.map Path.src).Perm src ∧ (ps.map Path.dst).Perm dst ∧
      (flattenPaths ps).Perm l := by
  induction hn : l.length generalizing l src with
  | zero =>
    have e := length_eq_zero_iff.mp hn
    subst l
    let single (i) : Path := ⟨i,i,[],.nil _⟩
    refine ⟨src.map single,by simp [single,Function.comp_def],?_,?_⟩
    · simpa [single,Function.comp_def] using deg.symm
    simp [flattenPaths,single,Function.comp_def]
  | succ n ih =>
    obtain ⟨⟨x,y⟩,r,p,low⟩ := takeMin (xs := l) Prod.fst
      (by intro e; rw [e,length_nil] at hn; omega)
    have len := p.length_eq; rw [length_cons] at len
    have lt : x < y := up _ (p.mem_iff.mpr (mem_cons_self ..))
    have rest (i) (hi : i ∈ r) := up i (p.mem_iff.mpr (mem_cons_of_mem _ hi))
    have d := ((p.symm.map Prod.fst).append_right dst).trans
      (deg.trans ((p.map Prod.snd).append_right src))
    have m : x ∈ src := by
      have := d.mem_iff.mp (show x ∈ _ from mem_append_left _ (by simp))
      simp only [mem_append,map_cons,mem_cons,mem_map] at this
      rcases this with (e|⟨i,hi,e⟩)|h
      · change x = y at e; omega
      · have z : x ≤ i.1 := low i hi; have := rest i hi; omega
      exact h
    have q := perm_cons_erase m
    have dr : (r.map Prod.fst ++ dst).Perm (r.map Prod.snd ++ y::src.erase x) := by
      apply perm_iff_count.mpr
      intro v
      have := perm_iff_count.mp d v
      have := perm_iff_count.mp q v
      simp only [map_cons,count_append,count_cons,beq_iff_eq] at *; omega
    obtain ⟨ps,psx,psy,pr⟩ := ih r _ rest dr (by omega)
    obtain ⟨u,t,eq,perm,start⟩ := pull psx
    subst y
    let w : Path := ⟨x,u.dst,(x,u.src)::u.edges,.cons lt u.chain⟩
    refine ⟨w::t,(start.cons x).trans q.symm, (perm.map Path.dst).trans psy,?_⟩
    have := (perm.flatMap_right Path.edges).trans pr
    exact (this.cons (x,u.src)).trans p.symm

namespace Plan
variable (a : Plan)

structure Routing (ps : List Path) : Prop where
  starts : (ps.map Path.src).Perm a.sources
  ends : (ps.map Path.dst).Perm a.sinks
  disjoint : ((flattenPaths ps).map Prod.fst).Nodup
  cover : a.covers (flattenPaths ps)

theorem paths : Feasible a.deadlines ↔ ∃ ps, a.Routing ps := by
  rw [a.flowIff]
  constructor
  · rintro ⟨l,g⟩
    obtain ⟨ps,p,q,r⟩ := decompose l _ _ (fun i hi => (g.valid i hi).2.1) g.degrees
    exact ⟨ps,p,q,(r.symm.map Prod.fst).nodup g.nd,fun h hh =>
      by rw [creditPerm r]; exact g.test h hh⟩
  rintro ⟨ps,g⟩
  refine ⟨flattenPaths ps,g.disjoint,?_,?_,g.cover⟩
  · intro i hi
    obtain ⟨p,hp,m⟩ := mem_flatMap.mp hi
    have h := a.sourceFacts.2.2 _ (g.starts.mem_iff.mp (mem_map_of_mem hp))
    have t := mem_slots.mp (a.sinkFacts.2.1 _ (g.ends.mem_iff.mp (mem_map_of_mem hp))).1
    have := p.chain.bounds.2 _ m; omega
  exact (Perm.append_left _ g.ends.symm).trans
    ((pathBalance ps).trans (Perm.append_left _ g.starts))

theorem nonempty {ps} (g : a.Routing ps) {p} (hp : p ∈ ps) : p.src < p.dst := by
  have := p.chain.bounds.1
  have start := (a.source_iff _).mp (g.starts.mem_iff.mp (mem_map_of_mem hp))
  have finish := (a.sinkFacts.2.1 _ (g.ends.mem_iff.mp (mem_map_of_mem hp))).2
  apply Nat.lt_of_le_of_ne this
  intro eq; rw [eq,finish] at start; contradiction

example : Feasible triPlan.deadlines ↔ ∃ ps, triPlan.Routing ps := triPlan.paths
end Plan
example : ∃ ps : List Path, (ps.map Path.src).Perm [4] ∧ (ps.map Path.dst).Perm [12] ∧
    (flattenPaths ps).Perm [(4,9),(9,12)] := by
  apply decompose
  · simp
  simp only [map_cons,map_nil,cons_append,nil_append]
  exact (Perm.swap 9 4 _).trans (Perm.cons 9 (Perm.swap 12 4 []))
example : credit [(4,9),(9,12)] 17 = 0 := by decide
#print axioms decompose
#print axioms Plan.paths
end Visits
