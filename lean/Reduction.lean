import Equality
/- dIHlHIb. The sorted, fully expanded reduction. -/
namespace Visits
open List

structure Simple (n : Nat) where
  edge : Fin n → Fin n → Bool
  no : ∀ i, edge i i = false
  symm : ∀ i j, edge i j = edge j i

variable {k n : Nat}

theorem distinctPerm {l r : List Nat} (p : l.Perm r) : distinct l = distinct r := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [distinct,ih,p.mem_iff]
  | swap x y l =>
    by_cases eq : x=y
    · subst x; rfl
    simp only [distinct,mem_cons,eq,Ne.symm eq,false_or]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem surplusPerm {l r} (p : List.Perm l r) : surplus l = surplus r := by
  rw [surplus,surplus,p.length_eq,distinctPerm p]

theorem Plan.relabel (a : Plan) {d : List Nat} (q : d.Perm a.deadlines) :
    Feasible d ↔ Feasible a.deadlines := by
  have h := a.primaryProfile
  have b : Profile d a.prim := by
    refine ⟨h.nd,h.len.trans q.length_eq.symm,?_,?_,?_⟩
    · rw [q.length_eq]; exact h.bounds
    · intro t; rw [le_perm q]; exact h.dom _
    intro t hi no
    rw [q.length_eq] at hi
    rw [le_perm q]; exact h.packed t hi no
  have part : (a.prim++a.sec).Perm (slots (2*d.length)) := by rw [q.length_eq]; exact a.partition
  rw [positions b part,positions h a.partition]
  exact Match.permute q (.refl _) (.refl _)

namespace Simple
variable (G : Simple n)
def HasClique (k : Nat) := Menus.Clique k (fun i j => G.edge i j = true)

def direct (k : Nat) : Bool :=
  if k = 0 then true else if k = 1 then decide (0 < n)
  else if k = 2 then (List.ofFn (fun i : Fin n => i)).any (fun i => (List.ofFn (fun j : Fin n => j)).any (G.edge i)) else false

theorem directCorrect (small : ¬(3 ≤ k ∧ 2 ≤ n)) :
    G.direct k = true ↔ G.HasClique k := by
  unfold direct HasClique Menus.Clique
  split
  next e =>
    subst k
    exact iff_of_true rfl ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  split
  next e =>
    subst k
    rw [decide_eq_true_eq]
    constructor
    · intro hn; exact ⟨fun _ => ⟨0,hn⟩,by intro i j ne; omega⟩
    rintro ⟨v,_⟩; have := (v 0).isLt; omega
  split
  next e =>
    subst k
    simp only [List.any_eq_true,List.mem_ofFn,exists_eq, true_and]
    constructor
    · rintro ⟨u,v,h⟩
      refine ⟨fun i => if i.val = 0 then u else v,?_⟩
      intro i j ne
      have rev := (G.symm v u).trans h
      dsimp only
      (repeat' split) <;> first | assumption | omega
    rintro ⟨v,h⟩; exact ⟨_,_,h 0 1 (by decide)⟩
  simp only [Bool.false_eq_true,false_iff]
  rintro ⟨v,h⟩
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  have e := h x y (by apply Fin.ne_of_val_ne; simp [x,y])
  have eq : v x = v y := by omega
  rw [eq,G.no] at e; contradiction

noncomputable def raw (k : Nat) : List Nat :=
  if h : 3 ≤ k ∧ 2 ≤ n then (makePlan h.1 G.edge).deadlines
  else small (G.direct k) (6*(k*(k-1)))

noncomputable def output (k : Nat) := (G.raw k).mergeSort (fun i j => decide (i ≤ j))
theorem sorted (k) : (G.output k).Pairwise (· ≤ ·) := by
  have p := sorted_mergeSort (le := fun i j : Nat => decide (i ≤ j))
    (by simp; intros; omega) (by simp; intros; omega) (G.raw k)
  exact p.imp (by intro _ _ h; exact of_decide_eq_true h)

theorem main (hk : 3 ≤ k) (hn : 2 ≤ n) :
    let a := makePlan hk G.edge
    (Feasible (G.output k) ↔ G.HasClique k) ∧
    surplus (G.output k) = 6*(k*(k-1)) ∧
    (G.output k).length = a.c/2+a.s+a.c ∧ a.s ≤ polyCore k n ∧
    (G.output k).length ≤ polySize k n ∧
    (∀ x ∈ G.output k, 1 ≤ x ∧ x ≤ 2*(G.output k).length ∧ x ≤ polySize k n) ∧
    (G.output k).Pairwise (· ≤ ·) := by
  let a := makePlan hk G.edge
  have p : (G.output k).Perm a.deadlines := by
    have q : (G.output k).Perm (G.raw k) := mergeSort_perm _ _
    rw [raw,dif_pos ⟨hk,hn⟩] at q; exact q
  have b := output_bound k n hn a.events.target
  refine ⟨?_,(surplusPerm p).trans a.surplusCount,p.length_eq.trans a.taskCount,
    scale_bound k n hn, by rw [p.length_eq]; exact b.1,?_,G.sorted k⟩
  · rw [a.relabel p]
    constructor
    · intro f
      obtain ⟨ps,h⟩ := a.paths.mp f
      exact (Menus.toArray hk hn _ G.no).mp (h.recover (weightSum _ _))
    exact schedule hk hn _ G.no
  intro x hx
  have m := p.mem_iff.mp hx
  rw [p.length_eq]
  exact ⟨(a.sizeExact.2 x m).1,(a.sizeExact.2 x m).2,b.2 x m⟩

/-- Every graph and clique size, including the directly decidable cases. -/
theorem reduction (k) :
    (Feasible (G.output k) ↔ G.HasClique k) ∧
    surplus (G.output k) = 6*(k*(k-1)) ∧
    (G.output k).length ≤ polySize k n ∧
    (∀ x ∈ G.output k, 1 ≤ x ∧ x ≤ 2*(G.output k).length ∧ x ≤ polySize k n) ∧
    (G.output k).Pairwise (· ≤ ·) := by
  by_cases h : 3 ≤ k ∧ 2 ≤ n
  · obtain ⟨f,s,_,_,b,d,r⟩ := G.main h.1 h.2
    exact ⟨f,s,b,d,r⟩
  let r := 6*(k*(k-1))
  have e : G.output k = small (G.direct k) r := by
    rw [output,raw,dif_neg h]
    apply mergeSort_of_sorted
    unfold small
    (repeat' split) <;> simp
  have b : r+2 ≤ polySize k n := by
    have := Nat.mul_le_mul_left k (show k-1 ≤ k by omega)
    unfold r polySize; omega
  refine ⟨?_,?_,?_,?_,G.sorted k⟩
  · rw [e,smallCorrect,G.directCorrect h]
  · rw [e]; exact smallCount _ _
  · rw [e,small]; (repeat' split) <;> simp <;> omega
  rw [e,small]; (repeat' split) <;> simp <;> intros <;> omega

def complete (n) : Simple n := ⟨@Menus.complete n,by simp [Menus.complete],by
  intro i j; simp [Menus.complete,eq_comm]⟩
def empty (n) : Simple n := ⟨fun _ _ => false,fun _ => rfl,fun _ _ => rfl⟩

example : Feasible ((complete 3).output 3) ∧ surplus ((complete 3).output 3) = 36 :=
  ⟨((complete 3).reduction 3).1.mpr ⟨id,fun _ _ h => decide_eq_true h⟩,
   ((complete 3).reduction 3).2.1⟩

example : ¬ Feasible ((empty 2).output 3) := by
  rw [((empty 2).main (k := 3) (by decide) (by decide)).1]
  rintro ⟨v,h⟩; exact Bool.noConfusion (h 0 1 (by decide))

example : Feasible ((empty 0).output 0) :=
  ((empty 0).reduction 0).1.mpr ⟨Fin.elim0,fun i => Fin.elim0 i⟩
example : ¬ Feasible ((empty 0).output 1) := by
  rw [((empty 0).reduction 1).1]; rintro ⟨v,_⟩; exact Fin.elim0 (v 0)
example : Feasible ((complete 2).output 2) :=
  ((complete 2).reduction 2).1.mpr ⟨id,fun _ _ h => decide_eq_true h⟩
end Simple

#print axioms Plan.Routing.flowCounts
#print axioms Plan.Routing.endPairs
#print axioms Plan.Routing.noRetention
#print axioms Plan.Routing.localRank
#print axioms Plan.Routing.traceAtJ
#print axioms Plan.Trace.exact
#print axioms Plan.Routing.recover
#print axioms Simple.directCorrect
#print axioms Simple.main
#print axioms Simple.reduction
end Visits
