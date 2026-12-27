import Surplus
/- dIHlHIb. Position Matching for the chronological schedule predicate. -/
namespace Visits
def deadline (d : List Nat) (i : Nat) := d[i]?.getD 0

structure Placed (d : List Nat) (x y : Nat → Nat) : Prop where
  valid : ∀ i, i < d.length →
    1 ≤ x i ∧ x i ≤ 2*d.length ∧ 1 ≤ y i ∧ y i ≤ 2*d.length ∧ x i ≠ y i ∧
    x i ≤ deadline d i ∧ y i ≤ x i + deadline d i
  sep : ∀ i j, i < j → j < d.length →
    x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j
  all : ∀ t, 1 ≤ t → t ≤ 2*d.length → ∃ i, i < d.length ∧ (x i = t ∨ y i = t)

variable {d : List Nat} {x y : Nat → Nat}

theorem Placed.chrono (a : Placed d x y) : Feasible d := by
  refine ⟨fun i => min (x i) (y i),fun i => max (x i) (y i),?_,?_,?_⟩
  · intro i hi
    have := a.valid i hi; unfold deadline at this; dsimp; omega
  · intro i j lt hj
    have := a.sep i j lt hj; dsimp; omega
  intro t lo hi
  obtain ⟨i,hi,he⟩ := a.all t lo hi
  exact ⟨i,hi,by dsimp; omega⟩

def points (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => points f n + f n

private theorem bigger {f g : Nat → Nat} {n : Nat}
    (ge : ∀ i, i < n → f i ≤ g i) :
    points f n ≤ points g n ∧
    (∀ i, i < n → f i < g i → points f n < points g n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,by intros; omega⟩
  | succ n ih =>
    obtain ⟨le,lt⟩ := ih fun j hj => ge _ (by omega)
    have := ge n (by omega)
    rw [points,points]
    refine ⟨by omega,fun i hi h => ?_⟩
    by_cases e : i = n
    · subst i; omega
    have := lt i (by omega) h; omega

def primary (d : List Nat) (x : Nat → Nat) (q : Nat) := ∃ i, i < d.length ∧ x i = q

def Packed (d : List Nat) (x : Nat → Nat) :=
  ∀ i, i < d.length → ∀ q, x i < q → q ≤ deadline d i → q ≤ 2*d.length → primary d x q

private def flip (a b t : Nat) := if t = a then b else if t = b then a else t

private theorem improve (a : Placed d x y) (bad : ¬ Packed d x) :
    ∃ X Y, Placed d X Y ∧ points x d.length < points X d.length := by
  unfold Packed at bad
  simp only [Classical.not_forall,not_imp] at bad
  obtain ⟨i,hi,q,lt,le,up,no⟩ := bad
  let f := flip (x i) q
  have inv (t) : f (f t) = t := by
    unfold f flip; (repeat' split) <;> omega
  have ne {s t} (h : s ≠ t) : f s ≠ f t := fun e => h (by
    have := congrArg f e; rwa [inv,inv] at this)
  have inc (j) (hj : j < d.length) : x j ≤ f (x j) ∧ f (x j) ≤ deadline d j := by
    have nq : x j ≠ q := fun e => no ⟨_,hj,e⟩
    unfold f flip
    have := a.valid j hj
    by_cases e : j = i
    · subst j; split <;> omega
    have : x j ≠ x i := by
      by_cases e' : j < i
      · exact (a.sep _ _ e' hi).1
      exact Ne.symm (a.sep _ _ (by omega : i < j) hj).1
    (repeat' split) <;> omega
  have vi := a.valid _ hi
  refine ⟨fun j => f (x j),fun j => f (y j),⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    have v := a.valid j hj
    have ny : y j ≠ x i := by
      by_cases e : j = i
      · subst j; exact Ne.symm vi.2.2.2.2.1
      by_cases e' : j < i
      · exact (a.sep _ _ e' hi).2.2.1
      exact Ne.symm (a.sep _ _ (by omega : i < j) hj).2.1
    have cut := inc _ hj
    have diff := ne v.2.2.2.2.1
    have rng (t) (h : 1 ≤ t ∧ t ≤ 2*d.length) : 1 ≤ f t ∧ f t ≤ 2*d.length := by
      unfold f flip; (repeat' split) <;> omega
    have rx := rng (x j) (by omega)
    have ry := rng (y j) (by omega)
    have : f (y j) ≤ y j := by unfold f flip; rw [if_neg ny]; split <;> omega
    omega
  · intro j k lt hk
    obtain ⟨a,b,c,e⟩ := a.sep j k lt hk
    exact ⟨ne a,ne b,ne c,ne e⟩
  · intro t lo ht
    have rng : 1 ≤ f t ∧ f t ≤ 2*d.length := by
      unfold f flip; (repeat' split) <;> omega
    obtain ⟨j,hj,he⟩ := a.all _ rng.1 rng.2
    refine ⟨j,hj,?_⟩
    rcases he with h|h
    · exact Or.inl ((congrArg f h).trans (inv _))
    · exact Or.inr ((congrArg f h).trans (inv _))
  exact (bigger (g := fun j => f (x j)) (fun j hj => (inc _ hj).1)).2 i hi
    (by simp [f,flip,lt])

theorem canonical (d : List Nat) :
    Feasible d ↔ ∃ x y, Placed d x y ∧ Packed d x := by
  constructor
  · rintro ⟨x,y,h,sep,all⟩
    have p : Placed d x y := ⟨by
      intro i hi; have := h _ hi; unfold deadline; omega,sep,all⟩
    clear h sep all
    let cap := points (fun _ => 2*d.length) d.length
    induction e : cap - points x d.length using Nat.strongRecOn generalizing x y with
    | ind n ih =>
      by_cases h : Packed d x
      · exact ⟨x,y,p,h⟩
      obtain ⟨X,Y,v,w⟩ := improve p h
      have z : points X d.length ≤ cap := (bigger (g := fun _ => 2*d.length)
        (fun i hi => (v.valid i hi).2.1)).1
      exact ih _ (by omega : cap - points X d.length < n) X Y v rfl
  rintro ⟨x,y,a,_⟩; exact a.chrono

def above (x : Nat → Nat) (q i : Nat) := if q < x i then 1 else 0

private theorem step (x : Nat → Nat) (q n : Nat)
    (inj : ∀ i j, i < j → j < n → x i ≠ x j) :
    points (above x q) n = points (above x (q+1)) n +
      (if (List.range n).any (fun i => x i == q+1) then 1 else 0) := by
  induction n with
  | zero => simp [points]
  | succ n ih =>
    rw [points,points,ih (by intros; apply inj <;> omega),List.range_succ,List.any_append]
    by_cases he : x n = q+1
    · have no : (List.range n).any (fun i => x i == q+1) = false := by
        simp; intro i hi; rw [← he]; exact inj i n hi (by omega)
      simp [no,above,he]
    simp [above,he]
    (repeat' split) <;> omega

private theorem force {X Y : Nat → Nat} {q : Nat}
    (_a : Placed d x y) (b : Placed d X Y) (p : Packed d x)
    (up : q ≤ 2*d.length)
    (same : points (above x q) d.length = points (above X q) d.length)
    (h : primary d X q) : primary d x q := by
  apply Classical.byContradiction
  intro no
  have greater (i) (hi : i < d.length) (e : q ≤ X i) : q < x i := by
    have hv := b.valid _ hi
    by_cases lt : x i < q
    · exact False.elim (no (p _ hi q lt (by omega) up))
    have : x i ≠ q := fun eq => no ⟨i,hi,eq⟩
    omega
  obtain ⟨i,hi,eq⟩ := h
  have := (bigger (f := above X q) (g := above x q) (n := d.length)
    (by intro j hj; have := greater j hj; unfold above; (repeat' split) <;> omega)).2
    i hi (by simp [above,eq,greater i hi (by omega)])
  omega

theorem uniqueSlots {X Y : Nat → Nat} (a : Placed d x y) (b : Placed d X Y)
    (p : Packed d x) (r : Packed d X) (q : Nat) :
    primary d x q ↔ primary d X q := by
  have same : points (above x q) d.length = points (above X q) d.length := by
    induction e : 2*d.length-q using Nat.strongRecOn generalizing q with
    | ind n ih =>
      by_cases high : 2*d.length ≤ q
      · apply Nat.le_antisymm
        · exact (bigger (by intro i hi; have := a.valid i hi; unfold above
                            (repeat' split) <;> omega)).1
        · exact (bigger (by intro i hi; have := b.valid i hi; unfold above
                            (repeat' split) <;> omega)).1
      have h := ih (2*d.length-(q+1)) (by omega) (q+1) rfl
      have eq : primary d x (q+1) ↔ primary d X (q+1) :=
        ⟨force b a r (by omega) h.symm,force a b p (by omega) h⟩
      rw [step _ _ _ (fun i j e h => (a.sep i j e h).1),
        step X _ _ (fun i j e h => (b.sep i j e h).1),h]
      simp [primary] at eq
      simp [eq]
  by_cases up : q ≤ 2*d.length
  · exact ⟨force b a r up same.symm,force a b p up same⟩
  constructor
  · rintro ⟨i,hi,e⟩; have := a.valid i hi; omega
  · rintro ⟨i,hi,e⟩; have := b.valid i hi; omega

example : ∃ x y, Placed [3,3,3] x y ∧ Packed [3,3,3] x := by
  exact (canonical _).mp ((smallCorrect true 2).mpr rfl)
example (x y : Nat → Nat) (a : Placed [3,3,3] x y) (p : Packed [3,3,3] x) :
    primary [3,3,3] x 3 := by
  have v := a.valid 0 (by decide)
  simp [deadline] at v
  by_cases e : x 0 = 3
  · exact ⟨0,by decide,e⟩
  exact p _ (by decide : 0 < [3,3,3].length) _ (by omega) (by decide) (by decide)
#print axioms canonical
#print axioms uniqueSlots
end Visits
