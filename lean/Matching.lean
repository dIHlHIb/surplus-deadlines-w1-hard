import Targets
import Canonical
/- dIHlHIb. The position matching interface of Section 3. -/
namespace Visits
open List
variable {α β : Type}

theorem ndCount [DecidableEq α] {l : List α} (h : l.Nodup) (x : α) :
    l.count x = if x ∈ l then 1 else 0 := by
  by_cases m : x ∈ l
  · have p := perm_cons_erase m
    rw [perm_iff_count.mp p x,count_cons_self,count_eq_zero.mpr h.not_mem_erase,if_pos m]
  rw [count_eq_zero.mpr m,if_neg m]

theorem permND [DecidableEq α] {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (e : ∀ i, i ∈ l ↔ i ∈ r) : l.Perm r := by
  apply perm_iff_count.mpr
  intro i; simp only [ndCount hl,ndCount hr,e]

theorem cancel [DecidableEq α] {a b c d : List α} (x : a.Perm b)
    (y : (a++c).Perm (b++d)) : c.Perm d := by
  apply perm_iff_count.mpr
  intro i
  have := perm_iff_count.mp y i
  rw [count_append,count_append,perm_iff_count.mp x] at this; omega

theorem le_perm {l r : List Nat} (p : l.Perm r) (h) : leCount l h = leCount r h :=
  (p.filter _).length_eq

theorem le_cons (x : Nat) (l : List Nat) (h) :
    leCount (x::l) h = leCount l h + if x ≤ h then 1 else 0 := by
  by_cases e : x ≤ h <;> simp [leCount,e]

theorem mapCount {l : List α} {f g : α → Nat} {h : Nat}
    (sub : ∀ i ∈ l, f i ≤ h → g i ≤ h) : leCount (l.map f) h ≤ leCount (l.map g) h := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := sub a (by simp)
    have := ih (fun i hi => sub i (by simp [hi]))
    rw [map_cons,map_cons,le_cons,le_cons]; (repeat' split) <;> omega

theorem reorder {xs : List α} {f : α → β} {ys} (p : (xs.map f).Perm ys) :
    ∃ zs : List α, zs.Perm xs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil => exact ⟨xs,.refl _,p.eq_nil⟩
  | cons y ys ih =>
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (p.symm.mem_iff.mp (mem_cons_self ..))
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hx
    have perm : (l++x::r).Perm (x::(l++r)) := perm_middle
    have px := (perm.symm.map f).trans p
    rw [map_cons] at px
    obtain ⟨z,hz,ez⟩ := ih px.cons_inv
    exact ⟨x::z,(hz.cons x).trans perm.symm,by rw [map_cons,ez]⟩

theorem takeMin {xs : List α} (f : α → Nat) (h : xs ≠ []) :
    ∃ a l, xs.Perm (a::l) ∧ ∀ b ∈ l, f a ≤ f b := by
  cases e : (xs.map f).min? with
  | none => exact False.elim (h (map_eq_nil_iff.mp (min?_eq_none_iff.mp e)))
  | some n =>
    obtain ⟨m,low⟩ := (min?_eq_some_iff Nat.le_refl (by intros; omega)
      (by intros; omega)).mp e
    obtain ⟨a,ha,rfl⟩ := mem_map.mp m
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp ha
    have p : (l++a::r).Perm (a::(l++r)) := perm_middle
    exact ⟨a,_,p,fun b hb => low _ (mem_map.mpr ⟨b,p.mem_iff.mpr (by simp [hb]),rfl⟩)⟩

-- Greedy capacity matching, including ties.
theorem dominate {xs : List α} {ys : List Nat} (f : α → Nat)
    (len : xs.length = ys.length)
    (h : ∀ t, leCount (xs.map f) t ≤ leCount ys t) :
    ∃ z : List (α × Nat), (z.map Prod.fst).Perm xs ∧ (z.map Prod.snd).Perm ys ∧
      ∀ i ∈ z, i.2 ≤ f i.1 := by
  induction n : xs.length generalizing xs ys with
  | zero =>
    rw [length_eq_zero_iff.mp n,length_eq_zero_iff.mp (len.symm.trans n)]
    exact ⟨[],.nil,.nil,by simp⟩
  | succ n ih =>
    obtain ⟨a,x,p,lo⟩ := takeMin (xs := xs) f (by intro e; simp [e] at *)
    obtain ⟨b,y,q,_⟩ := takeMin (xs := ys) id (by intro e; rw [e,length_nil] at len; omega)
    have test (t) := h t
    simp only [le_perm (p.map f),le_perm q,map_cons,le_cons] at test
    have small (t) (lt : t < f a) : leCount (x.map f) t = 0 := by
      apply noneBefore
      intro i hi; obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
      have := lo u hu; omega
    have ba : b ≤ f a := by
      by_cases e : b ≤ f a
      · exact e
      have r := test (f a)
      have z : leCount y (f a) = 0 := by
        apply noneBefore
        intro i hi
        have := (show ∀ u ∈ y, b ≤ u from by assumption) i hi; omega
      (repeat' split at r) <;> omega
    have l := p.length_eq
    have r := q.length_eq
    simp only [length_cons] at l r
    have rest (t) : leCount (x.map f) t ≤ leCount y t := by
      by_cases lt : t < f a
      · rw [small t lt]; omega
      have := test t
      (repeat' split at this) <;> omega
    obtain ⟨z,hx,hy,valid⟩ := ih (xs := x) (ys := y) (by omega) rest (by omega)
    refine ⟨(a,b)::z,(hx.cons _).trans p.symm,(hy.cons _).trans q.symm,?_⟩
    intro i hi
    rcases mem_cons.mp hi with rfl|hi
    · exact ba
    exact valid _ hi

abbrev Arc := Nat × Nat
def cap (u : Arc) := u.1+u.2
structure Fits (d p t : List Nat) (l : List Arc) : Prop where
  starts : (l.map Prod.fst).Perm p
  ends : (l.map Prod.snd).Perm d
  up : ∀ u ∈ l, u.1 ≤ u.2
  cover : ∀ h, leCount (l.map cap) h ≤ leCount t h

def Match (d p t : List Nat) := ∃ l, Fits d p t l

-- Count of primaries at every cut dominates that of deadlines. A missing
-- primary at the next slot forces equality at this cut.
structure Profile (d p : List Nat) : Prop where
  nd : p.Nodup
  len : p.length = d.length
  bounds : ∀ x ∈ p, 1 ≤ x ∧ x ≤ 2*d.length
  dom : ∀ h, leCount d h ≤ leCount p h
  packed : ∀ h, h+1 ≤ 2*d.length → h+1 ∉ p → leCount p h = leCount d h

theorem Profile.unique {d p q} (a : Profile d p) (b : Profile d q) : p.Perm q := by
  have recu {r} (g : Profile d r) (h) (hi : h < 2*d.length) :
      leCount r h = max (leCount d h) (leCount r (h+1)-1) := by
    rw [countNext g.nd]
    have := g.dom h
    split
    · omega
    next no => have := g.packed _ hi no; omega
  have same (h) : leCount p h = leCount q h := by
    induction e : 2*d.length-h using Nat.strongRecOn generalizing h with
    | ind n ih =>
      by_cases hi : h < 2*d.length
      · rw [recu a _ hi,recu b _ hi,ih _ (by omega : 2*d.length-(h+1)<n) (h+1) rfl]
      rw [full (fun x hx => Nat.le_trans (a.bounds x hx).2 (by omega)),
        full (fun x hx => Nat.le_trans (b.bounds x hx).2 (by omega)),a.len,b.len]
  apply permND a.nd b.nd
  intro i
  cases i with
  | zero =>
    exact iff_of_false (fun h => by have := a.bounds _ h; omega)
      (fun h => by have := b.bounds _ h; omega)
  | succ i =>
    have := same (i+1)
    rw [countNext a.nd,countNext b.nd,same i] at this
    split at this <;> split at this <;> simp_all only [iff_self,not_false_eq_true] <;> omega

private theorem deliver {d : List Nat} {x y : Nat → Nat}
    (part : (series d.length x ++ series d.length y).Perm (slots (2*d.length)))
    (valid : ∀ i, i < d.length → x i ≤ deadline d i ∧ y i ≤ x i + deadline d i) :
    Feasible d := by
  obtain ⟨nx,ny,diff⟩ := pairwise_append.mp (part.symm.nodup (slotsND _))
  have region (i) (hi : i < d.length) :
      (1 ≤ x i ∧ x i ≤ 2*d.length) ∧ (1 ≤ y i ∧ y i ≤ 2*d.length) :=
    ⟨mem_slots.mp (part.mem_iff.mp (mem_append_left _ (mem_series.mpr ⟨_,hi,rfl⟩))),
     mem_slots.mp (part.mem_iff.mp (mem_append_right _ (mem_series.mpr ⟨_,hi,rfl⟩)))⟩
  have sep (i j) (hi : i < d.length) (hj : j < d.length) : x i ≠ y j :=
    diff _ (mem_series.mpr ⟨_,hi,rfl⟩) _ (mem_series.mpr ⟨_,hj,rfl⟩)
  have inj {f} (h : (series d.length f).Nodup) (i j) (lt : i < j) (hj : j < d.length) :
      f i ≠ f j := by
    have := pairwise_iff_getElem.mp h i j (by simp; omega) (by simp; omega) lt
    simpa only [series,getElem_map,getElem_range] using this
  apply Placed.chrono (x := x) (y := y)
  refine ⟨fun i hi => ?_,fun i j lt hj => ?_,fun t lo up => ?_⟩
  · obtain ⟨⟨a,b⟩,c,e⟩ := region _ hi
    exact ⟨a,b,c,e,sep i i hi hi,valid _ hi⟩
  · exact ⟨inj nx i j lt hj,sep i j (by omega) hj,
      Ne.symm (sep j i hj (by omega)),inj ny i j lt hj⟩
  have := part.mem_iff.mpr (mem_slots.mpr ⟨lo,up⟩)
  simp only [mem_append,mem_series] at this
  rcases this with ⟨i,h,e⟩|⟨i,h,e⟩
  · exact ⟨i,h,Or.inl e⟩
  · exact ⟨i,h,Or.inr e⟩

theorem fromMatch {d p t} (part : (p++t : List Nat).Perm (slots (2*d.length)))
    (eq : p.length = d.length) (m : Match d p t) : Feasible d := by
  obtain ⟨l,a⟩ := m
  have len := part.length_eq
  have ld := a.ends.length_eq
  rw [length_map] at ld
  rw [length_append,slotLen] at len
  obtain ⟨z,zl,zt,g⟩ := dominate cap (xs := l) (ys := t) (by omega) a.cover
  let f (w : Arc × Nat) := w.1.2
  obtain ⟨w,perm,ed⟩ := reorder (xs := z) (f := f) (ys := d)
    (by simpa only [map_map,Function.comp_def,f] using (zl.map Prod.snd).trans a.ends)
  let atI (i : Nat) := w[i]?.getD ((0,0),0)
  have lw : w.length = d.length := by rw [← ed,length_map]
  have atMem (i) (hi : i < d.length) : atI i ∈ w := by
    simp [atI,getElem?_eq_getElem (show i < w.length by omega)]
  have se (k : Arc × Nat → Nat) :
      series d.length (fun i => k (atI i)) = w.map k := by
    apply ext_getElem (by simp [lw])
    intro i hi _
    rw [series_len] at hi
    simp [series,atI,getElem?_eq_getElem (show i < w.length by omega)]
  apply deliver (x := fun i => (atI i).1.1) (y := fun i => (atI i).2)
  · rw [se (fun j => j.1.1),se Prod.snd]
    refine Perm.trans (Perm.append ?_ ((perm.map Prod.snd).trans zt)) part
    simpa only [map_map,Function.comp_def] using
      (((perm.map Prod.fst).trans zl).map Prod.fst).trans a.starts
  intro i hi
  have h := perm.mem_iff.mp (atMem _ hi)
  have b := a.up (atI i).1 (zl.mem_iff.mp (mem_map.mpr ⟨_,h,rfl⟩))
  have c := g _ h
  have de : deadline d i = (atI i).1.2 := by
    unfold deadline
    rw [← ed]
    simp [atI,f,getElem?_eq_getElem (show i < w.length by omega)]
  rw [de]; exact ⟨b,c⟩

theorem positions {d p t} (a : Profile d p)
    (part : (p++t).Perm (slots (2*d.length))) :
    Feasible d ↔ Match d p t := by
  refine ⟨?_,fromMatch part a.len⟩
  intro feasible
  obtain ⟨x,y,b,k⟩ := (canonical _).mp feasible
  let I := List.range d.length
  let e := deadline d
  have de : I.map e = d := by
    apply ext_getElem (by simp [I])
    intro i _ hi
    simp [I,e,deadline,getElem?_eq_getElem hi]
  have nd (f : Nat → Nat) (inj : ∀ i j, i < j → j < d.length → f i ≠ f j) :
      (I.map f).Nodup := by
    apply seriesND
    intro i j hi hj eq
    by_cases h : i < j
    · exact False.elim (inj _ _ h hj eq)
    by_cases g : j < i
    · exact False.elim (inj _ _ g hi eq.symm)
    omega
  have ndx := nd x fun i j h hj => (b.sep i j h hj).1
  have ndy := nd y fun i j h hj => (b.sep i j h hj).2.2.2
  have xy : (I.map x ++ I.map y).Perm (slots (2*d.length)) := by
    apply permND _ (slotsND _)
    · intro u
      simp only [I,mem_append,mem_map,mem_range,mem_slots]
      constructor
      · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> have := b.valid i hi <;> omega
      rintro ⟨lo,up⟩
      obtain ⟨i,hi,g|g⟩ := b.all u lo up
      · exact Or.inl ⟨_,hi,g⟩
      · exact Or.inr ⟨_,hi,g⟩
    refine pairwise_append.mpr ⟨ndx,ndy,?_⟩
    intro i hi j hj
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hi
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hj
    have h := mem_range.mp hr
    have g := mem_range.mp hs
    by_cases eq : r = s
    · subst s; exact (b.valid _ h).2.2.2.2.1
    by_cases lt : r < s
    · exact (b.sep r s lt g).2.1
    exact Ne.symm (b.sep s r (by omega) h).2.2.1
  have dom (h) : leCount d h ≤ leCount (I.map x) h := by
    rw [← de]
    exact mapCount (fun i hi => Nat.le_trans (b.valid i (mem_range.mp hi)).2.2.2.2.2.1)
  have pr : Profile d (I.map x) := by
    refine ⟨ndx,by simp [I],?_,dom,?_⟩
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      have := b.valid i (mem_range.mp hi); omega
    intro h up miss
    apply Nat.le_antisymm _ (dom h)
    rw [← de]
    apply mapCount
    intro i hi lt
    change deadline d i ≤ h
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨j,hj,he⟩ := k i (mem_range.mp hi) _ (by omega) gt up
    exact miss (mem_map.mpr ⟨j,mem_range.mpr hj,he⟩)
  have xp := pr.unique a
  have yt := cancel xp (xy.trans part.symm)
  refine ⟨I.map (fun i => (x i,e i)),?_,?_,?_,?_⟩
  · simpa only [map_map,Function.comp_def] using xp
  · simp only [map_map,Function.comp_def,de,Perm.refl]
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    exact (b.valid i (mem_range.mp hi)).2.2.2.2.2.1
  intro h
  rw [← le_perm yt,map_map]
  exact mapCount (fun i hi => Nat.le_trans (b.valid i (mem_range.mp hi)).2.2.2.2.2.2)

example : Match [3,3,3] [1,2,3] [4,5,6] := by
  have profile : Profile [3,3,3] [1,2,3] := by
    constructor
    · decide
    · rfl
    · simp
    · intro h; simp only [le_cons]; (repeat' split) <;> omega
    · intro h hi hm
      simp at hm
      simp only [le_cons]; (repeat' split) <;> omega
  exact (positions profile (t := [4,5,6]) (.refl _)).mp ((smallCorrect true 2).mpr rfl)

#print axioms dominate
#print axioms positions
end Visits
