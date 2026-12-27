import Matching
/- dIHlHIb. Equal prefix counts force internal matching. -/
namespace Visits
open List
variable {α β : Type}

theorem splitMap {l : List α} {f : α → β} {a b} (e : (l.map f).Perm (a++b)) :
    ∃ x y : List α, (x++y).Perm l ∧ (x.map f).Perm a ∧ (y.map f).Perm b := by
  obtain ⟨w,h,g⟩ := reorder e
  refine ⟨w.take a.length,w.drop a.length,by rw [take_append_drop]; exact h,?_,?_⟩
  · rw [map_take,g,take_left]
  · rw [map_drop,g,drop_left]

theorem permFilt {a b l : List Nat} {c : Nat}
    (e : l.Perm (a++b)) (lo : ∀ i ∈ a, i ≤ c) (hi : ∀ i ∈ b, c < i) :
    (l.filter (· ≤ c)).Perm a := by
  have h := e.filter (fun i => decide (i ≤ c))
  rw [filter_append,(filter_eq_self (l := a)).mpr (by simpa using lo),
    (filter_eq_nil_iff (l := b)).mpr (by simpa using hi),append_nil] at h
  exact h

theorem le_bound (l : List Nat) (h) : leCount l h ≤ l.length := length_filter_le ..

theorem splitBlock {d p t D P T : List Nat} (c : Nat)
    (lp : p.length = d.length) (lt : t.length = d.length)
    (pl : ∀ x ∈ p, x ≤ c) (ph : ∀ x ∈ P, c < x)
    (dl : ∀ x ∈ d, x ≤ c) (_dh : ∀ x ∈ D, c < x)
    (tl : ∀ x ∈ t, x ≤ 2*c) (th : ∀ x ∈ T, 2*c < x) :
    Match (d++D) (p++P) (t++T) ↔ Match d p t ∧ Match D P T := by
  constructor
  · rintro ⟨l,a⟩
    obtain ⟨x,y,perm,xe,ye⟩ := splitMap a.ends
    have xl (u) (hu : u ∈ x) : u.2 ≤ c := dl _ (xe.mem_iff.mp (mem_map_of_mem hu))
    have xu (u) (hu : u ∈ x) := a.up u (perm.mem_iff.mp (mem_append_left _ hu))
    have yu (u) (hu : u ∈ y) := a.up u (perm.mem_iff.mp (mem_append_right _ hu))
    have xp' (v) (hv : v ∈ x.map Prod.fst) : v ≤ c := by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv; exact Nat.le_trans (xu i hi) (xl i hi)
    have pq := (perm.map Prod.fst).trans a.starts
    rw [map_append] at pq
    have xp := permFilt pq pl ph
    have len := xe.length_eq
    rw [length_map] at len
    rw [filter_append,filter_eq_self.mpr (by simpa using xp')] at xp
    have nil : (y.map Prod.fst).filter (· ≤ c) = [] := by
      have := xp.length_eq; rw [length_append,length_map] at this
      exact length_eq_zero_iff.mp (by omega)
    rw [nil,append_nil] at xp
    have yp := cancel xp pq
    have xc (z) (hz : z ∈ x.map cap) : z ≤ 2*c := by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      have := xu i hi; have := xl i hi; unfold cap; omega
    have yc (z) (hz : z ∈ y.map cap) : 2*c < z := by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      have := ph _ (yp.mem_iff.mp (mem_map_of_mem hi))
      have := yu i hi; unfold cap; omega
    have test (h) := a.cover h
    simp only [← le_perm (perm.map cap),map_append,le_append] at test
    refine ⟨⟨x,xp,xe,xu,?_⟩,⟨y,yp,ye,yu,?_⟩⟩
    · intro h
      have e := test h
      by_cases sm : h ≤ 2*c
      · rw [noneBefore (l := T) (by intro i hi; have := th i hi; omega)] at e; omega
      rw [full (l := t) (by intro i hi; have := tl i hi; omega)]
      have := le_bound (x.map cap) h; rw [length_map] at this; omega
    intro h
    by_cases sm : h ≤ 2*c
    · rw [noneBefore (by intro i hi; have := yc i hi; omega)]; omega
    have e := test h
    rw [full (l := x.map cap) (by intro i hi; have := xc i hi; omega),length_map] at e
    have := le_bound t h; omega
  rintro ⟨⟨x,g⟩,⟨y,h⟩⟩
  refine ⟨x++y,by rw [map_append]; exact g.starts.append h.starts,
    by rw [map_append]; exact g.ends.append h.ends,?_,?_⟩
  · intro i hi; exact (mem_append.mp hi).elim (g.up i) (h.up i)
  intro z
  rw [map_append,le_append,le_append]
  exact Nat.add_le_add (g.cover _) (h.cover _)

def shift (c : Nat) (l : List Nat) := l.map (c+·)
@[simp] theorem shiftLen (c l) : (shift c l).length = l.length := by simp [shift]
theorem shiftAt (c h l) : leCount (shift c l) (c+h) = leCount l h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change leCount ((c+x)::shift c l) _ = _
    rw [le_cons,le_cons,ih]; simp

theorem shiftBound {l t} (c : Nat) (e : ∀ h, leCount l h ≤ leCount t h) (h) :
    leCount (shift c l) h ≤ leCount (shift c t) h := by
  by_cases sm : h < c
  · rw [noneBefore (by
      intro i hi; obtain ⟨j,_,rfl⟩ := mem_map.mp hi; omega)]
    omega
  rw [show h = c+(h-c) by omega,shiftAt,shiftAt]; apply e

theorem shiftMatch (c : Nat) (d p t : List Nat) :
    Match (shift c d) (shift c p) (shift (2*c) t) ↔ Match d p t := by
  constructor
  · rintro ⟨l,a⟩
    let f (i : Arc) := (i.1-c,i.2-c)
    have back {z : List Nat} {g : Arc → Nat} (e : (l.map g).Perm (shift c z)) :
        ((l.map g).map (·-c)).Perm z := by
      have := e.map (·-c)
      simpa [shift,map_map,Function.comp_def,Nat.add_sub_cancel_left] using this
    have capEq : shift (2*c) ((l.map f).map cap) = l.map cap := by
      simp only [shift,map_map,Function.comp_def]
      apply map_congr_left
      intro i hi
      obtain ⟨x,_,hx⟩ := mem_map.mp (a.starts.mem_iff.mp (mem_map_of_mem hi))
      have := a.up i hi
      simp only [cap,f]; omega
    refine ⟨l.map f,?_,?_,?_,?_⟩
    · simpa [map_map,Function.comp_def,f] using back a.starts
    · simpa [map_map,Function.comp_def,f] using back a.ends
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact Nat.sub_le_sub_right (a.up _ hx) c
    intro h
    have := a.cover (2*c+h)
    rw [← capEq,shiftAt,shiftAt] at this; exact this
  rintro ⟨l,a⟩
  let f (i : Arc) := (c+i.1,c+i.2)
  refine ⟨l.map f,?_,?_,?_,?_⟩
  · simpa [shift,map_map,Function.comp_def,f] using a.starts.map (c+·)
  · simpa [shift,map_map,Function.comp_def,f] using a.ends.map (c+·)
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    exact Nat.add_le_add_left (a.up _ hx) c
  have capEq : (l.map f).map cap = shift (2*c) (l.map cap) := by
    simp only [shift,map_map,Function.comp_def]
    exact map_congr_left (by intro i _; simp only [cap,f]; omega)
  rw [capEq]
  exact shiftBound _ a.cover

theorem reflPad (p t : List Nat) (h : ∀ z, leCount (p.map (fun x => 2*x)) z ≤ leCount t z) :
    Match p p t := by
  refine ⟨p.map (fun i => (i,i)),by simp [Function.comp_def],by simp [Function.comp_def],?_,?_⟩
  · intro i hi; obtain ⟨j,_,rfl⟩ := mem_map.mp hi; exact Nat.le_refl _
  simpa [map_map,Function.comp_def,cap,Nat.two_mul] using h

theorem subCount {l r : List Nat} (nd : l.Nodup) (sub : ∀ x ∈ l, x ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨no,h⟩ := nodup_cons.mp nd
    have p := perm_cons_erase (sub a (by simp))
    rw [p.length_eq,length_cons,length_cons]
    apply Nat.succ_le_succ
    apply ih h
    intro x hx
    have ne : x ≠ a := fun e => no (e ▸ hx)
    exact (mem_erase_of_ne ne).mpr (sub x (by simp [hx]))

theorem slotCount (n h : Nat) : leCount (slots n) h = min n h := by
  unfold leCount
  have e : ((slots n).filter (· ≤ h)).Perm (slots (min n h)) := by
    apply permND (Pairwise.filter _ (slotsND _)) (slotsND _)
    intro x; simp; omega
  rw [e.length_eq,slotLen]

theorem highPad {p : List Nat} (b : Nat) (nd : p.Nodup) (lo : ∀ x ∈ p, b < x) :
    Match p p (shift (2*b) (slots p.length)) := by
  apply reflPad
  intro z
  by_cases lt : z < 2*b
  · rw [noneBefore (by
      intro x hx; obtain ⟨i,hi,rfl⟩ := mem_map.mp hx; have := lo _ hi; omega)]
    omega
  rw [show z = 2*b+(z-2*b) by omega,shiftAt,slotCount]
  apply Nat.le_min.mpr
  constructor
  · exact Nat.le_trans (le_bound ..) (by simp)
  apply Nat.le_trans _ (Nat.le_of_eq (slotLen (z-2*b)))
  let l := (p.map (fun x => 2*x)).filter (fun x => decide (x ≤ 2*b+(z-2*b)))
  have bd (i) (hi : i ∈ l) : 2*b < i ∧ i ≤ 2*b+(z-2*b) := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact ⟨by have := lo _ hj; omega,of_decide_eq_true e⟩
  change l.length ≤ _
  rw [← show (l.map (fun x => x-2*b)).length = l.length from length_map _]
  apply subCount
  · exact mapND (Pairwise.filter _ (mapND nd (f := fun x => 2*x)
      (by intro i _ j _ eq; change 2*i = 2*j at eq; omega))) (by
        intro i hi j hj eq; have := bd i hi; have := bd j hj; omega)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  have := bd i hi
  rw [mem_slots]; omega

theorem lowPad (n : Nat) : Match (series n (fun i => 2*i+1)) (series n (fun i => 2*i+1))
    (series n (fun i => 2*i+2)) := by
  apply reflPad
  intro h
  unfold series; rw [map_map]
  apply mapCount
  intro i _ e
  simp only [Function.comp_apply] at e; omega

theorem Match.permute {d p t d' p' t' : List Nat}
    (md : d.Perm d') (mp : p.Perm p') (mt : t.Perm t') :
    Match d p t ↔ Match d' p' t' := by
  constructor
  · rintro ⟨l,h⟩
    exact ⟨l,h.starts.trans mp,h.ends.trans md,h.up,fun i =>
      by rw [← le_perm mt]; exact h.cover i⟩
  rintro ⟨l,h⟩
  exact ⟨l,h.starts.trans mp.symm,h.ends.trans md.symm,h.up,fun i =>
    by rw [le_perm mt]; exact h.cover i⟩

example : Match [1,3,5] [1,3,5] [2,4,6] := lowPad 3
example : Match [11,14,16] [11,14,16] [21,22,23] :=
  highPad (p := [11,14,16]) 10 (by decide) (by simp)
#print axioms splitBlock
#print axioms shiftMatch
end Visits
