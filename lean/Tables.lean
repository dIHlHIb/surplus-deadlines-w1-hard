import Menus
/- dIHlHIb. Constructing the three link tables in Section 2. -/
namespace Visits.Menus
variable {k n : Nat}

-- Lexicographic order. Slot z skips the diagonal in row i.
def off (i : Fin k) (z : Fin (k-1)) : Row k :=
  ⟨i, ⟨if z.val < i.val then z.val else z.val+1, by split <;> omega⟩,
    by apply Fin.ne_of_val_ne; dsimp; split <;> omega⟩
def col (x : Row k) : Fin (k-1) :=
  ⟨if x.j < x.i then x.j.val else x.j.val-1, by have := x.ne; split <;> omega⟩

@[simp] theorem col_off (i : Fin k) (z : Fin (k-1)) : col (off i z) = z := by
  apply Fin.ext; simp only [col,off,Fin.lt_def]; (repeat' split) <;> omega

@[simp] theorem off_col (x : Row k) : off x.i (col x) = x := by
  cases x with
  | mk i j h =>
    simp only [col,off,Row.mk.injEq,Fin.ext_iff,Fin.lt_def]
    simp only [true_and]; (repeat' split) <;> omega

theorem evenRows (k : Nat) : k*(k-1) = 2*(k*(k-1)/2) := by
  have := Nat.mul_mod k (k-1) 2
  have h : k%2 = 0 ∨ (k-1)%2 = 0 := by omega
  rcases h with e|e <;> simp [e] at this <;> omega

def rows (k : Nat) := (List.ofFn (fun i : Fin k => i)).flatMap
  (fun i => List.ofFn (off i))

theorem rows_spec (k : Nat) : (rows k).length = k*(k-1) ∧
    (rows k).Nodup ∧ ∀ x, x ∈ rows k := by
  unfold rows
  refine ⟨?_,?_,?_⟩
  · simp only [List.length_flatMap,List.length_ofFn]
    rw [show (fun _ : Fin k => k-1) = Function.const (Fin k) (k-1) from rfl,
      List.map_const,List.length_ofFn,List.sum_replicate_nat]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb lt
      simp only [List.getElem_ofFn]
      intro eq
      have := congrArg col eq
      simp at this; omega
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb lt x hx y hy
    obtain ⟨z,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨w,rfl⟩ := List.mem_ofFn.mp hy
    intro eq
    have := congrArg Row.i eq
    simp [off] at this; omega
  · intro x
    exact List.mem_flatMap.mpr ⟨x.i,List.mem_ofFn.mpr ⟨x.i,rfl⟩,
      List.mem_ofFn.mpr ⟨col x,off_col x⟩⟩

-- The specified (directed) pairs in each matching, before completion.
def link (c : Fin 3) (x y : Row k) : Prop :=
  if c = 0 then x.i < x.j ∧ y = swap x
  else Next x y ∧ (col x).val % 2 + 1 = c.val

theorem col_next {x y : Row k} (a : Next x y) : (col y).val = (col x).val+1 := by
  have := x.ne
  have := y.ne
  unfold Next at a
  unfold col
  dsimp
  (repeat' split) <;> omega

private theorem rowEq {x y : Row k} (a : x.i = y.i) (b : col x = col y) : x = y :=
  (off_col x).symm.trans (by rw [a,b,off_col])

theorem disjoint {c : Fin 3} {x y u v : Row k} (a : link c x y) (b : link c u v) :
    x ≠ y ∧ x ≠ v ∧ y ≠ u ∧ (x = u ∨ y = v → x = u ∧ y = v) := by
  unfold link at *
  split at a <;> rename_i h <;> simp only [h,↓reduceIte] at b
  · obtain ⟨e,rfl⟩ := a
    obtain ⟨f,rfl⟩ := b
    refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_,?_⟩
    · have := congrArg Row.i eq; simp [swap] at this; omega
    · have := congrArg Row.i eq; have := congrArg Row.j eq
      simp [swap] at *; omega
    · have := congrArg Row.i eq; have := congrArg Row.j eq
      simp [swap] at *; omega
    rintro (eq|eq)
    · exact ⟨eq, congrArg swap eq⟩
    exact ⟨congrArg swap eq,eq⟩
  have p := col_next a.1
  have q := col_next b.1
  have e := a.2
  have f := b.2
  refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_,?_⟩
  · subst y; omega
  · subst v; omega
  · subst u; omega
  have := a.1.1
  have := b.1.1
  rintro (eq|eq)
  · subst u; exact ⟨rfl,rowEq (by omega) (Fin.ext (by omega))⟩
  · subst v; exact ⟨rowEq (by omega) (Fin.ext (by omega)),rfl⟩

/-- Put real links first. Each recursive call removes both ends.
    Once none remain, pair consecutive unused rows. -/
private theorem fill (c : Fin 3) (d : Nat) (l : List (Row k)) (len : l.length = 2*d)
    (nd : l.Nodup) :
    ∃ r : Fin d → Bool → Row k,
      (∀ x, x ∈ l ↔ ∃ i s, r i s = x) ∧
      (∀ i s j t, r i s = r j t → i = j ∧ s = t) ∧
      ∀ x ∈ l, ∀ y ∈ l, link c x y → ∃ i, r i false = x ∧ r i true = y := by
  induction d generalizing l with
  | zero =>
    simp at len
    subst l
    exact ⟨fun i => Fin.elim0 i,by simp; intros x i; exact Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
  | succ d ih =>
    have pick : ∃ a b rest, l.Perm (a::b::rest) ∧
        (link c a b ∨ ∀ x ∈ l, ∀ y ∈ l, ¬link c x y) := by
      by_cases any : ∃ x ∈ l, ∃ y ∈ l, link c x y
      · obtain ⟨a,ha,b,hb,e⟩ := any
        have p := List.perm_cons_erase ha
        have q := List.perm_cons_erase ((List.mem_erase_of_ne
          (Ne.symm (disjoint e e).1)).mpr hb)
        exact ⟨a,b,_,p.trans (q.cons _),Or.inl e⟩
      simp only [not_exists,not_and] at any
      match l with
      | [] | [_] => simp at len; omega
      | a::b::rest => exact ⟨a,b,rest,.refl _,Or.inr any⟩
    obtain ⟨a,b,rest,p,h⟩ := pick
    have nr := p.nodup nd
    have lr := p.length_eq
    simp only [List.length_cons] at lr
    simp only [List.nodup_cons,List.mem_cons,not_or] at nr
    obtain ⟨r,mem,inj,cov⟩ := ih rest (by omega) nr.2.2
    let f : Fin (d+1) → Bool → Row k := Fin.cases (fun s => if s then b else a) r
    have z (s) : f 0 s = if s then b else a := rfl
    have su (i : Fin d) (s) : f i.succ s = r i s := rfl
    have ins (i s) := (mem (r i s)).mpr ⟨i,s,rfl⟩
    refine ⟨f,?_,?_,?_⟩
    · intro x
      rw [p.mem_iff,List.mem_cons,List.mem_cons,mem]
      constructor
      · rintro (rfl|rfl|⟨i,s,rfl⟩)
        · exact ⟨0,false,rfl⟩
        · exact ⟨0,true,rfl⟩
        · exact ⟨i.succ,s,rfl⟩
      rintro ⟨i,s,rfl⟩
      cases i using Fin.cases with
      | zero => cases s <;> simp [z]
      | succ i => exact Or.inr (Or.inr ⟨i,s,rfl⟩)
    · intro i s j t eq
      have diff (u : Bool) (i w) : f 0 u ≠ f (Fin.succ i) w := by
        intro e
        have m := ins i w
        rw [← su,← e,z] at m
        split at m <;> simp_all only [not_true_eq_false, and_false, false_and]
      cases i using Fin.cases <;> cases j using Fin.cases
      · cases s <;> cases t <;> simp [z,nr.1.1,Ne.symm nr.1.1] at eq ⊢
      · exact False.elim (diff _ _ _ eq)
      · exact False.elim (diff _ _ _ eq.symm)
      · have e := inj _ _ _ _ eq; exact ⟨congrArg Fin.succ e.1,e.2⟩
    intro x hx y hy e
    have g := h.resolve_right (fun no => no x hx y hy e)
    obtain ⟨_,xne,yne,same⟩ := disjoint e g
    rw [p.mem_iff,List.mem_cons,List.mem_cons] at hx hy
    by_cases eq : x = a ∨ y = b
    · obtain ⟨rfl,rfl⟩ := same eq; exact ⟨0,rfl,rfl⟩
    obtain ⟨i,hi⟩ := cov x ((hx.resolve_left (fun h => eq (.inl h))).resolve_left xne) y
      ((hy.resolve_left yne).resolve_left (fun h => eq (.inr h))) e
    exact ⟨i.succ,hi⟩

private theorem table (k : Nat) (c : Fin 3) :
    ∃ L : Links (Row k) (k*(k-1)/2), ∀ x y, link c x y →
      ∃ i, L.row i false = x ∧ L.row i true = y := by
  obtain ⟨len,nd,all⟩ := rows_spec k
  obtain ⟨r,mem,inj,cov⟩ := fill c _ _ (len.trans (evenRows k)) nd
  have back (x) := (mem x).mp (all x)
  let b x := Classical.choose (back x)
  let s x := Classical.choose (Classical.choose_spec (back x))
  have h (x) : r (b x) (s x) = x := Classical.choose_spec (Classical.choose_spec (back x))
  exact ⟨⟨r,b,s,fun _ _ => (inj _ _ _ _ (h _)).1,fun _ _ => (inj _ _ _ _ (h _)).2,h⟩,
    fun x y => cov x (all x) y (all y)⟩

noncomputable def wiring (k : Nat) : Wiring k := by
  classical
  let L c := Classical.choose (table k c)
  have hit (c) (x y : Row k) (h : link c x y) :
      ∃ i, (L c).row i false = x ∧ (L c).row i true = y :=
    Classical.choose_spec (table k c) _ _ h
  refine ⟨L,fun c h => decide (link c ((L c).row h false) ((L c).row h true)),?_,?_,?_⟩
  · intro h
    let x := (L 0).row h false
    have := x.ne
    by_cases lt : x.i < x.j
    · obtain ⟨i,e,f⟩ := hit 0 x (swap x) (by simp [link,lt])
      have hi := congrArg (L 0).block e
      simp [x,Links.left] at hi
      subst i; exact f
    obtain ⟨i,_,e⟩ := hit 0 (swap x) x (by simp [link,swap]; omega)
    have hi := congrArg (L 0).side e
    simp [x,Links.right] at hi
  · intro c h nz real
    have he := of_decide_eq_true real
    simp only [link,nz,↓reduceIte] at he
    exact he.1.1
  intro x y e
  let c : Fin 3 := ⟨(col x).val%2+1,by omega⟩
  have nz : c ≠ 0 := by apply Fin.ne_of_val_ne; simp [c]
  have h : link c x y := by simp [link,nz,e,c] <;> simp [e]
  obtain ⟨i,f,g⟩ := hit c x y h
  exact ⟨c,i,nz,decide_eq_true (by rw [f,g]; exact h),Or.inl ⟨f,g⟩⟩

theorem built (E : Fin n → Fin n → Prop) (hk : 3 ≤ k) (hn : 2 ≤ n) :
    menus (wiring k) E ↔ Clique k E := graph _ _ hk hn

-- A list in the paper is a set of packed integers. Enumerate both
-- orientations of each edge, storing the row's own vertex first.
def value (w : Wiring k) (x : Row k) (p : Fin n × Fin n) :=
  let l := (n*n).log2+1
  pack (R (k*(k-1)/2) l) (entry w.L (proposals w (fun _ => p)) l x)

def menu (w : Wiring k) (E : Fin n → Fin n → Bool) (x : Row k) :=
  ((rows n).filter (fun e => E e.i e.j)).map (fun e => value w x (e.i,e.j))

theorem mem_menu (w : Wiring k) (E : Fin n → Fin n → Bool) (x : Row k)
    (no : ∀ i, E i i = false) (v) :
    v ∈ menu w E x ↔ ∃ p : Fin n × Fin n, E p.1 p.2 = true ∧ value w x p = v := by
  simp only [menu,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨e,⟨_,a⟩,b⟩; exact ⟨(e.i,e.j),a,b⟩
  rintro ⟨⟨i,j⟩,a,b⟩
  have ne : i ≠ j := by intro h; subst i; exact Bool.noConfusion ((no j).symm.trans a)
  exact ⟨⟨i,j,ne⟩,⟨(rows_spec n).2.2 _,a⟩,b⟩

private theorem room' {r a b : Nat} (ha : a < r) (hb : b < r) : a + r*b < r^2 := by
  have := Nat.mul_le_mul_left r hb
  rw [Nat.mul_succ] at this
  rw [Nat.pow_two]; omega

theorem menu_size (w : Wiring k) (E : Fin n → Fin n → Bool) (x : Row k) :
    (menu w E x).length ≤ n*(n-1) ∧
    ∀ v ∈ menu w E x, v < R (k*(k-1)/2) ((n*n).log2+1) ^ 3 := by
  constructor
  · rw [menu,List.length_map,← (rows_spec n).1]
    exact List.length_filter_le ..
  intro v hv
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
  let l := (n*n).log2+1
  let r := R (k*(k-1)/2) l
  let a := entry w.L (proposals w (fun _ => (e.i,e.j))) l x
  have hr (c) : a c < r := by
    let h := (w.L c).block x
    have bound := room (l := l) h
    rw [Nat.add_mul,Nat.one_mul] at bound
    unfold a entry label
    change base l h.val * (2^l-1) + _ < R _ l
    split
    · omega
    have hp : proposals w (fun _ => (e.i,e.j)) c x < 2^l := by
      apply Nat.lt_trans _ Nat.lt_log2_self
      have hcode (i j : Fin n) : code n i j < n*n := by
        have := Nat.mul_le_mul_right n i.isLt
        rw [Nat.succ_mul] at this; unfold code; omega
      have := e.i.isLt
      have := Nat.le_mul_of_pos_left n (by omega : 0 < n)
      unfold proposals; split
      · split <;> apply hcode
      · split <;> omega
    omega
  change a 0 + r * (a 1 + r * a 2) < r^3
  have := Nat.mul_le_mul_left r (room' (hr 1) (hr 2))
  rw [Nat.mul_succ] at this
  rw [Nat.pow_succ,Nat.mul_comm (r^2)]
  have := hr 0; omega

theorem explicit (E : Fin n → Fin n → Bool) (no : ∀ i, E i i = false)
    (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (∃ d : Fin 3 → Row k → Nat → Nat,
      (∀ c b, b < (n*n).log2+1 → Perm (k*(k-1)/2) ((n*n).log2+1) (fun i => d c i b)) ∧
      ∀ x, pack (R (k*(k-1)/2) ((n*n).log2+1))
        (fun c => word (d c x) ((n*n).log2+1)) ∈ menu (wiring k) E x) ↔
    Clique k (fun i j => E i j = true) := by
  rw [← built _ hk hn]
  constructor
  · rintro ⟨d,h,a⟩
    have b (x) := (mem_menu _ _ _ no _).mp (a x)
    let f x := Classical.choose (b x)
    refine ⟨f,fun x => (Classical.choose_spec (b x)).1,d,h,fun x => ?_⟩
    exact (Classical.choose_spec (b x)).2.symm
  rintro ⟨f,h,d,t,a⟩
  exact ⟨d,t,fun x => (mem_menu _ _ _ no _).mpr ⟨f x,h x,(a x).symm⟩⟩

def complete (i j : Fin n) := decide (i ≠ j)
example : menus (wiring 4) (fun i j : Fin 4 => i ≠ j) :=
  (built _ (by decide) (by decide)).2 ⟨id,fun _ _ h => h⟩

example : (menu (wiring 4) (@complete 4) ⟨0,3,by decide⟩).length ≤ 12 :=
  (menu_size ..).1

example : ∃ d : Fin 3 → Row 3 → Nat → Nat,
    (∀ c b, b < 4 → Perm 3 4 (fun i => d c i b)) ∧
    ∀ x, pack 1537 (fun c => word (d c x) 4) ∈ menu (wiring 3) (@complete 3) x := by
  have l : (3*3 : Nat).log2+1 = 4 := by
    have a := (Nat.log2_lt (by decide : 3*3 ≠ 0) (k := 4)).mpr (by decide)
    have b := (Nat.log2_lt (by decide : 3*3 ≠ 0) (k := 3)).mp
    have : ¬ 3*3 < 2^3 := by decide
    omega
  have h := (explicit (k := 3) (@complete 3) (by decide) (by decide) (by decide)).2 ⟨id,fun _ _ h => decide_eq_true h⟩
  rw [l] at h; exact h

#print axioms wiring
#print axioms menu_size
#print axioms explicit
end Visits.Menus
