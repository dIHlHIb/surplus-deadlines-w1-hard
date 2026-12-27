import Std
/- dIHlHIb. Section 2. Indices start at zero. -/
namespace Visits.Menus
-- A numbering and orientation of the links of one perfect matching.
structure Links (α : Type) (H : Nat) where
  row : Fin H → Bool → α
  block : α → Fin H
  side : α → Bool
  left : ∀ h s, block (row h s) = h
  right : ∀ h s, side (row h s) = s
  back : ∀ i, row (block i) (side i) = i

variable {α : Type} {H l : Nat}
def word (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d 0 + 2 * word (fun b => d (b+1)) n

private theorem uniform (a : Nat) {a' : Nat} {d : Nat → Nat}
    (h : ∀ b, b < l → a ≤ d b) :
    a*(2^l-1) ≤ word d l ∧
    (word d l < a*(2^l-1) + a' → ∀ b, b < l → d b < a + a') := by
  induction l generalizing d with
  | zero => simp [word]
  | succ n ih =>
    have h0 := h 0 (by omega)
    have ⟨h₁,h₂⟩ := ih (d := fun b => d (b+1)) (fun b hb => h _ (by omega))
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    rw [word,show 2^(n+1)-1 = 1+2*(2^n-1) by rw [Nat.pow_succ]; omega,
      Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a 2]
    constructor
    · omega
    intro hw b hb
    cases b with
    | zero => omega
    | succ b => exact h₂ (by omega) _ (by omega)

private theorem upper (a : Nat) {d : Nat → Nat}
    (h : ∀ b, b < l → d b ≤ a) : word d l ≤ a*(2^l-1) := by
  induction l generalizing d with
  | zero => simp [word]
  | succ n ih =>
    have h0 := h 0 (by omega)
    have h₁ := ih (d := fun b => d (b+1)) (fun b hb => h _ (by omega))
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    rw [word,show 2^(n+1)-1 = 1+2*(2^n-1) by rw [Nat.pow_succ]; omega,
      Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a 2]
    omega

def base (l h : Nat) := 2*2^l*h
def label (l a : Nat) (s : Bool) (z : Nat) :=
  a*(2^l-1) + if s then 2^l-1-z else z

def Perm (H l : Nat) (d : α → Nat) :=
  (∀ i, ∃ h : Fin H, ∃ s : Bool, d i = base l h.val + s.toNat) ∧
  (∀ i j, d i = d j → i = j) ∧
  (∀ h : Fin H, ∀ s : Bool, ∃ i, d i = base l h.val + s.toNat)

def Consistent (L : Links α H) (z : α → Nat) :=
  ∀ h, z (L.row h false) = z (L.row h true)

def Uses (L : Links α H) (z : α → Nat) (l : Nat) (d : α → Nat → Nat) :=
  (∀ b, b < l → Perm H l (fun i => d i b)) ∧
  (∀ i, word (d i) l = label l (base l (L.block i).val) (L.side i) (z i))

private theorem apart {j k : Nat} (lt : j < k) : base l j + 2*2^l ≤ base l k := by
  unfold base
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

private theorem pairSum {a : Nat} {x y : Nat → Nat}
    (h : ∀ b, b < l → x b + y b = 2*a+1) :
    word x l + word y l = 2*(a*(2^l-1))+(2^l-1) := by
  induction l generalizing x y with
  | zero => simp [word]
  | succ n ih =>
    have h0 := h 0 (by omega)
    have h₁ := ih (x := fun b => x (b+1)) (y := fun b => y (b+1))
      (fun b hb => h _ (by omega))
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    rw [word,word,show 2^(n+1)-1 = 1+2*(2^n-1) by rw [Nat.pow_succ]; omega,
      Nat.mul_add a,Nat.mul_one,Nat.mul_left_comm a 2]
    omega

theorem decode {L : Links α H} {z : α → Nat} {d : α → Nat → Nat}
    (small : ∀ i, z i < 2^l) (u : Uses L z l d) : Consistent L z := by
  have hp : 0 < 2^l := Nat.pow_pos (by decide)
  have force (j : Nat) (hj : j < H) (b : Nat) (hb : b < l) :
      let x := d (L.row ⟨j,hj⟩ false) b
      let y := d (L.row ⟨j,hj⟩ true) b
      (x = base l j ∧ y = base l j + 1) ∨ (y = base l j ∧ x = base l j + 1) := by
    induction j using Nat.strongRecOn generalizing b with
    | ind j ih =>
      have bounds (s : Bool) :
          let x := d (L.row ⟨j,hj⟩ s) b
          base l j ≤ x ∧ x ≤ base l j + 1 := by
        let i := L.row ⟨j,hj⟩ s
        have low (t) (ht : t < l) : base l j ≤ d i t := by
          obtain ⟨k,r,hr⟩ := (u.1 t ht).1 i
          dsimp only at hr
          by_cases h : k.val < j
          · have ch := ih _ h k.isLt t ht
            simp only [Fin.eta] at ch
            have he : i = L.row k false ∨ i = L.row k true := by
              have inj := (u.1 t ht).2.1
              cases r <;> simp at hr <;>
                rcases ch with ch|ch <;> first
                | exact Or.inl (inj _ _ (by dsimp; omega))
                | exact Or.inr (inj _ _ (by dsimp; omega))
            have : (L.block i).val = j := by simp [i,L.left]
            rcases he with h'|h' <;> rw [h',L.left] at this <;> omega
          rw [hr]
          exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt h)) (Nat.le_add_right ..)
        have wh := u.2 i
        have si := small i
        have id : L.block i = ⟨j,hj⟩ := L.left _ _
        simp only [id,label] at wh
        have high := (uniform (a' := 2^l) _ low).2 (by split at wh <;> omega) b hb
        obtain ⟨k,r,hr⟩ := (u.1 b hb).1 i
        have sr : r.toNat ≤ 1 := by cases r <;> decide
        change d i b = _ at hr
        refine ⟨low b hb,?_⟩
        change d i b ≤ _
        by_cases h : j < k.val
        · have := apart (l := l) h; omega
        have : base l k.val ≤ base l j := Nat.mul_le_mul_left _ (by omega)
        omega
      have hf := bounds false
      have ht := bounds true
      have ne : d (L.row ⟨j,hj⟩ false) b ≠ d (L.row ⟨j,hj⟩ true) b := by
        intro eq
        have := congrArg L.side ((u.1 b hb).2.1 _ _ eq)
        simp [L.right] at this
      dsimp at *
      omega
  intro k
  have h := pairSum (l := l) (x := d (L.row k false)) (y := d (L.row k true))
    (a := base l k.val) (fun b hb => by have := force _ k.isLt b hb; simp only [Fin.eta] at this; omega)
  rw [u.2,u.2] at h
  simp only [L.left,L.right,label,Bool.false_eq_true,↓reduceIte] at h
  have := small (L.row k true)
  omega

private theorem encodeBits (a z : Nat) (h : z < 2^l) :
    ∃ f : Nat → Bool, word (fun b => a + (f b).toNat) l = a*(2^l-1)+z := by
  induction l generalizing z with
  | zero => exact ⟨fun _ => false,by simp at h; simp [h,word]⟩
  | succ l ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨f,hf⟩ := ih (z/2) (by omega)
    refine ⟨fun | 0 => decide (z%2 = 1) | b+1 => f b, ?_⟩
    have hp : 0 < 2^l := Nat.pow_pos (by decide)
    rw [word,show 2^(l+1)-1 = 1+2*(2^l-1) by rw [Nat.pow_succ]; omega,
      Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a 2]
    change a + (decide (z%2 = 1)).toNat + 2*word (fun b => a + (f b).toNat) l = _
    rw [hf]
    by_cases e : z%2 = 1 <;> simp [e] <;> omega

theorem encode {L : Links α H} {z : α → Nat} (small : ∀ i, z i < 2^l)
    (c : Consistent L z) : ∃ d, Uses L z l d := by
  let f (k : Fin H) := Classical.choose (encodeBits (base l k.val) _ (small (L.row k false)))
  let bit (i : α) (b : Nat) := xor (f (L.block i) b) (L.side i)
  let d (i : α) (b : Nat) := base l (L.block i).val + (bit i b).toNat
  have val (k : Fin H) (s b) :
      d (L.row k s) b = base l k.val + (xor (f k b) s).toNat := by
    simp [d,bit,L.left,L.right]
  refine ⟨d,fun b _ => ⟨fun i => ⟨_,bit i b,rfl⟩,?_,?_⟩,?_⟩
  · intro i j eq
    have hp : 0 < 2^l := Nat.pow_pos (by decide)
    have hi : (bit i b).toNat ≤ 1 := by cases bit i b <;> decide
    have hj : (bit j b).toNat ≤ 1 := by cases bit j b <;> decide
    change base l (L.block i).val + (bit i b).toNat =
      base l (L.block j).val + (bit j b).toNat at eq
    have e : L.block i = L.block j := by
      apply Fin.ext
      by_cases lt : (L.block i).val < (L.block j).val
      · have := apart (l := l) lt; omega
      by_cases gt : (L.block j).val < (L.block i).val
      · have := apart (l := l) gt; omega
      omega
    have es : L.side i = L.side j := by
      unfold bit at eq
      rw [e] at eq
      generalize L.side i = u at eq ⊢
      generalize L.side j = v at eq ⊢
      generalize f (L.block j) b = w at eq
      cases u <;> cases v <;> cases w <;> simp at eq ⊢
    exact (L.back i).symm.trans (by rw [e,es,L.back])
  · intro k s
    refine ⟨L.row k (xor (f k b) s),?_⟩
    dsimp only
    rw [val]
    cases f k b <;> cases s <;> rfl
  intro i
  rw [← L.back i]
  generalize L.block i = k
  generalize L.side i = s
  have left : word (d (L.row k false)) l = base l k.val*(2^l-1)+z (L.row k false) := by
    rw [show d (L.row k false) = (fun b => base l k.val + (f k b).toNat) by
      funext b; rw [val]; simp]
    exact Classical.choose_spec (encodeBits _ _ (small _))
  cases s
  · simpa [label,L.left,L.right] using left
  simp only [label,L.left,L.right,↓reduceIte]
  have hs := pairSum (a := base l k.val) (l := l)
    (x := d (L.row k false)) (y := d (L.row k true))
    (by intro b _; rw [val,val]; cases f k b <;> simp <;> omega)
  rw [c k] at left
  have := small (L.row k true)
  omega

def R (H l : Nat) := 2*H*(2^l)^2+1
def pack (r : Nat) (f : Fin 3 → Nat) := f 0 + r*(f 1 + r*f 2)

private theorem radix {r x y u v : Nat} (hx : x < r) (hy : y < r)
    (e : x + r*u = y + r*v) : x = y ∧ u = v := by
  by_cases lt : u < v
  · have := Nat.mul_le_mul_left r lt
    rw [Nat.mul_succ] at this; omega
  by_cases gt : v < u
  · have := Nat.mul_le_mul_left r gt
    rw [Nat.mul_succ] at this; omega
  have : u = v := by omega
  subst v; omega

def entry (L : Fin 3 → Links α H) (z : Fin 3 → α → Nat) (l : Nat) (i : α) (c : Fin 3) :=
  label l (base l ((L c).block i).val) ((L c).side i) (z c i)

def ArrayFor (L : Fin 3 → Links α H) (z : Fin 3 → α → Nat) (l : Nat) :=
  ∃ d : Fin 3 → α → Nat → Nat,
    (∀ c b, b < l → Perm H l (fun i => d c i b)) ∧
    ∀ i, pack (R H l) (fun c => word (d c i) l) = pack (R H l) (entry L z l i)

private theorem room (h : Fin H) :
    (base l h.val + 1)*(2^l-1) < R H l := by
  have hp : 0 < 2^l := Nat.pow_pos (by decide)
  have hx := apart (l := l) h.isLt
  unfold R
  rw [Nat.pow_two (2^l),← Nat.mul_assoc, show 2*H*2^l = base l H by unfold base; ac_rfl]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul (by omega) (by omega))

theorem three {L : Fin 3 → Links α H} {z : Fin 3 → α → Nat}
    (small : ∀ c i, z c i < 2^l) :
    ArrayFor L z l ↔ ∀ c, Consistent (L c) (z c) := by
  constructor
  · rintro ⟨d,h,e⟩ c
    apply decode (small c) (d := d c)
    refine ⟨h c,fun i => ?_⟩
    have a (j) : word (d j i) l < R H l := by
      have h0 := ((L j).block i).isLt
      apply Nat.lt_of_le_of_lt (upper (base l (H-1)+1) _) (room ⟨_,by omega⟩)
      intro b hb
      obtain ⟨k,s,hs⟩ := (h j b hb).1 i
      dsimp at hs
      rw [hs]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by cases s <;> decide)
    have f (j) : entry L z l i j < R H l := by
      have he := room (l := l) ((L j).block i)
      rw [Nat.add_mul,Nat.one_mul] at he
      have := small j i
      unfold entry label; split <;> omega
    obtain ⟨e0,e'⟩ := radix (a 0) (f 0) (e i)
    obtain ⟨e1,e2⟩ := radix (a 1) (f 1) e'
    match c with
    | 0 => exact e0
    | 1 => exact e1
    | 2 => exact e2
  · intro h
    let d (c) := Classical.choose (encode (small c) (h c))
    have hd (c) : Uses (L c) (z c) l (d c) := Classical.choose_spec (encode (small c) (h c))
    exact ⟨d,fun c => (hd c).1,fun i => congrArg _ (funext fun c => (hd c).2 i)⟩

-- Matrix rows indexed by (i,j), i ≠ j.
structure Row (k : Nat) where
  i : Fin k
  j : Fin k
  ne : i ≠ j
  deriving DecidableEq

variable {k n : Nat}
def swap (x : Row k) : Row k := ⟨x.j,x.i,Ne.symm x.ne⟩
def Next (x y : Row k) := x.i = y.i ∧ x.j < y.j ∧
  (y.j.val = x.j.val + 1 ∨ (x.j.val+1 = x.i.val ∧ x.i.val+1 = y.j.val))

-- The paper permits any numbering, orientation and dummy completion.
structure Wiring (k : Nat) where
  L : Fin 3 → Links (Row k) (k*(k-1)/2)
  realLink : Fin 3 → Fin (k*(k-1)/2) → Bool
  crossed : ∀ h, (L 0).row h true = swap ((L 0).row h false)
  path : ∀ c h, c ≠ 0 → realLink c h = true →
    ((L c).row h false).i = ((L c).row h true).i
  covers : ∀ x y, Next x y → ∃ c h, c ≠ 0 ∧ realLink c h = true ∧
    (((L c).row h false = x ∧ (L c).row h true = y) ∨
     ((L c).row h false = y ∧ (L c).row h true = x))

def code (n : Nat) (u v : Fin n) := u.val*n+v.val
def proposals (w : Wiring k) (f : Row k → Fin n × Fin n) (c : Fin 3) (x : Row k) :=
  if c = 0 then
    if x.i < x.j then code n (f x).1 (f x).2 else code n (f x).2 (f x).1
  else if w.realLink c ((w.L c).block x) then (f x).1.val else 0

def Clique (k : Nat) (E : Fin n → Fin n → Prop) :=
  ∃ v : Fin k → Fin n, ∀ i j, i ≠ j → E (v i) (v j)

def menus (w : Wiring k) (E : Fin n → Fin n → Prop) :=
  ∃ f : Row k → Fin n × Fin n, (∀ x, E (f x).1 (f x).2) ∧
    ArrayFor w.L (proposals w f) ((n*n).log2+1)



private theorem along {g : Row k → Fin n} (step : ∀ x y, Next x y → g x = g y)
    (x y : Row k) (eq : x.i = y.i) : g x = g y := by
  suffices inc : ∀ a b : Row k, a.i = b.i → a.j.val ≤ b.j.val → g a = g b by
    by_cases h : x.j.val ≤ y.j.val
    · exact inc x y eq h
    exact (inc y x eq.symm (by omega)).symm
  intro a b e h
  induction hb : b.j.val using Nat.strongRecOn generalizing b with
  | ind j ih =>
    have ne := a.ne
    have nb := b.ne
    by_cases ha : a.j.val = j
    · have : a = b := by cases a; cases b; simp_all; omega
      rw [this]
    by_cases next : Next a b
    · exact step a b next
    unfold Next at next
    let p : Row k := ⟨a.i,⟨if j-1 = a.i.val then j-2 else j-1,by split <;> omega⟩,
      by apply Fin.ne_of_val_ne; dsimp; split <;> omega⟩
    have hp : p.j.val < j ∧ a.j.val ≤ p.j.val ∧ Next p b := by
      simp only [Next,p,Fin.lt_def]
      split <;> omega
    exact (ih _ hp.1 p rfl hp.2.1 rfl).trans (step p b hp.2.2)

theorem graph (w : Wiring k) (E : Fin n → Fin n → Prop) (hk : 3 ≤ k)
    (hn : 2 ≤ n) : menus w E ↔ Clique k E := by
  have valid (f : Row k → Fin n × Fin n) (c x) :
      proposals w f c x < 2^((n*n).log2+1) := by
    apply Nat.lt_trans _ Nat.lt_log2_self
    have h (a b : Fin n) : code n a b < n*n := by
      have := Nat.mul_le_mul_right n a.isLt
      rw [Nat.succ_mul] at this; unfold code; omega
    have hh := Nat.le_mul_of_pos_left n (by omega : 0 < n)
    unfold proposals
    split
    · split <;> apply h
    · split <;> omega
  constructor
  · rintro ⟨f,edge,ar⟩
    have hc := (three (valid f)).mp ar
    have step (x y) (hn : Next x y) : (f x).1 = (f y).1 := by
      obtain ⟨c,h,nz,live,p⟩ := w.covers x y hn
      have e := hc c h
      simp [proposals,nz,(w.L c).left,live] at e
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> apply Fin.ext <;> omega
    have rev (x) : (f x).2 = (f (swap x)).1 := by
      have c := hc 0
      have he : proposals w f 0 x = proposals w f 0 (swap x) := by
        rw [← (w.L 0).back x]
        generalize (w.L 0).block x = h
        have eq := c h
        rw [w.crossed] at eq
        cases (w.L 0).side x
        · exact eq
        rw [w.crossed]; exact eq.symm
      have inj (a b d e : Fin n) (eq : code n a b = code n d e) : a = d ∧ b = e := by
        unfold code at eq
        rw [Nat.add_comm,Nat.add_comm (d.val*n),Nat.mul_comm a.val,Nat.mul_comm d.val] at eq
        have hh := radix b.isLt e.isLt eq
        exact ⟨Fin.ext hh.2,Fin.ext hh.1⟩
      have ne := x.ne
      by_cases lt : x.i < x.j
      · simp only [proposals,↓reduceIte,lt,show ¬ (swap x).i < (swap x).j by
          change ¬ x.j < x.i; omega] at he
        exact (inj _ _ _ _ he).2
      · simp only [proposals,↓reduceIte,lt,show (swap x).i < (swap x).j by
          change x.j < x.i; omega] at he
        exact (inj _ _ _ _ he).1
    let row (i : Fin k) : Row k :=
      ⟨i,⟨if i.val = 0 then 1 else 0,by split <;> omega⟩,
        by apply Fin.ne_of_val_ne; dsimp; split <;> omega⟩
    refine ⟨fun i => (f (row i)).1,fun i j ne => ?_⟩
    let x : Row k := ⟨i,j,ne⟩
    have he := edge x
    rw [rev x,along (g := fun y => (f y).1) step x (row i) rfl,
      along (g := fun y => (f y).1) step (swap x) (row j) rfl] at he
    exact he
  · rintro ⟨v,hv⟩
    let f (x : Row k) := (v x.i,v x.j)
    refine ⟨f,fun x => hv _ _ x.ne,(three (valid f)).mpr ?_⟩
    intro c h
    by_cases e : c = 0
    · subst c
      rw [w.crossed]
      generalize (w.L 0).row h false = x
      have := x.ne
      simp [proposals,swap,f]
      split <;> split <;> first | rfl | omega
    simp only [proposals,e,↓reduceIte,(w.L c).left,f]
    split
    next hh => rw [w.path _ _ e hh]
    next => rfl


namespace Triangle

def numbered (cross : Bool) : Links (Row 3) 3 where
  row h s :=
    if cross && s then ⟨⟨(h.val+1)%3,by omega⟩,h,by apply Fin.ne_of_val_ne; dsimp; omega⟩
    else ⟨h,⟨(h.val + if s then 2 else 1)%3,by omega⟩,
        by apply Fin.ne_of_val_ne; dsimp; split <;> omega⟩
  block x := if cross && decide (x.j.val ≠ (x.i.val+1)%3) then x.j else x.i
  side x := decide (x.j.val ≠ (x.i.val+1)%3)
  left := by revert cross; decide
  right := by revert cross; decide
  back := by
    rintro ⟨i,j,h⟩
    revert cross i j h; decide

def triangle : Wiring 3 where
  L c := numbered (decide (c = 0))
  realLink c _ := decide (c ≠ 2)
  crossed := by decide
  path := by decide
  covers := by
    rintro ⟨i,j,h⟩ ⟨p,q,e⟩
    intro hn
    have same := hn.1
    change i = p at same
    subst p
    refine ⟨1,i,by decide,by decide,?_⟩
    revert i j h q e hn
    unfold Next
    decide

example : menus triangle (fun i j : Fin 3 => i ≠ j) :=
  (graph _ _ (by decide) (by decide)).mpr ⟨id,fun _ _ ne => ne⟩
example : ¬ menus triangle (fun _ _ : Fin 2 => False) := by
  rw [graph _ _ (by decide) (by decide)]
  rintro ⟨v,h⟩
  exact h 0 1 (by decide)
example : word (fun b => if b%2 = 0 then 33 else 32) 4 = 485 := by decide
end Triangle
#print axioms decode
#print axioms encode
#print axioms three
#print axioms graph
end Visits.Menus
