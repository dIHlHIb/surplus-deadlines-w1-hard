import Paths
/- dIHlHIb. The linear order of the columns and rows used by the routing. -/
namespace Visits
open List

def totalTo (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum
@[simp] theorem sumZero (f) : totalTo 0 f = 0 := rfl
theorem sumConcat (l r : List Nat) : (l++r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]
theorem sumMore (n f) : totalTo (n+1) f = totalTo n f + f n := by
  simp [totalTo,range_succ,sumConcat]
theorem sumEq {n} {f g : Nat → Nat} (e : ∀ i, i < n → f i = g i) :
    totalTo n f = totalTo n g :=
  congrArg List.sum (map_congr_left (fun i hi => e i (mem_range.mp hi)))

theorem sumAdd (n) (f g : Nat → Nat) :
    totalTo n (fun i => f i + g i) = totalTo n f + totalTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumMore,sumMore n f,sumMore n g,ih]; omega

theorem sumMul (n c) (f : Nat → Nat) :
    totalTo n (fun i => c*f i) = c*totalTo n f := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumMore,sumMore n f,ih,Nat.mul_add]

theorem sumSplit (n m f) :
    totalTo (n+m) f = totalTo n f + totalTo m (fun i => f (n+i)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc,sumMore,ih,sumMore m]; omega

theorem wordSum (l f) : Menus.word f l = totalTo l (fun i => 2^i*f i) := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    rw [Menus.word,ih,show l+1 = 1+l by omega,sumSplit,sumMore]
    simp only [sumZero,Nat.zero_add,Nat.pow_zero,Nat.one_mul]
    rw [← sumMul]
    congr 1
    apply sumEq
    intro i _
    rw [Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]

def groupAt (l t : Nat) : Fin 3 := if t < l then 0 else if t < 2*l then 1 else 2
def bitAt (l t : Nat) := if t < l then t else if t < 2*l then t-l else t-2*l
def colAt (l : Nat) (c : Fin 3) (b : Nat) := c.val*l+b

theorem splitIndex {l t : Nat} (h : t < 3*l) :
    bitAt l t < l ∧ colAt l (groupAt l t) (bitAt l t) = t := by
  unfold groupAt bitAt colAt
  (repeat' split) <;> simp <;> omega

theorem combineIndex {l b : Nat} (h : b < l) (c : Fin 3) :
    colAt l c b < 3*l ∧ groupAt l (colAt l c b) = c ∧ bitAt l (colAt l c b) = b := by
  match c with
  | 0 | 1 | 2 =>
    simp [groupAt,bitAt,colAt]
    (repeat' split) <;> first | decide | omega

theorem unpackSum (l r) (f : Nat → Nat) :
    totalTo (3*l) (fun t => weightAt l r t * f t) =
      Menus.pack r (fun c => Menus.word (fun b => f (colAt l c b)) l) := by
  let w (c) := totalTo l (fun b => 2^b*f (colAt l c b))
  have g (c : Fin 3) :
      totalTo l (fun b => weightAt l r (colAt l c b) * f (colAt l c b)) =
      r^c.val * w c := by
    unfold w
    rw [← sumMul]
    apply sumEq
    intro b hb
    rw [← Nat.mul_assoc]
    congr 1
    match c with
    | 0 | 1 | 2 =>
      simp only [weightAt,colAt,Fin.isValue]
      simp [Nat.add_sub_cancel_left]
      (repeat' split) <;> first | omega | rfl
  rw [show 3*l=l+(l+l) by omega,sumSplit,sumSplit l l]
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  simp only [colAt,show (0:Fin 3).val = 0 by rfl,show (1:Fin 3).val = 1 by rfl,
    show (2:Fin 3).val = 2 by rfl,Nat.zero_mul,Nat.zero_add,Nat.one_mul,Nat.pow_zero,Nat.pow_one,
    Nat.two_mul,Nat.add_assoc] at g0 g1 g2
  rw [g0,g1,g2]
  unfold w Menus.pack
  simp only [wordSum,Nat.mul_add,← Nat.mul_assoc,Nat.pow_two,Nat.add_assoc]

theorem weightSum (l r : Nat) : totalTo (3*l) (weightAt l r) = totalW (2^l) r := by
  have u (n) : Menus.word (fun _ => 1) n = 2^n-1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have : 0 < 2^n := Nat.pow_pos (by decide)
      rw [Menus.word,ih,Nat.pow_succ]; omega
  have := unpackSum l r (fun _ => 1)
  simp only [Nat.mul_one,Menus.pack,u] at this
  rw [this,totalW]
  simp only [Nat.mul_add,Nat.mul_one,Nat.pow_two,← Nat.mul_assoc]
  ac_rfl

namespace Plan
variable (a : Plan)
def columns (d : Nat → Nat → Nat) :=
  ∀ t, t < a.J → (series a.m (d t)).Perm (series a.m a.digit)
def dot (d : Nat → Nat → Nat) (i : Nat) := totalTo a.J (fun t => a.wt t*d t i)
def ArrayOK (d : Nat → Nat → Nat) :=
  a.columns d ∧ ∀ i, i < a.m → a.allowed i (a.dot d i) = true

theorem digitSmall {d} (p : a.columns d) {t i} (ht : t < a.J) (hi : i < a.m) :
    d t i < a.K := by
  obtain ⟨j,hj,e⟩ := mem_series.mp ((p _ ht).mem_iff.mp (mem_series.mpr ⟨i,hi,rfl⟩))
  rw [← e]; exact (a.digitFacts _ hj).2
end Plan

namespace Menus
variable {k n : Nat}

def enumRow (hk : 3 ≤ k) (i : Nat) : Row k :=
  if h : i < (rows k).length then (rows k)[i] else
    ⟨⟨0,by omega⟩,⟨1,by omega⟩,by apply Fin.ne_of_val_ne; simp⟩

theorem enumInj (hk : 3 ≤ k) (i j : Nat) (hi : i < k*(k-1)) (hj : j < k*(k-1))
    (e : enumRow hk i = enumRow hk j) : i = j := by
  rw [← (rows_spec k).1] at hi hj
  simp only [enumRow,dif_pos hi,dif_pos hj] at e
  have p := pairwise_iff_getElem.mp (rows_spec k).2.1
  by_cases lt : i < j
  · exact False.elim (p i j hi hj lt e)
  by_cases lt' : j < i
  · exact False.elim (p j i hj hi lt' e.symm)
  omega

theorem enumOnto (hk : 3 ≤ k) (x : Row k) :
    ∃ i, i < k*(k-1) ∧ enumRow hk i = x := by
  obtain ⟨i,hi,e⟩ := mem_iff_getElem.mp ((rows_spec k).2.2 x)
  exact ⟨i,by rw [← (rows_spec k).1]; exact hi,by simp [enumRow,hi,e]⟩

theorem columnPerm (hk : 3 ≤ k) (E : Fin n → Fin n → Bool) (d : Row k → Nat) :
    Perm (k*(k-1)/2) ((n*n).log2+1) d ↔
    (series (k*(k-1)) (fun i => d (enumRow hk i))).Perm
      (series (k*(k-1)) (makePlan hk E).digit) := by
  let a := makePlan hk E
  change Perm (a.m/2) _ d ↔ (series a.m _).Perm (series a.m a.digit)
  have rep (i) (hi : i < a.m) :
      ∃ h : Fin (a.m/2), ∃ s : Bool, a.digit i = base ((n*n).log2+1) h.val + s.toNat := by
    refine ⟨⟨i/2,by have := a.even; omega⟩,decide (i%2 = 1),?_⟩
    rw [(a.digitFacts _ hi).1]
    change 2*a.M*(i/2)+_ = 2*a.M*(i/2)+_
    by_cases e : i%2 = 1 <;> simp [e] <;> omega
  have all (h : Fin (a.m/2)) (s : Bool) :
      base ((n*n).log2+1) h.val + s.toNat ∈ series a.m a.digit := by
    have b : s.toNat ≤ 1 := by cases s <;> decide
    have hi : 2*h.val+s.toNat < a.m := by have := a.even; omega
    refine mem_series.mpr ⟨_,hi,?_⟩
    rw [(a.digitFacts _ hi).1,show (2*h.val+s.toNat)/2 = h.val by omega,
      show (2*h.val+s.toNat)%2 = s.toNat by omega]; rfl
  have nd : (series a.m a.digit).Nodup := seriesND a.digitInj
  constructor
  · rintro ⟨legal,inj,use⟩
    apply permND (seriesND (fun i j hi hj h => enumInj hk i j hi hj (inj _ _ h))) nd
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
      obtain ⟨b,s,e⟩ := legal (enumRow hk i)
      rw [e]; exact all _ _
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_series.mp hx
    obtain ⟨h,s,e⟩ := rep i hi
    obtain ⟨x,g⟩ := use h s
    obtain ⟨j,hj,rfl⟩ := enumOnto hk x
    exact mem_series.mpr ⟨_,hj,g.trans e.symm⟩
  intro p
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨j,hj,rfl⟩ := enumOnto hk x
    obtain ⟨i,hi,e⟩ := mem_series.mp (p.mem_iff.mp (mem_series.mpr ⟨j,hj,rfl⟩))
    rw [← e]; apply rep _ hi
  · have q := p.symm.nodup nd
    have ne := pairwise_iff_getElem.mp q
    intro x y e
    obtain ⟨i,hi,rfl⟩ := enumOnto hk x
    obtain ⟨j,hj,rfl⟩ := enumOnto hk y
    change i < a.m at hi
    change j < a.m at hj
    have neq (i j) (hi : i < a.m) (hj : j < a.m) (lt : i < j) :
        d (enumRow hk i) ≠ d (enumRow hk j) := by
      have := ne i j (by simp [hi]) (by simp [hj]) lt
      simpa only [series,getElem_map,getElem_range] using this
    by_cases lt : i < j
    · exact False.elim (neq _ _ hi hj lt e)
    by_cases gt : j < i
    · exact False.elim (neq _ _ hj hi gt e.symm)
    rw [show i=j by omega]
  intro h s
  obtain ⟨i,_,e⟩ := mem_series.mp (p.mem_iff.mpr (all h s))
  exact ⟨_,e⟩

theorem toArray (hk : 3 ≤ k) (hn : 2 ≤ n) (E : Fin n → Fin n → Bool)
    (no : ∀ i, E i i = false) :
    (∃ d, (makePlan hk E).ArrayOK d) ↔ Clique k (fun i j => E i j = true) := by
  rw [← explicit E no hk hn]
  let a := makePlan hk E
  let l := (n*n).log2+1
  let r := R (k*(k-1)/2) l
  have radix : a.R = r := by
    unfold r R; rw [← evenRows]; rfl
  have ar (i) (hi : i < a.m) (v) :
      a.allowed i v = true ↔ v ∈ menu (wiring k) E (enumRow hk i) := by
    have e : i < (rows k).length := by rw [(rows_spec k).1]; exact hi
    change (if h : i < (rows k).length then
      decide (v ∈ menu (wiring k) E (rows k)[i]) else false) = true ↔ _
    simp [e,enumRow]
  have dot (d : Nat → Nat → Nat) (i) :
      a.dot d i = pack r (fun c => word (fun b => d (colAt l c b) i) l) := by
    change totalTo (3*l) (fun t => weightAt l a.R t * d t i) = _
    rw [radix]; exact unpackSum l r (fun t => d t i)
  constructor
  · rintro ⟨d,h,m⟩
    let idx (x) := Classical.choose (enumOnto hk x)
    have left (x) : idx x < a.m ∧ enumRow hk (idx x) = x :=
      Classical.choose_spec (enumOnto hk x)
    let D (c x b) := d (colAt l c b) (idx x)
    refine ⟨D,?_,?_⟩
    · intro c b hb
      apply (columnPerm hk E _).mpr
      have e : series a.m (fun i => D c (enumRow hk i) b) =
          series a.m (d (colAt l c b)) := by
        apply map_congr_left
        intro i hi
        unfold D
        rw [enumInj hk _ i (left _).1 (mem_range.mp hi) (left _).2]
      change (series a.m (fun i => D c (enumRow hk i) b)).Perm _
      rw [e]
      exact h _ (combineIndex hb c).1
    intro x
    have g := (ar _ (left x).1 _).mp (m (idx x) (left x).1)
    rw [(left x).2,dot] at g; exact g
  rintro ⟨D,h,m⟩
  let d (t i) := D (groupAt l t) (enumRow hk i) (bitAt l t)
  refine ⟨d,?_,?_⟩
  · intro t ht
    exact (columnPerm hk E _).mp (h _ _ (splitIndex ht).1)
  intro i hi
  apply (ar _ hi _).mpr
  rw [dot]
  have eq (c : Fin 3) : word (fun b => d (colAt l c b) i) l = word (D c (enumRow hk i)) l := by
    rw [wordSum,wordSum]
    apply sumEq
    intro b hb
    unfold d
    rw [(combineIndex hb c).2.1,(combineIndex hb c).2.2]
  simp only [eq]
  exact m _

example : ∃ d, triPlan.ArrayOK d :=
  (toArray (k := 3) (by decide) (by decide) (@complete 3) (by decide)).mpr
    ⟨id,fun _ _ h => decide_eq_true h⟩
#print axioms toArray
end Menus
end Visits
