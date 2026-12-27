import Std
/- dIHlHIb. Deadline multiset in Sections 1, 3 and 4. -/
namespace Visits

def distinct : List Nat → Nat
  | [] => 0
  | d :: ds => distinct ds + if d ∈ ds then 0 else 1

def surplus (ds : List Nat) := ds.length - distinct ds

private theorem support {l : List Nat} (h : l.Nodup) : distinct l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a',l'⟩ := List.nodup_cons.mp h
    simp [distinct, a', ih l']

private theorem extras {xs l : List Nat} (h : l.Nodup)
    (sub : ∀ x ∈ xs, x ∈ l) : surplus (xs ++ l) = xs.length := by
  have eq : distinct (xs ++ l) = l.length := by
    induction xs with
    | nil => exact support h
    | cons x xs ih =>
      have hx := sub x (by simp)
      simp [distinct, hx, ih (fun y hy => sub y (by simp [hy]))]
  simp [surplus, eq]

def small (yes : Bool) (r : Nat) : List Nat :=
  if yes then List.replicate (r+1) (r+1)
  else if r = 0 then [1,2] else List.replicate (r+1) 1

private theorem copies (d r : Nat) : surplus (List.replicate (r+1) d) = r := by
  rw [show List.replicate (r+1) d = List.replicate r d ++ [d] by
    induction r with
    | zero => rfl
    | succ r ih => exact congrArg (d :: ·) ih]
  rw [extras (by simp) (by simp), List.length_replicate]

theorem smallCount (yes : Bool) (r : Nat) : surplus (small yes r) = r := by
  cases yes
  · by_cases h : r = 0
    · subst r; decide
    simp [small,h,copies]
  · simp [small,copies]

-- J positive. W is the last column weight.
structure Layout where
  m : Nat
  J : Nat
  K : Nat
  R : Nat
  W : Nat
  deriving Repr

namespace Layout
variable (a : Layout)

def D := 2^(a.J+12) * (a.K * a.R^3)
def P := 1000*a.D
def unit := 2^a.J*a.P
def G := 64000000 * (a.unit*a.m)
def gap (t : Nat) := 100^t*a.G
def U : Nat → Nat
  | 0 => 2*a.G
  | t+1 => U t + a.gap (t+1)

-- U and g at the end of generation J
def u := a.U a.J
def g := a.gap a.J
def s := a.u+1010100*a.g+1
def c := a.s+1
def b := a.c+a.s
def born (x : Nat) : Bool :=
  (List.range' 1 a.m).any (fun i =>
    x == 2*a.G-a.G/2 + a.unit*i ||
    x == 2*a.G-a.G/2 + a.unit*(100*a.m+i)) ||
  (2*a.G-2*a.m < x && x ≤ 2*a.G) ||
  (a.u+3*a.g-a.m < x && x ≤ a.u+3*a.g) ||
  (a.u+400*a.g-a.m < x && x ≤ a.u+400*a.g)

def digit (i : Nat) := 2*(a.K/a.m)*(i/2)+i%2
def last (i : Nat) := a.u - 32*a.W *
  (if i < a.m then 4*a.K - 2*a.digit i else a.digit (i-a.m))

def sinks :=
  (List.range (2*a.m)).map a.last ++
  List.replicate a.m (a.u+100*a.g) ++
  List.replicate a.m (a.u+10100*a.g) ++
  List.replicate (2*a.m) a.s

-- target x means that x is one of the prescribed core targets before translation.
def base (target : Nat → Bool) :=
  (List.range' 1 (2*a.b)).filter fun x =>
    if x ≤ a.c then x%2 == 1
    else if x ≤ a.b then !a.born (x-a.c)
    else !(target (x-2*a.c))

def deadlines (target : Nat → Bool) :=
  a.sinks.map (a.c+·) ++ a.base target

private theorem gap_ge (t : Nat) : a.G ≤ a.gap t :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

private theorem room (hm : 0 < a.m) (hd : 0 < a.D) :
    64000000*a.m ≤ a.G ∧ a.D ≤ a.G := by
  have h : a.P ≤ a.unit := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have hp : 0 < a.unit := by unfold P at h; omega
  have h₁ := Nat.le_mul_of_pos_left a.m hp
  have h₂ := Nat.le_mul_of_pos_right a.unit hm
  unfold G
  unfold P at h
  omega

private theorem clear (hm : 0 < a.m) (hd : 0 < a.D)
    (hj : 0 < a.J) (hw : a.W ≤ a.R^3)
    {x : Nat} (hx : x ∈ a.sinks) :
    0 < x ∧ x ≤ a.s ∧ a.born x = false := by
  obtain ⟨hsize, hD⟩ := a.room hm hd
  have hg : 100*a.G ≤ a.g := by
    have h := Nat.pow_le_pow_right (n := 100) (by decide) hj
    exact Nat.mul_le_mul_right _ h
  have hu : 2*a.G + a.g ≤ a.u := by
    have h (t) : 2*a.G ≤ a.U t := by
      induction t with
      | zero => exact Nat.le_refl _
      | succ t ih => rw [U]; omega
    unfold u g
    cases e : a.J with
    | zero => omega
    | succ t => rw [U]; exact Nat.add_le_add_right (h t) _
  have zones : (a.u-a.D ≤ x ∧ x ≤ a.u) ∨ x = a.u+100*a.g ∨
      x = a.u+10100*a.g ∨ x = a.s := by
    simp only [sinks,List.mem_append,List.mem_map,List.mem_range,List.mem_replicate] at hx
    rcases hx with (((⟨i,hi,rfl⟩|h)|h)|h)
    · left
      have bound (j) (hj' : j < a.m) : a.digit j ≤ 4*a.K := by
        have h := Nat.mul_le_mul_left (a.K/a.m) (show j/2 ≤ a.m by omega)
        have h' := Nat.div_mul_le_self a.K a.m
        have hk : 0 < a.K := by
          apply Nat.pos_of_ne_zero; intro h
          simp [D, show a.K = 0 by omega] at hd
        unfold digit
        rw [Nat.mul_assoc]
        omega
      have hc : (if i < a.m then 4*a.K-2*a.digit i else a.digit (i-a.m)) ≤ 4*a.K := by
        split
        · omega
        · exact bound _ (by omega)
      have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hw) hc
      have he : 32*a.R^3*(4*a.K) ≤ a.D := by
        rw [show 32*a.R^3*(4*a.K) = 128*(a.K*a.R^3) by
          rw [show 128 = 32*4 by decide]; ac_rfl]
        exact Nat.mul_le_mul_right _ (Nat.le_trans (show 128 ≤ 2^12 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      unfold last
      omega
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr (Or.inl h.2))
    · exact Or.inr (Or.inr (Or.inr h.2))
  unfold s at *
  refine ⟨by omega,by omega,?_⟩
  simp [born]
  refine ⟨⟨⟨?_,by omega⟩,by omega⟩,by omega⟩
  intro i hi hj
  have small := Nat.mul_le_mul_left a.unit (show i ≤ a.m by omega)
  have large := Nat.mul_le_mul_left a.unit (show 100*a.m+(i) ≤ 101*a.m by omega)
  rw [Nat.mul_left_comm a.unit 101] at large
  unfold G at *
  omega

theorem count (hm : 0 < a.m) (hd : 0 < a.D)
    (hj : 0 < a.J) (hw : a.W ≤ a.R^3) (target : Nat → Bool) :
    surplus (a.deadlines target) = 6*a.m := by
  unfold deadlines base
  rw [extras (List.Pairwise.filter _ (List.nodup_range' _))]
  · simp [sinks]; omega
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hp,hs,hn⟩ := a.clear hm hd hj hw hx
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_range'.mpr ⟨a.c+x-1, by unfold b; omega, by omega⟩
  · simp [show ¬a.c+x ≤ a.c by omega, show a.c+x ≤ a.b by unfold b; omega, Nat.add_sub_cancel_left, hn]

end Layout

def layout (k n : Nat) : Layout :=
  let m := k*(k-1)
  let l := (n*n).log2+1
  let M := 2^l
  let R := m*M^2+1
  ⟨m,3*l,m*M,R,R^2*2^(l-1)⟩

def instanceList (k n : Nat) (trivialAnswer : Bool) (target : Nat → Bool) :=
  if k ≥ 3 ∧ n ≥ 2 then (layout k n).deadlines target
  else small trivialAnswer (6*(k*(k-1)))

theorem parameter (k n : Nat) (yes : Bool) (target : Nat → Bool) :
    surplus (instanceList k n yes target) = 6*(k*(k-1)) := by
  unfold instanceList
  split
  next h =>
    let l := (n*n).log2+1
    let m := k*(k-1)
    let M := 2^l
    let R := m*M^2+1
    have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
    have hM : 0 < M := Nat.pow_pos (by decide)
    have hR : 0 < R := Nat.succ_pos _
    apply (layout k n).count hm
    · exact Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.mul_pos (Nat.mul_pos hm hM) (Nat.pow_pos hR))
    · simp [layout]
    · have hl : 2^(l-1) ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
      have he : M ≤ R := by
        have h₁ := Nat.le_mul_of_pos_left (M^2) hm
        have h₂ := Nat.pow_le_pow_right hM (show 1 ≤ 2 by decide)
        rw [Nat.pow_one] at h₂
        unfold R; omega
      change R^2*2^(l-1) ≤ R^3
      rw [Nat.pow_succ R 2]
      exact Nat.mul_le_mul_left _ (Nat.le_trans hl he)
  next => exact smallCount _ _

example (target : Nat → Bool) : surplus (instanceList 3 3 true target) = 36 :=
  parameter 3 3 true target
example : surplus (small false 0) = 0 := smallCount false 0

#print axioms parameter
#print axioms smallCount
end Visits

namespace Visits
def Feasible (ds : List Nat) : Prop :=
  ∃ x y : Nat → Nat,
    (∀ i, i < ds.length → 1 ≤ x i ∧ x i < y i ∧ y i ≤ 2*ds.length ∧
        x i ≤ ds[i]?.getD 0 ∧ y i-x i ≤ ds[i]?.getD 0) ∧
    (∀ i j, i < j → j < ds.length →
       x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j) ∧
    (∀ t, 1 ≤ t → t ≤ 2*ds.length → ∃ i, i < ds.length ∧ (x i = t ∨ y i = t))

theorem smallCorrect (yes : Bool) (r : Nat) :
    Feasible (small yes r) ↔ yes = true := by
  cases yes
  · simp only [Bool.false_eq_true, iff_false]
    rintro ⟨x,y,h,d,_⟩
    cases r with
    | zero =>
      have a := h 0 (by decide)
      have b := h 1 (by decide)
      have c := d 0 1 (by decide) (by decide)
      simp [small] at a b
      omega
    | succ r =>
      have a := h 0 (by simp [small])
      have b := h 1 (by simp [small])
      have c := d 0 1 (by decide) (by simp [small])
      simp [small,List.replicate_succ] at a b
      omega
  · refine iff_of_true ?_ rfl
    refine ⟨fun i => i+1, fun i => r+1+(i+1), ?_, ?_, ?_⟩
    · intro i hi
      simp [small] at hi ⊢
      simp [hi]; omega
    · simp [small]; intros; omega
    · simp [small]; intro t ht hb
      by_cases h : t ≤ r+1
      · exact ⟨t-1,by omega⟩
      · exact ⟨t-(r+2),by omega⟩

example : Feasible (small true 12) := (smallCorrect true 12).mpr rfl
example : ¬Feasible (small false 0) := by rw [smallCorrect]; decide
#print axioms smallCorrect
end Visits
