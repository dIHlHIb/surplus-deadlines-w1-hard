import Surplus
/- dIHlHIb. An explicit polynomial majorant for the expanded output. -/
namespace Visits

def polyCore (k n : Nat) :=
  let m := k*k
  let M := 2*(n*n+1)
  let R := m*M^2+1
  let D := (M^3 * 2^12) * (m*M*R^3)
  let G := 64000000 * (M^3*(1000*D)*m)
  1010102 * ((M^3)^7 * G) + 1

def polySize (k n : Nat) := 6*(k*k)+4*polyCore k n+2

theorem Layout.nextGap (a : Layout) (t) : a.gap (t+1) = 100*a.gap t := by
  unfold gap
  rw [Nat.pow_succ]; ac_rfl

theorem Layout.boundU (a : Layout) (t) : a.U t ≤ 2*a.gap t := by
  induction t with
  | zero => simp [gap,U]
  | succ t ih => rw [U,nextGap]; omega

theorem scale_bound (k n : Nat) (hn : 2 ≤ n) :
    (layout k n).s ≤ polyCore k n := by
  let a := layout k n
  let M := 2*(n*n+1)
  let m := k*k
  let R := m*M^2+1
  let D := (M^3 * 2^12) * (m*M*R^3)
  let G := 64000000 * (M^3*(1000*D)*m)
  have hm : a.m ≤ m := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hn' : n*n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have hM : 2^((n*n).log2+1) ≤ M := by
    have := Nat.log2_self_le hn'
    unfold M; rw [Nat.pow_succ]; omega
  have hJ : 2^a.J ≤ M^3 := by
    change 2^(3*((n*n).log2+1)) ≤ _
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left hM _
  have hK : a.K ≤ m*M := Nat.mul_le_mul hm hM
  have hR : a.R ≤ R := Nat.succ_le_succ (Nat.mul_le_mul hm (Nat.pow_le_pow_left hM _))
  have hD : a.D ≤ D := by
    rw [Layout.D,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hJ)
      (Nat.mul_le_mul hK (Nat.pow_le_pow_left hR _))
  have hG : a.G ≤ G := Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul hJ (Nat.mul_le_mul_left _ hD)) hm)
  have pow : 100^a.J ≤ (M^3)^7 := by
    apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 100 ≤ 2^7) a.J)
    rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left hJ _
  have hg : a.g ≤ (M^3)^7 * G := Nat.mul_le_mul pow hG
  have hu : a.u ≤ 2*a.g := a.boundU _
  change a.u+1010100*a.g+1 ≤ 1010102*((M^3)^7*G)+1
  omega

theorem output_bound (k n : Nat) (hn : 2 ≤ n) (t : Nat → Bool) :
    ((layout k n).deadlines t).length ≤ polySize k n ∧
    ∀ d ∈ (layout k n).deadlines t, d ≤ polySize k n := by
  let a := layout k n
  have hs : a.s ≤ polyCore k n := scale_bound _ _ hn
  have hm : a.m ≤ k*k := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hb : 2*a.b ≤ 4*polyCore k n+2 := by unfold Layout.b Layout.c; omega
  have hl : (a.base t).length ≤ 2*a.b := by
    unfold Layout.base
    exact Nat.le_trans (List.length_filter_le ..) (by simp)
  change (a.deadlines t).length ≤ _ ∧ ∀ d ∈ a.deadlines t, _
  unfold polySize Layout.deadlines
  constructor
  · have : a.sinks.length = 6*a.m := by simp [Layout.sinks]; omega
    rw [List.length_append,List.length_map]; omega
  intro d hd
  suffices d ≤ 2*a.b by omega
  rcases List.mem_append.mp hd with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have hx' : x ≤ a.s := by
      simp only [Layout.sinks,List.mem_append,List.mem_replicate,List.mem_map] at hx
      rcases hx with (((⟨i,_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩) <;>
        simp only [Layout.last,Layout.s] <;> omega
    unfold Layout.b; omega
  obtain ⟨i,hi,e⟩ := List.mem_range'.mp (List.mem_filter.mp h).1
  simp at e; omega

example (t) : ((layout 3 2).deadlines t).length ≤ polySize 3 2 :=
  (output_bound 3 2 (by decide) t).1
#print axioms scale_bound
#print axioms output_bound
end Visits
