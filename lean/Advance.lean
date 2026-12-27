import Columns
/- dIHlHIb. Forward routing. An unfinished path at p gets credit from 2p
   onwards. Attaching a new arc debits this credit at its capacity. -/
namespace Visits
open List

theorem seriesPlus (n m f) :
    series (n+m) f = series n f ++ series m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [series]
  | succ m ih =>
    have more (n g) : series (n+1) g = series n g ++ [g n] := by simp [series,range_succ]
    rw [← Nat.add_assoc,more,ih,more,append_assoc]

theorem seriesEq {n} {f g : Nat → Nat} (e : ∀ i, i < n → f i = g i) :
    series n f = series n g := map_congr_left (fun i hi => e i (mem_range.mp hi))

def arrows (n : Nat) (X Y : Nat → Nat) : List Arc :=
  (range n).map fun i => (X i,Y i)
@[simp] theorem tails (n x y) : (arrows n x y).map Prod.fst = series n x := by
  simp [arrows,series,Function.comp_def]
@[simp] theorem heads (n x y) : (arrows n x y).map Prod.snd = series n y := by
  simp [arrows,series,Function.comp_def]
@[simp] theorem capacities (n x y) : (arrows n x y).map cap = series n (fun i => x i+y i) := by
  simp [arrows,series,Function.comp_def,cap]

def twice (l : List Nat) := l.map (2*·)
@[simp] theorem twiceSeries (n f) :
    twice (series n f) = series n (fun i => 2*f i) := by
  simp [twice,series,Function.comp_def]
@[simp] theorem twiceAppend (l r) : twice (l++r) = twice l ++ twice r := map_append
theorem twicePerm {l r} (p : List.Perm l r) : (twice l).Perm (twice r) := p.map _
theorem twiceAt (l h) : leCount (twice l) h = leCount l (h/2) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change leCount (2*i::twice l) h = _
    rw [le_cons,le_cons,ih]; (repeat' split) <;> omega

def Progress (U : Nat) (e : Events) (src dst p : List Nat) := ∃ l : List Arc,
  (l.map Prod.fst ++ p).Nodup ∧
  (∀ i ∈ l.map Prod.fst ++ p, 1 ≤ i ∧ i ≤ U) ∧
  (∀ i ∈ l, i.1 < i.2 ∧ i.2 ≤ U) ∧
  (l.map Prod.fst ++ p ++ dst).Perm (l.map Prod.snd ++ src) ∧
  ∀ h, leCount e.up h + leCount (l.map cap) h ≤
    leCount (twice (l.map Prod.fst ++ p)) h + leCount e.down h

namespace Progress
variable {U V : Nat} {e : Events} {src dst p : List Nat}

theorem perm {q} (a : Progress U e src dst p) (pq : p.Perm q) : Progress U e src dst q := by
  obtain ⟨l,n,b,u,d,h⟩ := a
  have w := pq.append_left (l.map Prod.fst)
  exact ⟨l,w.nodup n,fun _ hx => b _ (w.mem_iff.mpr hx),u,((w.symm).append_right _).trans d,
    fun i => by rw [← le_perm (twicePerm w)]; exact h i⟩

theorem start (p : List Nat) (nd : p.Nodup) (b : ∀ i ∈ p, 1 ≤ i ∧ i ≤ U) :
    Progress U ⟨twice p,[]⟩ p [] p := by
  exact ⟨[],nd,b,by simp,by simp,fun _ => Nat.le_refl _⟩

/-- Consume some open starts, add fresh starts, and either reserve each
    new endpoint for a future arc or charge it to the sinks. -/
theorem advance {f : Events} {births ends q new : List Nat} {r : List Arc}
    (a : Progress U e src dst p) (uv : U ≤ V)
    (nd : new.Nodup) (fresh : ∀ x ∈ new, U < x ∧ x ≤ V)
    (grow : ∀ i ∈ r, i.1 < i.2 ∧ i.2 ≤ V)
    (own : (r.map Prod.fst ++ q).Perm (p ++ new))
    (flow : (new ++ ends).Perm (r.map Prod.snd ++ births))
    (bound : ∀ h, leCount f.up h + leCount (r.map cap) h ≤
      leCount (twice new) h + leCount f.down h) :
    Progress V (e.join f) (src++births) (dst++ends) q := by
  obtain ⟨l,n,b,u,d,h⟩ := a
  have w : ((l++r).map Prod.fst ++ q).Perm ((l.map Prod.fst++p)++new) := by
    rw [map_append,append_assoc,append_assoc]; exact own.append_left _
  have k : (l.map Prod.fst++p++new).Nodup :=
    pairwise_append.mpr ⟨n,nd,by intro x hx y hy; have := b _ hx; have := fresh _ hy; omega⟩
  refine ⟨l++r,w.symm.nodup k,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_append.mp (w.mem_iff.mp hi) with z|z
    · have := b i z; omega
    have := fresh _ z; omega
  · intro i hi
    rcases mem_append.mp hi with z|z
    · have := u i z; omega
    exact grow _ z
  · apply perm_iff_count.mpr
    intro x
    have := perm_iff_count.mp d x
    have := perm_iff_count.mp w x
    have := perm_iff_count.mp flow x
    simp only [map_append,count_append] at *; omega
  intro i
  rw [le_perm (twicePerm w)]
  simp only [map_append,Events.join,le_append,twiceAppend]
  have z := h i; rw [twiceAppend,le_append] at z; have := bound i; omega

theorem exchange {X Y G Z C : Nat → Nat} {n} {wait extra born sink keep : List Nat}
    (a : Progress U e src dst p) (uv : U ≤ V)
    (enter : (series n X ++ series n G ++ wait).Perm (p ++ born))
    (exit : (sink ++ keep).Perm (series n Z))
    (new : (born ++ series n Y ++ keep).Nodup)
    (fresh : ∀ x ∈ born ++ series n Y ++ keep, U < x ∧ x ≤ V)
    (step : ∀ i, i < n → X i < Z i ∧ Z i ≤ V ∧ G i < Y i ∧
      X i + Z i = 2*Y i ∧ C i ≤ G i + Y i)
    (rises : extra.Perm (twice (born ++ keep))) :
    Progress V (e.join ⟨extra,series n C⟩) (src++born) (dst++sink)
      (series n Y ++ keep ++ wait) := by
  apply advance (r := arrows n X Z ++ arrows n G Y) a uv new fresh
  · intro i hi
    simp only [arrows,mem_append,mem_map,mem_range] at hi
    rcases hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · exact ⟨(step _ hj).1,(step _ hj).2.1⟩
    have b := fresh (Y j) (by simp [show Y j ∈ series n Y from mem_series.mpr ⟨_,hj,rfl⟩])
    exact ⟨(step _ hj).2.2.1,b.2⟩
  · apply perm_iff_count.mpr
    intro x; have := perm_iff_count.mp enter x
    simp only [map_append,tails,count_append] at *; omega
  · apply perm_iff_count.mpr
    intro x; have := perm_iff_count.mp exit x
    simp only [map_append,heads,count_append] at *; omega
  intro h
  have eq := seriesEq (n := n) (f := fun i => X i+Z i) (g := fun i => 2*Y i)
    (fun i hi => (step i hi).2.2.2.1)
  have ge : leCount (series n (fun i => G i + Y i)) h ≤ leCount (series n C) h :=
    mapCount (fun i hi => Nat.le_trans (step i (mem_range.mp hi)).2.2.2.2)
  simp only [map_append,capacities,eq,le_perm rises,twiceAppend,twiceSeries,le_append]
  omega

end Progress

example : Progress 10 ⟨[2,6],[]⟩ [1,3] [] [1,3] :=
  Progress.start _ (by decide) (by simp)
#print axioms Progress.exchange
end Visits
