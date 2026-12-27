import Forward
/- dIHlHIb. Arbitrary paths, cut at any position. -/
namespace Visits
open List

def peek (u : Nat) : List Arc → Arc
  | [] => (0,0)
  | e::es => if u < e.2 then e else peek u es

theorem Chain.peek_mem {s z l} (a : Chain s z l) (u : Nat) (hs : s ≤ u) (hz : u < z) :
    peek u l ∈ l ∧ (peek u l).1 ≤ u ∧ u < (peek u l).2 := by
  induction a with
  | nil => omega
  | cons _ _ ih =>
    rw [peek]
    split
    · exact ⟨mem_cons_self ..,hs,by assumption⟩
    have := ih (by omega) hz
    exact ⟨mem_cons_of_mem _ this.1,this.2⟩

theorem Chain.order {s z l} (a : Chain s z l) {x y} (hx : x ∈ l) (hy : y ∈ l) :
    x = y ∨ x.2 ≤ y.1 ∨ y.2 ≤ x.1 := by
  induction a with
  | nil => contradiction
  | cons _ t ih =>
    rcases mem_cons.mp hx with rfl|h
    · rcases mem_cons.mp hy with rfl|g
      · exact Or.inl rfl
      exact Or.inr (Or.inl (t.bounds.2 _ g).1)
    rcases mem_cons.mp hy with rfl|g
    · exact Or.inr (Or.inr (t.bounds.2 _ h).1)
    exact ih h g

theorem Chain.noCredit {s z l} (a : Chain s z l) {x} (hx : x ∈ l) {h}
    (ex : x.1+x.2 ≤ h) (gap : h < 2*x.2) : credit l h = 0 := by
  unfold credit
  rw [filter_eq_nil_iff.mpr]
  · rfl
  intro i hi
  have := a.bounds.2 _ hx
  have := a.bounds.2 _ hi
  have e := a.order hx hi
  simp [lit,cap]; rcases e with rfl|e|e <;> omega

namespace Path
def pos (u : Nat) (p : Path) := (peek u p.edges).1
def dest (u : Nat) (p : Path) := (peek u p.edges).2
def bill (u : Nat) (p : Path) := pos u p + dest u p
def on (h : Nat) (p : Path) := credit p.edges h
def Active (u : Nat) (p : Path) := p.src ≤ u ∧ u < p.dst

variable {p : Path} {u v h : Nat}
theorem cut (a : Active u p) :
    (pos u p,dest u p) ∈ p.edges ∧ p.src ≤ pos u p ∧ pos u p ≤ u ∧
    u < dest u p ∧ dest u p ≤ p.dst := by
  obtain ⟨e,le,lt⟩ := p.chain.peek_mem _ a.1 a.2
  have b := p.chain.bounds.2 _ e
  exact ⟨e,b.1,le,lt,b.2.2⟩

theorem stable (a : Active u p) (uv : u ≤ v) (no : v < dest u p) :
    pos v p = pos u p ∧ dest v p = dest u p := by
  obtain ⟨e,_,le,lt,up⟩ := cut a
  have b : Active v p := ⟨Nat.le_trans a.1 uv,by omega⟩
  obtain ⟨f,_,le',lt',_⟩ := cut b
  have := p.chain.order e f
  simp only [Prod.mk.injEq] at this; omega

theorem moved (a : Active u p) (b : Active v p) (yes : dest u p ≤ v) :
    dest u p ≤ pos v p := by
  have x := cut a
  have y := cut b
  have := p.chain.order x.1 y.1
  simp only [Prod.mk.injEq] at this; omega

theorem gap (a : Active u p) (h1 : bill u p ≤ h) (h2 : h < 2*dest u p) : on h p = 0 :=
  p.chain.noCredit (cut a).1 h1 h2

theorem unit (h) (p : Path) : on h p ≤ 1 := p.chain.unit _
theorem out (h) (p : Path) (e : h < 2*p.src ∨ 2*p.dst ≤ h) : on h p = 0 := by
  rcases e with lo|hi
  · exact beforeStart p.chain lo
  unfold on credit
  rw [filter_eq_nil_iff.mpr]
  · rfl
  intro i he; have := p.chain.bounds.2 _ he
  simp [lit,cap]; omega

theorem jump (a : Active v p) (early : 2*p.src ≤ h) (late : h < 2*pos v p) :
    ∃ x, h < 2*x ∧ x ≤ v ∧ ∀ z, h/2+x ≤ z → z < 2*x → on z p = 0 := by
  have q := cut a
  have b : Active (h/2) p := ⟨by omega,by omega⟩
  have r := cut b
  have := p.chain.order r.1 q.1
  simp only [Prod.mk.injEq] at this
  refine ⟨dest (h/2) p,by omega,by omega,fun z hz lt => gap b ?_ lt⟩
  unfold bill; omega
end Path

def active (u : Nat) (ps : List Path) :=
  ps.filter (fun p => p.src ≤ u && u < p.dst)
def liveCount (h : Nat) (ps : List Path) := credit (flattenPaths ps) h
def front (u : Nat) (ps : List Path) := (active u ps).map (Path.pos u)
@[simp] theorem inActive {ps u p} : p ∈ active u ps ↔ p ∈ ps ∧ Path.Active u p := by
  simp [active,Path.Active]

@[simp] theorem live_cons (h p ps) : liveCount h (p::ps) = Path.on h p + liveCount h ps := by
  simp [liveCount,flattenPaths,Path.on]
@[simp] theorem live_nil (h) : liveCount h [] = 0 := rfl
@[simp] theorem live_append (h l r) :
    liveCount h (l++r) = liveCount h l + liveCount h r := by
  simp [liveCount,flattenPaths]

theorem livePerm {l r : List Path} (p : l.Perm r) (h) :
    liveCount h l = liveCount h r := creditPerm (p.flatMap_right _) h

theorem liveBound (h ps) : liveCount h ps ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [live_cons,length_cons]
    have := Path.unit h p; omega

theorem liveFull {h ps} (full : ps.length ≤ liveCount h ps) :
    ∀ p ∈ ps, Path.on h p = 1 := by
  intro p hp
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hp
  rw [live_append,live_cons,length_append,length_cons] at full
  have := liveBound h l; have := liveBound h r; have := Path.unit h p; omega

theorem dark {h ps} (a : ∀ p ∈ ps, Path.on h p = 0) : liveCount h ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [live_cons,a _ (by simp),ih (by intro i hi; apply a; simp [hi])]

theorem activeLength (u ps) :
    (active u ps).length + leCount (ps.map Path.dst) u = leCount (ps.map Path.src) u := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have := p.chain.bounds.1
    rw [map_cons,map_cons,le_cons,le_cons]
    unfold active at *
    rw [filter_cons]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    (repeat' split) <;> (try simp only [length_cons]) <;> omega

theorem activeCredit {u h : Nat} {ps} (same : ∀ p ∈ ps,
    ¬Path.Active u p → h < 2*p.src ∨ 2*p.dst ≤ h) :
    liveCount h (active u ps) = liveCount h ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e := ih (fun j hj => same _ (mem_cons_of_mem _ hj))
    unfold active at *
    rw [filter_cons]
    split
    · rw [live_cons,live_cons,e]
    next no =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at no
      rw [live_cons,Path.out _ _ (same p (mem_cons_self ..) no),Nat.zero_add,e]

namespace Plan
variable {a : Plan} {ps : List Path}
theorem Routing.lengthAt (g : a.Routing ps) (u) :
    (active u ps).length + leCount a.sinks u = leCount a.sources u := by
  rw [← le_perm g.starts,← le_perm g.ends]; exact activeLength _ _

theorem Routing.support (g : a.Routing ps) {p} (hp : p ∈ ps) :
    p.src ∈ a.sources ∧ p.dst ∈ a.sinks :=
  ⟨g.starts.mem_iff.mp (mem_map_of_mem hp),g.ends.mem_iff.mp (mem_map_of_mem hp)⟩

theorem Routing.demand (g : a.Routing ps) {u h} (hh : h ≤ 2*a.s)
    (same : ∀ p ∈ ps, ¬Path.Active u p → h < 2*p.src ∨ 2*p.dst ≤ h) :
    leCount a.events.up h ≤ liveCount h (active u ps) + leCount a.events.down h := by
  rw [activeCredit same]; exact g.cover _ hh
end Plan
end Visits
