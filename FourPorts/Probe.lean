import Returns
import Overlap
import Triangles

/-!
A local extension consists of at most two delays and one triple.
It never changes an earlier step of the path.
-/
namespace EG.Q.Net
variable {B : Type} (g : Net B) {x p y b c z : B} {ts : List B} {r s : Nat} {base : List B}

/-- A phase-two extension by three to five vertices in reverse path order. -/
def Extension (base : List B) : Prop :=
  ∃ (x p : B) (ts ds : List B), g.Line 2 x p ts ∧
    3 ≤ ds.length ∧ ds.length ≤ 5 ∧ x :: p :: ts = ds ++ base

def Origin (base : List B) (r : Nat) (path : List B) : Prop :=
  ∃ ds : List B, ds.length + 2 = r ∧ path = ds ++ base

theorem delay {path : List B} (o : Origin base r path) (a : B) :
    Origin base (r+1) (a::path) := by
  obtain ⟨ds,hd,rfl⟩ := o
  exact ⟨a::ds, by simp; omega, rfl⟩

def Gate (x p : B) (ts : List B) (b : B) : Prop :=
  ∃ q bs u, ts = q :: bs ∧ g.Five x b u q p

theorem push_line (h : g.Line r x p ts) (xy : g.E x y)
    (sch : Sched s (g.bends y x (p :: ts))) (hf : y ∉ x :: p :: ts) :
    g.Line s y x (p::ts) :=
  ⟨List.nodup_cons.mpr ⟨hf,h.nd⟩,⟨g.flip xy,h.links⟩,sch⟩

theorem next_near (h : g.Line r x p ts) (hr : r < 4) (d : g.d p x y = 1) :
    Sched (r+1) (g.bends y x (p::ts)) := by
  rw [bends,g.sym y x p,d]
  exact add_near h.sched hr

theorem next_far (h : g.Line r x p ts) (hr : 2 ≤ r) (d : g.d p x y = 2) :
    Sched 0 (g.bends y x (p::ts)) := by
  rw [bends,g.sym y x p,d]
  exact add_far h.sched hr

theorem probe (cap : ¬ g.Extension base) (h : g.Line r x p ts) (big : Origin base r (x::p::ts))
    (hr : 2 ≤ r) (far : g.Pick p x b 2) (mid : g.Pick x b c 1) (last : g.Pick b c z 1) :
    g.Gate x p ts b ∨
    (z = x ∧ g.Tri x b c ∧ b ∉ x::p::ts ∧ c ∉ x::p::ts) := by
  have f := g.next_far h hr far.turn
  by_cases fb : b ∈ x::p::ts
  · rcases g.blocked h far.edge far.back f (by decide) fb with ⟨he,_⟩ | ⟨a,u,bs,rfl,he⟩
    · omega
    · exact .inl ⟨a,_,u,rfl,he⟩
  have hb := g.push_line h far.edge f fb
  have m := g.next_near hb (by decide) mid.turn
  by_cases fc : c ∈ b::x::p::ts
  · rcases g.blocked hb mid.edge mid.back m (by decide) fc with ⟨he,_⟩ | ⟨a,u,bs,eq,he⟩
    · omega
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact .inl ⟨u,_,c,rfl,g.five_rot (g.five_rot (g.five_rot (g.five_rot he)))⟩
  have hc := g.push_line hb mid.edge m fc
  have l := g.next_near hc (by decide) last.turn
  have fz : z ∈ c::b::x::p::ts := by
    apply Classical.byContradiction
    intro hf
    obtain ⟨ds,hd,he⟩ := big
    have ht := h.sched.1
    apply cap
    refine ⟨z,c,b::x::p::ts,z::c::b::ds,g.push_line hc last.edge l hf,?_,?_,?_⟩
    · simp
    · simp; omega
    · simp only [List.cons_append,he]
  rcases g.blocked hc last.edge last.back l (by decide) fz with ⟨_,bs,eq,he⟩ | ⟨a,u,bs,eq,he⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact .inr ⟨rfl,g.tri_rot he,fb,fun hc' => fc (List.mem_cons_of_mem _ hc')⟩
  · obtain ⟨rfl,et⟩ := List.cons.inj eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj et
    exact .inl ⟨z,_,c,rfl,g.five_rot (g.five_rot (g.five_rot he))⟩

end EG.Q.Net
