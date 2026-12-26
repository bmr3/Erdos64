import Bypass

namespace EG.Q
namespace Net
variable {B : Type} (g : Net B)

/-- Any phase-two path extends by three, four or five new blocks, keeping
its original vertices and edges. Only local changes to the trial are needed. -/
theorem extend {x p : B} {ts : List B} (h : g.Line 2 x p ts) :
    g.Extension (x::p::ts) := by
  apply Classical.byContradiction
  intro cap
  have big : Origin (x::p::ts) 2 (x::p::ts) := ⟨[],rfl,rfl⟩
  obtain ⟨b,far⟩ := g.choose_step (g.line_first h) 2 (.inr rfl)
  obtain ⟨q,bs,u,_,h5⟩ := g.forced_five cap h big (by decide) (by decide) far
  have hn : g.d u q p = 1 := (g.five_near h5 far.turn).2.2.1
  obtain ⟨y,near⟩ := g.choose_step (g.line_first h) 1 (.inl rfl)
  have ne : b ≠ y := by
    intro e
    subst y
    exact absurd (far.turn.symm.trans near.turn) (by decide)
  have sch := g.next_near h (by decide) near.turn
  by_cases mem : y ∈ x::p::ts
  · rcases g.blocked h near.edge near.back sch (by decide) mem with
      ⟨_,_,_,t⟩ | ⟨a,v,cs,he,t⟩
    · exact g.no_shared (g.tri_rev t) (g.five_rev h5)
    · have hh : g.Line 2 x p (a::v::y::cs) := he ▸ h
      have k := g.root_near (ts := y::cs) hh
      exact g.overlap h5 t ne hn ((g.sym v a p).trans k)
  have h' := g.push_line h near.edge sch mem
  obtain ⟨c,f'⟩ := g.choose_step (g.line_first h') 2 (.inr rfl)
  obtain ⟨a,ds,w,ht,t⟩ := g.forced_five cap h' (delay big y) (by decide) (by decide) f'
  have he := (List.cons.inj ht).1
  rw [← he] at t
  have k := (g.five_near t f'.turn).2.1
  have t' := g.five_rot (g.five_rot (g.five_rot (g.five_rot t)))
  exact g.overlap h5 t' ne hn k

theorem unbounded (b : B) (n : Nat) : ∃ x p ts, g.Line 2 x p ts ∧ n ≤ ts.length := by
  induction n with
  | zero =>
    obtain ⟨p,e⟩ := g.first b
    exact ⟨b,p,[],⟨by simp [e.1],⟨e,trivial⟩,sched_nil⟩, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨x,p,ts,h,big⟩ := ih
    obtain ⟨a,c,us,ds,hh,hd,_,e⟩ := g.extend h
    have le := congrArg List.length e
    simp only [List.length_append,List.length_cons] at le
    exact ⟨a,c,us,hh,by omega⟩
end Net

theorem four_sites {B : Type} {f : Site B → Site B} (all : List B)
    (cover : ∀ a, a ∈ all) (b : B) (inv : ∀ w, f (f w) = w)
    (fresh : Pack.Fresh f) (thin : Pack.Thin f) :
    ∃ n, HasCycle (Adj f) n ∧ Dyadic n := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨g,_⟩ := Net.exists_net inv bad fresh thin
  obtain ⟨x,p,ts,h,hl⟩ := g.unbounded b all.length
  have hc := EG.length_bound h.nd (bs := all) (fun a _ => cover a)
  simp at hc
  omega

#print axioms four_sites
end EG.Q
