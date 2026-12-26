import Probe
namespace EG.Q.Net
variable {B : Type} (g : Net B) {x p b c : B} {ts : List B} {r : Nat} {base : List B}

/-- When the triangle can be entered by either far turn, neither
orientation can be trapped simultaneously with the other. -/
theorem two_orientations (cap : ¬ g.Extension base) (h : g.Line r x p ts) (big : Origin base r (x::p::ts))
    (hr : 2 ≤ r) (far : g.Pick p x b 2) (mid : g.Pick x b c 1)
    (t : g.Tri x b c) (far' : g.Pick p x c 2) : False := by
  rcases g.other_side t with ⟨w,last,hne⟩ | ⟨w,mid',hne⟩
  · rcases g.probe cap h big hr far mid last with ⟨q,bs,u,_,h5⟩ | ⟨hw,_⟩
    · exact g.no_shared t h5
    · exact hne hw
  · obtain ⟨z,last'⟩ := g.choose_step (g.flip mid'.edge) 1 (.inl rfl)
    rcases g.probe cap h big hr far' mid' last' with ⟨q,bs,u,_,h5⟩ | ⟨_,t',_⟩
    · exact g.no_shared (g.tri_rev t) h5
    · exact (tri_unique g t (g.tri_rev t')).elim hne mid'.edge.1.symm

/-- Entering through an edge of an all-near triangle protects the
next triple. Neither a pentagon through this edge nor a second
all-near triangle at the new vertex is possible. -/
theorem after_bypass (cap : ¬ g.Extension base) (h : g.Line r c x ts) (big : Origin base r (c::x::ts))
    (hr : 2 ≤ r) (t : g.Tri x b c) : False := by
  obtain ⟨u,far⟩ := g.choose_step (g.line_first h) 2 (.inr rfl)
  obtain ⟨v,mid⟩ := g.choose_step (g.flip far.edge) 1 (.inl rfl)
  obtain ⟨z,last⟩ := g.choose_step (g.flip mid.edge) 1 (.inl rfl)
  have tc := g.tri_rot (g.tri_rot t)
  rcases g.probe cap h big hr far mid last with ⟨q,bs,w,_,h5⟩ | ⟨_,t',_⟩
  · exact g.no_shared tc (g.five_rev h5)
  · rcases tri_unique g tc t' with eq|eq
    · exact far.back eq
    · subst u
      have he := (g.sym x c b).trans t.dc
      exact absurd (he.symm.trans far.turn) (by decide)

/-- The only obstruction to each chosen far branch at phase two or three
is a pentagon containing both predecessor edges. If a triangle closes,
the vertex used to bypass it was already certified fresh by the probe.
This matters at phase four, where the arithmetic alone is insufficient. -/
theorem forced_five (cap : ¬ g.Extension base) (h : g.Line r x p ts) (big : Origin base r (x::p::ts))
    (hr : 2 ≤ r) (hr' : r ≤ 3) (far : g.Pick p x b 2) : g.Gate x p ts b := by
  obtain ⟨c,mid⟩ := g.choose_step (g.flip far.edge) 1 (.inl rfl)
  obtain ⟨z,last⟩ := g.choose_step (g.flip mid.edge) 1 (.inl rfl)
  rcases g.probe cap h big hr far mid last with h5 | ⟨_,t,_,hc⟩
  · exact h5
  exfalso
  rcases g.range p x c with d|d
  · have hs := g.next_near h (by omega) d
    have h' := g.push_line h (g.flip t.ca) hs hc
    exact g.after_bypass cap h' (delay big c) (by omega) t
  · have ne : c ≠ p := fun he => hc (by simp [he])
    exact g.two_orientations cap h big hr far mid t ⟨g.flip t.ca,ne,d⟩

end EG.Q.Net
