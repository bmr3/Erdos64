import Closing
import Prefix
import Ports

namespace EG.Q.Net
variable {B : Type} (g : Net B) {x p y : B} {ts : List B} {r s : Nat}

/-- Any repeated vertex at a phase up to three closes one of the two local
obstructions. The extra phase four will be entered only at a fresh vertex. -/
theorem blocked (h : g.Line r x p ts) (xy : g.E x y) (ne : y ≠ p)
    (sch : Sched s (g.bends y x (p::ts))) (hs : s ≤ 3)
    (mem : y ∈ x :: p :: ts) :
    (s ≥ 2 ∧ ∃ bs, ts = y::bs ∧ g.Tri x y p) ∨
    (∃ a b bs, ts = a::b::y::bs ∧ g.Five x y b a p) := by
  have ht := (List.mem_cons.mp ((List.mem_cons.mp mem).resolve_left xy.1.symm)).resolve_left ne
  obtain ⟨us,bs,rfl⟩ := List.mem_iff_append.mp ht
  have links : g.chain x (((p::us) ++ [y]) ++ bs) := by
    simpa only [List.cons_append,List.append_assoc,List.singleton_append] using h.links
  have hc := g.chain_prefix links
  have hn : ((x :: ((p::us) ++ [y])) ++ bs).Nodup := by
    simpa only [List.cons_append,List.append_assoc,List.singleton_append] using h.nd
  have nd := (List.nodup_append.mp hn).1
  have ng := g.closed_bad xy hc nd (List.cons_ne_nil _ _)
  obtain ⟨v, hpre⟩ := g.bend_prefix y x ((p::us) ++ [y]) bs
  have sch' : Sched s (g.bends y x (((p::us) ++ [y]) ++ bs)) := by
    simpa only [List.cons_append,List.append_assoc,List.singleton_append] using sch
  have len := g.bend_length y x ((p::us) ++ [y])
  have ok := allowed (sch'.prefix hpre) (g.bend_letters y x _)
    (g.range _ _ _) hs (by rw [len]; simp) ng
  rw [len] at ok
  simp only [List.length_append,List.length_cons,List.length_nil] at ok
  rcases ok with ⟨hl,hs',htot⟩ | ⟨hl,htot⟩
  · have he : us = [] := List.length_eq_zero_iff.mp (by omega)
    subst us
    simp only [List.cons_append,List.nil_append,bends,List.sum_cons,List.sum_nil,
      List.getLast_cons_cons,List.getLast_singleton] at htot
    have a1 := g.range y x p
    have a2 := g.range x p y
    have a3 := g.range p y x
    have e1 : g.E x p := hc.1
    have e2 : g.E p y := hc.2.1
    refine .inl ⟨hs',bs,rfl,?_,xy,g.flip e2,g.flip e1,?_,?_,?_⟩
    · simp at nd ⊢; grind
    · rw [g.sym]; omega
    · rw [g.sym]; omega
    · rw [g.sym]; omega
  · match us with
    | [a,b] =>
      simp only [List.cons_append,List.nil_append,bends,List.sum_cons,List.sum_nil,
        List.getLast_cons_cons,List.getLast_singleton] at htot
      have e1 : g.E x p := hc.1
      have e2 : g.E p a := hc.2.1
      have e3 : g.E a b := hc.2.2.1
      have e4 : g.E b y := hc.2.2.2.1
      refine .inr ⟨a,b,bs,rfl,?_,xy,g.flip e4,g.flip e3,g.flip e2,g.flip e1,?_⟩
      · simp at nd ⊢; grind
      · rw [g.sym p x y,g.sym x y b,g.sym y b a,g.sym b a p,g.sym a p x]
        omega
    | [] | [_] | _::_::_::_ => simp at hl
end EG.Q.Net
