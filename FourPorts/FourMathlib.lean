import LocalChart
import FourSites

/-!
# Power-of-two cycles inside a pentagon packing

The host graph can be arbitrary when a partial matching of the ports is
given explicitly. In the cubic case the graph supplies the matching.
-/

namespace EG

private theorem four_embedded {V B : Type} [Finite B] [Nonempty B]
    {G : SimpleGraph V} (base : B → V) (p : ∀ b : B, G.Walk (base b) (base b))
    (e : Site B → V) (hi : Function.Injective e)
    (hcoord : ∀ (a : B) (i : Port), e (a,i) = (p a).getVert i.val)
    (f : Site B → Site B) (hinv : ∀ x, f (f x) = x)
    (hfresh : Pack.Fresh f) (hthin : Pack.Thin f)
    (hadj : ∀ x y, Adj f x y → x ≠ y → G.Adj (e x) (e y)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k ∧
      (∀ w ∈ c.support, ∃ b, w ∈ (p b).support) := by
  classical
  letI := Fintype.ofFinite B
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨n,hn,k,hk,he⟩ := Q.four_sites (Finset.univ : Finset B).toList
    (by simp) b hinv hfresh hthin
  obtain ⟨v,w,hcy,hlen,hsup⟩ :=
    toSimpleCycleIn e hi (fun a b h => hadj a b h.1 h.2) hn.remove_loops
  refine ⟨k,v,w,hk,hcy,hlen.trans he,?_⟩
  intro u hu
  obtain ⟨⟨a,i⟩,rfl⟩ := hsup _ hu
  refine ⟨a,?_⟩
  rw [hcoord]
  exact (p a).getVert_mem_support _

/-- In a finite cubic graph, suppose a nonempty packing of pentagons has
at most one vertex per pentagon adjacent to a vertex outside the packing.
Then the packing contains a simple cycle of power-of-two length. -/
theorem four_connections {V B : Type} [Finite V] [Nonempty B]
    (G : SimpleGraph V) [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (base : B → V) (p : ∀ b : B, G.Walk (base b) (base b))
    (hc : ∀ b, (p b).IsCycle) (hl : ∀ b, (p b).length = 5)
    (hdisj : ∀ (a b : B) (v : V), v ∈ (p a).support → v ∈ (p b).support → a = b)
    (hthin : Host.Thin base p) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k ∧
      (∀ w ∈ c.support, ∃ b, w ∈ (p b).support) := by
  obtain ⟨e,hi,hcoord,f,hinv,hfresh,hadj,hout⟩ :=
    matching_of_packing hreg base p hc hl hdisj
  letI : Finite B := Finite.of_injective (fun b : B => e (b,0))
    (fun _ _ h => congrArg Prod.fst (hi h))
  apply four_embedded base p e hi hcoord f hinv hfresh _ hadj
  have escapes : ∀ a i, f (a,i) = (a,i) → Host.Escapes base p a (e (a,i)) := by
    intro a i h
    refine ⟨?_,hout (a,i) h⟩
    rw [hcoord]
    exact (p a).getVert_mem_support _
  intro a i j hx hy
  exact congrArg Prod.snd (hi (hthin a _ _ (escapes a i hx) (escapes a j hy)))

private theorem consecutive {V : Type} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hl : p.length = 5) (i j : Port) (hs : (i.val + 1) % 5 = j.val) :
    G.Adj (p.getVert i.val) (p.getVert j.val) := by
  have h := p.adj_getVert_succ (i := i.val) (by omega)
  have step : p.getVert j.val = p.getVert (i.val + 1) := by
    by_cases hd : i.val + 1 < 5
    · rw [← hs, Nat.mod_eq_of_lt hd]
    · have hi : i.val + 1 = p.length := by omega
      have hj : j.val = 0 := by omega
      rw [hj, hi, p.getVert_length, p.getVert_zero]
  rwa [step]

/-- A finite nonempty collection of disjoint pentagons in any simple
graph suffices if a matching between distinct pentagons uses at least
four vertices of each pentagon. Fixed points of the involution are
the unused ports. Multiple edges between the same pair of pentagons
are allowed, and the host may have additional edges and vertices. -/
theorem four_port_subgraph {V B : Type} [Finite B] [Nonempty B]
    (G : SimpleGraph V)
    (base : B → V) (p : ∀ b : B, G.Walk (base b) (base b))
    (hc : ∀ b, (p b).IsCycle) (hl : ∀ b, (p b).length = 5)
    (hdisj : ∀ (a b : B) (v : V), v ∈ (p a).support → v ∈ (p b).support → a = b)
    (f : Site B → Site B) (hinv : ∀ x, f (f x) = x)
    (hmatch : ∀ x, f x ≠ x → x.1 ≠ (f x).1 ∧
      G.Adj ((p x.1).getVert x.2.val) ((p (f x).1).getVert (f x).2.val))
    (hfour : ∀ a : B, ∃ i : Port, ∀ j : Port, j ≠ i → f (a,j) ≠ (a,j)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k ∧
      (∀ w ∈ c.support, ∃ b, w ∈ (p b).support) := by
  let e : Site B → V := fun x => (p x.1).getVert x.2.val
  have hi : Function.Injective e := by
    rintro ⟨a,i⟩ ⟨b,j⟩ heq
    change (p a).getVert i.val = (p b).getVert j.val at heq
    have hb : a = b := hdisj a b ((p a).getVert i.val)
      ((p a).getVert_mem_support _) (heq.symm ▸ (p b).getVert_mem_support j.val)
    subst b
    have hh : i.val = j.val := by
      apply (hc a).getVert_injOn' _ _ heq
      · change i.val ≤ (p a).length - 1
        rw [hl a]
        omega
      · change j.val ≤ (p a).length - 1
        rw [hl a]
        omega
    rw [Fin.ext hh]
  refine four_embedded base p e hi (fun _ _ => rfl) f hinv ?_ ?_ ?_
  · intro x h
    by_cases hx : f x = x
    · rw [hx] at h
      exact (show ∀ i : Port, ¬ Near i i by decide) _ h.2
    · exact (hmatch x hx).1 h.1
  · intro a i j hx hy
    obtain ⟨k,hk⟩ := hfour a
    exact (show i = k from Classical.byContradiction (fun h => hk i h hx)).trans
      (show j = k from Classical.byContradiction (fun h => hk j h hy)).symm
  · intro x y h hne
    rcases h with ⟨he,hnear⟩ | he
    · obtain ⟨a,i⟩ := x
      obtain ⟨b,j⟩ := y
      change a = b at he
      subst b
      rcases hnear with h | h
      · exact consecutive (p a) (hl a) i j h
      · exact (consecutive (p a) (hl a) j i h).symm
    · subst y
      exact (hmatch x hne.symm).2

#print axioms four_connections
#print axioms four_port_subgraph
end EG
