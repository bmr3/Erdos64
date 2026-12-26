import PackingBridge
import FourSites

/-! Theorem 1 in a simple graph containing exactly the allowed edges. -/
namespace EG
variable {B : Type}

/-- The vertices of each block are cyclically numbered 0 through 4.
The second disjunct inserts only inter-block matching edges. In
particular, a fixed point of the involution adds no edge. -/
def matchedGraph (f : Site B → Site B) (hinv : ∀ x, f (f x) = x) :
    SimpleGraph (Site B) where
  Adj x y := (x.1 = y.1 ∧ Near x.2 y.2) ∨ (x.1 ≠ y.1 ∧ f x = y)
  symm := by
    intro x y h
    rcases h with ⟨he,hn⟩ | ⟨hne,he⟩
    · exact .inl ⟨he.symm, Or.symm hn⟩
    · exact .inr ⟨hne.symm, by rw [← he, hinv]⟩
  loopless := by
    constructor
    intro x h
    rcases h with ⟨_,hn⟩ | ⟨hne,_⟩
    · exact (show ∀ i : Port, ¬ Near i i by decide) _ hn
    · exact hne rfl

/-- A simple dyadic cycle using just pentagon edges and the matching.
No ambient host or further adjacency hypotheses are supplied. -/
theorem four_ports_exact [Finite B] [Nonempty B] (f : Site B → Site B)
    (hinv : ∀ x, f (f x) = x)
    (cross : ∀ x, f x ≠ x → x.1 ≠ (f x).1)
    (four : ∀ b : B, ∃ i : Port, ∀ j : Port, j ≠ i → f (b,j) ≠ (b,j)) :
    ∃ (k : ℕ) (v : Site B) (c : (matchedGraph f hinv).Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  classical
  letI := Fintype.ofFinite B
  obtain ⟨b⟩ := ‹Nonempty B›
  have fresh : Pack.Fresh f := by
    rintro x ⟨he,hn⟩
    by_cases hx : f x = x
    · rw [hx] at hn
      exact (show ∀ i : Port, ¬ Near i i by decide) _ hn
    · exact cross x hx he
  have thin : Pack.Thin f := by
    intro a i j hi hj
    obtain ⟨u,hu⟩ := four a
    have h : i = u := Classical.byContradiction (fun h => hu i h hi)
    have k : j = u := Classical.byContradiction (fun h => hu j h hj)
    exact h.trans k.symm
  obtain ⟨n,hn,k,hk,hpow⟩ := Q.four_sites (Finset.univ : Finset B).toList
    (by simp) b hinv fresh thin
  have edges : ∀ x y, Adj f x y → x ≠ y → (matchedGraph f hinv).Adj x y := by
    intro x y h ne
    rcases h with near | he
    · exact .inl near
    · subst y
      exact .inr ⟨cross x ne.symm,rfl⟩
  obtain ⟨v,c,hc,len⟩ := toSimpleCycle' (G := matchedGraph f hinv)
    id (fun _ _ h => h) edges hn
  exact ⟨k,v,c,hk,hc,len.trans hpow⟩

#print axioms four_ports_exact
end EG
