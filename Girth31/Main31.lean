import Chain31
import MathlibPacking31

/-! # Girth 31 for the Erdős–Gyárfás conjecture
Read the first two statements in standard Mathlib vocabulary. The
adjacency-matrix statement below exposes the entire cycle predicate.
The packing corollaries use the explicit edge relation in Packing31. -/
namespace Girth31

section
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every graph of minimum degree at least three and girth at least 31
contains a simple power-of-two cycle shorter than 40960 times the bit length. -/
theorem main (minimum : 3 ≤ G.minDegree) (girth : 31 ≤ G.egirth) :
    ∃ (e : ℕ) (a : V) (w : G.Walk a a),
      2 ≤ e ∧ 2^e < 40960 * ((Fintype.card V).log2 + 1) ∧ w.IsCycle ∧ w.length = 2^e :=
  MathlibBridge.main G (fun _ => robust) minimum girth

/-- Theorem 1. The degree deficit uses truncated natural subtraction.
The cutoff is the least power of two at least 20480 times the bit length. -/
theorem theorem1 (girth : 29 ≤ G.egirth)
    (no30 : ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 30)
    (low : 3000 * (∑ v, (3 - G.degree v)) ≤ Fintype.card V) :
    ∃ (e : ℕ) (a : V) (w : G.Walk a a),
      2 ≤ e ∧ 2^e ≤ cap (Fintype.card V) ∧ w.IsCycle ∧ w.length = 2^e :=
  MathlibBridge.robust G (fun _ => robust) girth no30 low

theorem commonPower (minimum : 3 ≤ G.minDegree)
    (g : 29 ≤ G.egirth)
    (nc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 30) :
    ∃ (e m : ℕ), 2 ≤ e ∧ 2^e ≤ cap (Fintype.card V) ∧
      Fintype.card V < 12000 * cap (Fintype.card V) * m ∧ MathlibBridge.Family G (2^e) m :=
  MathlibBridge.dyadic G (fun _ => robust) minimum g nc

theorem commonShort (minimum : 3 ≤ G.minDegree)
    (miss : ∀ e : ℕ, 2 ≤ e → 2^e ≤ cap (Fintype.card V) →
      ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 2^e) :
    ∃ (k m : ℕ), Short k ∧ Fintype.card V < 2430000*m ∧ MathlibBridge.Family G k m :=
  MathlibBridge.short G (fun _ => robust) minimum miss

theorem commonThirty (minimum : 3 ≤ G.minDegree)
    (g : 29 ≤ G.egirth)
    (miss : ∀ e : ℕ, 2 ≤ e → 2^e ≤ cap (Fintype.card V) →
      ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 2^e) :
    ∃ m : ℕ, Fintype.card V < 180000*m ∧ MathlibBridge.Family G 30 m :=
  MathlibBridge.thirty G (fun _ => robust) minimum g miss

end

open StageZero
/-- An alternative formulation using only the adjacency matrix, degree
counts, and distinct vertices with an explicitly specified closing edge. -/
theorem literal {n : ℕ} (A : Fin n → Fin n → Bool) (hn : 0 < n)
    (sym : ∀ a b, A a b = A b a) (ir : ∀ a, A a a = false)
    (deg : ∀ a, 3 ≤ ((List.finRange n).filter (A a)).length)
    (girth : ∀ d : ℕ, 3 ≤ d → d ≤ 30 →
      ¬ ∃ f : Fin d → Fin n, Function.Injective f ∧
        ∀ i j : Fin d, j.val = (i.val+1)%d → A (f i) (f j) = true) :
    ∃ e : ℕ, 2 ≤ e ∧ 2^e < 40960*(n.log2+1) ∧
      ∃ f : Fin (2^e) → Fin n, Function.Injective f ∧
        ∀ i j : Fin (2^e), j.val = (i.val+1)%(2^e) → A (f i) (f j) = true := by
  let E (i j : Fin n) := A i j = true
  have high : High E 30 := by
    intro d h c
    obtain ⟨f,inj,p⟩ := (MatrixGraph.polygon_iff A c.1).mpr c
    apply girth d c.1 h
    refine ⟨f,fun {_ _} => inj _ _,?_⟩
    intro i j e
    rw [show j = MatrixGraph.next i from Fin.ext e]
    exact p i
  have r := robust (MatrixGraph.nodup n) MatrixGraph.cover (by simpa using hn)
  obtain ⟨e,ge,le,cy⟩ := girth31 (E:=E)
    (fun {a b} h => (sym b a).trans h) (by simp [E,ir])
    (fun v => by unfold E; rw [MatrixGraph.count]; exact deg v) high r
  rw [List.length_finRange] at le
  obtain ⟨f,inj,p⟩ := (MatrixGraph.polygon_iff A cy.1).mpr cy
  refine ⟨e,ge,le,f,fun {_ _} => inj _ _,?_⟩
  intro i j eq
  rw [show j = MatrixGraph.next i from Fin.ext eq]
  exact p i

variable {V : Type} {E : V → V → Prop} {xs : List V}
variable (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
include nd all hn sym ir minimum

theorem corollary2 (g : High E 28) (no30 : ¬ Cycle E 30) :
    ∃ e : ℕ, 2 ≤ e ∧ 2^e ≤ cap xs.length ∧
      ∃ p, Packing E (2^e) p ∧ xs.length < 12000*cap xs.length*p.length :=
  dyadicPacking (E:=E) nd (fun {_ _} => sym) ir minimum g no30
    (by have := cap_ge xs.length; omega) (robust nd all hn)

theorem packingLog (g : High E 28) (no30 : ¬ Cycle E 30) :
    ∃ e : ℕ, 2 ≤ e ∧ 2^e < 40960*(xs.length.log2+1) ∧
      ∃ p, Packing E (2^e) p ∧ xs.length < 491520000*(xs.length.log2+1)*p.length :=
  logarithmicPacking (E:=E) nd (fun {_ _} => sym) ir minimum g no30 (robust nd all hn)

theorem corollary3 (miss : ∀ e : ℕ, 2 ≤ e → 2^e ≤ cap xs.length → ¬ Cycle E (2^e)) :
    ∃ k, Short k ∧ ∃ p, Packing E k p ∧ xs.length < 2430000*p.length :=
  shortPacking (E:=E) nd (fun {_ _} => sym) ir minimum (by have := cap_ge xs.length; omega)
    (robust nd all hn) miss

theorem forced30 (g : High E 28)
    (miss : ∀ e : ℕ, 2 ≤ e → 2^e ≤ cap xs.length → ¬ Cycle E (2^e)) :
    ∃ p, Packing E 30 p ∧ xs.length < 180000*p.length :=
  thirtyPacking (E:=E) nd (fun {_ _} => sym) ir minimum g (robust nd all hn) miss

end Girth31
#print axioms Girth31.main
#print axioms Girth31.theorem1
#print axioms Girth31.literal
