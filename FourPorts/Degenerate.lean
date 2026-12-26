import FourMathlib
import Mathlib.Data.Set.Card

/-!
# Degeneracy of the pentagon quotient

An escaping vertex cannot also link to a different pentagon, since two
of its three neighbors are already on its own pentagon. Thus the two
escaping vertices forced by the four-connection theorem leave at most
three distinct neighbors in the quotient.
-/

namespace EG

variable {V B : Type} [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3)
    (base : B → V) (p : ∀ b : B, G.Walk (base b) (base b))
    (hc : ∀ b, (p b).IsCycle) (hl : ∀ b, (p b).length = 5)
    (hdisj : ∀ (a b : B) (v : V), v ∈ (p a).support → v ∈ (p b).support → a = b)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k ∧
      (∀ w ∈ c.support, ∃ b, w ∈ (p b).support))

omit [Finite V] in
include hreg in
private theorem unique_outside {S : Set V} {u x y v w : V}
    (hx : G.Adj u x) (hy : G.Adj u y) (hxy : x ≠ y) (xs : x ∈ S) (ys : y ∈ S)
    (hv : G.Adj u v) (hw : G.Adj u w) (vs : v ∉ S) (ws : w ∉ S) : v = w := by
  classical
  by_contra hne
  have sub : ({x,y,v,w} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    rw [G.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h := Finset.card_le_card sub
  have xv : x ≠ v := fun e => vs (e ▸ xs)
  have yv : y ≠ v := fun e => vs (e ▸ ys)
  have xw : x ≠ w := fun e => ws (e ▸ xs)
  have yw : y ≠ w := fun e => ws (e ▸ ys)
  rw [G.card_neighborFinset_eq_degree, hreg.degree_eq] at h
  simp [hxy,xv,yv,xw,yw,hne] at h

include hreg hc hl hdisj bad in
/-- A nonempty disjoint family has a member joined to at most three
other members. The count ignores multiplicities of edges. -/
theorem quotient_sparse [Nonempty B] :
    ∃ a : B, {b : B | Host.Link base p a b}.ncard ≤ 3 := by
  classical
  have nt : ¬ Host.Thin base p := by
    intro ht
    obtain ⟨k,v,c,hk,hcy,hlen,hsup⟩ := four_connections G hreg base p hc hl hdisj ht
    exact bad ⟨k,v,c,hk,hcy,hlen,hsup⟩
  unfold Host.Thin at nt
  push_neg at nt
  obtain ⟨a,u,v,hu,hv,huv⟩ := nt
  refine ⟨a,?_⟩
  obtain ⟨e,hi,heq,f,_,_,hadj,_⟩ := matching_of_packing hreg base p hc hl hdisj
  let S : Set V := {x | x ∈ (p a).support}
  have mem : ∀ i : Port, e (a,i) ∈ S := by
    intro i
    rw [heq]
    exact (p a).getVert_mem_support _
  have cover : ∀ x ∈ S, ∃ i : Port, e (a,i) = x := by
    intro x hx
    obtain ⟨k,eq,hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    rcases Nat.eq_or_lt_of_le hk with h | h
    · refine ⟨0,?_⟩
      rw [heq]
      change (p a).getVert 0 = x
      rw [h, (p a).getVert_length] at eq
      rwa [(p a).getVert_zero]
    · refine ⟨⟨k,by rwa [hl a] at h⟩,?_⟩
      rw [heq]
      exact eq
  have unique : ∀ x ∈ S, ∀ y z, G.Adj x y → G.Adj x z → y ∉ S → z ∉ S → y = z := by
    intro x hx y z xy xz hy hz
    obtain ⟨i,rfl⟩ := cover x hx
    have pairs : ∀ i : Port, ∃ j k : Port, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ Near i j ∧ Near i k :=
      by decide
    obtain ⟨j,k,hj,hk,hjk,nj,nk⟩ := pairs i
    have edge : ∀ j, j ≠ i → Near i j → G.Adj (e (a,i)) (e (a,j)) :=
      fun j h n => hadj (a,i) (a,j) (.inl ⟨rfl,n⟩) (fun eq => h (congrArg Prod.snd eq.symm))
    exact unique_outside G hreg (edge j hj nj) (edge k hk nk)
      (fun h => hjk (congrArg Prod.snd (hi h))) (mem j) (mem k) xy xz hy hz
  let T : Set V := {x | x ∈ S ∧ ¬ Host.Escapes base p a x}
  have bound : T.ncard ≤ 3 := by
    have bs : S ⊆ (fun i => e (a,i)) '' (Set.univ : Set Port) := by
      intro x hx
      obtain ⟨i,hi⟩ := cover x hx
      exact ⟨i,Set.mem_univ _,hi⟩
    have hs := (Set.ncard_le_ncard bs).trans (Set.ncard_image_le (Set.finite_univ))
    have sub : insert u (insert v T) ⊆ S := by
      rintro x (rfl | rfl | hx)
      · exact hu.1
      · exact hv.1
      · exact hx.1
    have ne : u ∉ insert v T := fun h => h.elim huv (fun h => h.2 hu)
    have nv : v ∉ T := fun h => h.2 hv
    have hb := (Set.ncard_le_ncard sub).trans hs
    rw [Set.ncard_insert_of_notMem ne, Set.ncard_insert_of_notMem nv,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hb
    omega
  have choosePort : ∀ b : B, ∃ x : V, Host.Link base p a b →
      x ∈ T ∧ ∃ y ∈ (p b).support, G.Adj x y ∧ y ∉ S := by
    intro b
    by_cases h : Host.Link base p a b
    · obtain ⟨hab,x,hx,y,hy,xy⟩ := h
      have out : y ∉ S := fun h => hab (hdisj a b y h hy)
      refine ⟨x,fun _ => ⟨⟨hx,?_⟩,y,hy,xy,out⟩⟩
      rintro ⟨_,z,xz,hz⟩
      exact hz b (unique x hx y z xy xz out (hz a) ▸ hy)
    · exact ⟨u,fun h' => (h h').elim⟩
  choose port hp using choosePort
  apply le_trans _ bound
  apply Set.ncard_le_ncard_of_injOn port (fun b hb => (hp b hb).1)
  intro b hb c hc eq
  obtain ⟨hx,y,hy,xy,oy⟩ := hp b hb
  obtain ⟨_,z,hz,xz,oz⟩ := hp c hc
  rw [← eq] at xz
  exact hdisj b c z (unique _ hx.1 y z xy xz oy oz ▸ hy) hz

include hreg hc hl hdisj bad in
/-- Every nonempty induced subgraph of the quotient has a vertex of degree
at most three. This is the hereditary form of the degeneracy bound. -/
theorem quotient_degenerate (s : Set B) (hs : s.Nonempty) :
    ∃ a ∈ s, {b : B | b ∈ s ∧ Host.Link base p a b}.ncard ≤ 3 := by
  letI : Nonempty s := hs.to_subtype
  obtain ⟨a,ha⟩ := quotient_sparse G hreg (fun b : s => base b) (fun b : s => p b)
    (fun b => hc b) (fun b => hl b)
    (fun b c v hv hw => Subtype.ext (hdisj b c v hv hw)) (by
      rintro ⟨k,v,c,hk,hc,hl,hsup⟩
      refine bad ⟨k,v,c,hk,hc,hl,?_⟩
      intro w hw
      obtain ⟨b,hb⟩ := hsup w hw
      exact ⟨b.val,hb⟩)
  refine ⟨a,a.property,?_⟩
  have eq : {b : s | Host.Link (fun b : s => base b) (fun b : s => p b) a b} =
      {b : s | Host.Link base p a b} := by
    ext b
    simp only [Set.mem_setOf_eq, Host.Link, ne_eq, Subtype.ext_iff]
  rw [eq] at ha
  have hc' := Set.ncard_subtype (fun b => b ∈ s) {b | Host.Link base p a b}
  rw [Set.inter_comm] at hc'
  exact hc' ▸ ha

include hreg hc hl hdisj in
/-- A nonempty four-core in the simple quotient suffices. The cycle
is supported on the selected subfamily itself. -/
theorem four_core (s : Set B) (hs : s.Nonempty)
    (dense : ∀ a ∈ s, 4 ≤ {b : B | b ∈ s ∧ Host.Link base p a b}.ncard) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k ∧
      (∀ w ∈ c.support, ∃ b ∈ s, w ∈ (p b).support) := by
  classical
  letI : Nonempty s := hs.to_subtype
  by_contra h
  obtain ⟨a,ha⟩ := quotient_sparse G hreg (fun b : s => base b) (fun b : s => p b)
    (fun b => hc b) (fun b => hl b)
    (fun b c v hv hw => Subtype.ext (hdisj b c v hv hw)) (by
      rintro ⟨k,v,c,hk,hc,hl,hsup⟩
      refine h ⟨k,v,c,hk,hc,hl,?_⟩
      intro w hw
      obtain ⟨b,hb⟩ := hsup w hw
      exact ⟨b.val,b.property,hb⟩)
  have eq : {b : s | Host.Link (fun b : s => base b) (fun b : s => p b) a b} =
      {b : s | Host.Link base p a b} := by
    ext b
    simp only [Set.mem_setOf_eq, Host.Link, ne_eq, Subtype.ext_iff]
  rw [eq] at ha
  have hc' := Set.ncard_subtype (fun b => b ∈ s) {b | Host.Link base p a b}
  rw [Set.inter_comm] at hc'
  have lo := dense a a.property
  have hi : {b | b ∈ s ∧ Host.Link base p a b}.ncard ≤ 3 := hc' ▸ ha
  omega

#print axioms four_core
#print axioms quotient_sparse
#print axioms quotient_degenerate
end EG
