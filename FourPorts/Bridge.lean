import Mathlib.Combinatorics.SimpleGraph.Paths
import Defs

/-!
# Transport to mathlib and recovery of the external matching

A list of departure sites records exactly the support of a walk with its last
vertex omitted. For a closed walk the unique repeated endpoint is legitimate.
The matching below is extracted from cubicity, even if it contains chords or
induces parallel edges after contracting pentagons.
-/

namespace EG

private theorem steps_walk {U V : Type} {r : U → U → Prop} {G : SimpleGraph V}
    {x y : U} {vs : List U} (e : U → V)
    (hadj : ∀ x y, r x y → G.Adj (e x) (e y)) (hs : Steps r x vs y) :
    ∃ p : G.Walk (e x) (e y), p.support = vs.map e ++ [e y] ∧ p.length = vs.length := by
  induction vs generalizing x with
  | nil =>
    simp only [Steps] at hs
    subst x
    exact ⟨.nil, rfl, rfl⟩
  | cons a as ih =>
    simp only [Steps] at hs
    obtain ⟨rfl, z, hxz, hzy⟩ := hs
    obtain ⟨p, hsup, hlen⟩ := ih hzy
    exact ⟨.cons (hadj _ _ hxz) p, by simp [hsup], by simp [hlen]⟩

/-- The cycle obtained in the site model is a mathlib simple cycle of the
same length in every graph containing that model as a subgraph. -/
theorem toSimpleCycleIn {U V : Type} {r : U → U → Prop} {G : SimpleGraph V} {n : Nat}
    (e : U → V) (hinj : Function.Injective e) (hadj : ∀ x y, r x y → G.Adj (e x) (e y))
    (hc : HasCycle r n) : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n ∧ (∀ w ∈ p.support, ∃ u, e u = w) := by
  obtain ⟨h3, x, vs, hs, hn, hlen⟩ := hc
  cases vs with
  | nil =>
    simp at hlen
    omega
  | cons a as =>
    simp only [Steps] at hs
    obtain ⟨rfl, z, hxz, hzx⟩ := hs
    obtain ⟨p, hsup, plen⟩ := steps_walk e hadj hzx
    have ht : (SimpleGraph.Walk.cons (hadj _ _ hxz) p).length = n := by
      simpa [plen] using hlen
    refine ⟨_, _, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ht ▸ ?_⟩, ht, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.tail_cons,
          SimpleGraph.Walk.support_copy, hsup, List.nodup_append_comm]
      exact hn.map hinj
    · intro w hw
      simp only [SimpleGraph.Walk.support_cons, hsup, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hw | rfl
      · exact ⟨_,rfl⟩
      · obtain ⟨u,_,hu⟩ := List.mem_map.mp hw
        exact ⟨u,hu⟩
      · exact ⟨_,rfl⟩

    · exact h3

theorem toSimpleCycle {U V : Type} {r : U → U → Prop} {G : SimpleGraph V} {n : Nat}
    (e : U → V) (hinj : Function.Injective e) (hadj : ∀ x y, r x y → G.Adj (e x) (e y))
    (hc : HasCycle r n) : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n := by
  obtain ⟨v,p,hc,hl,_⟩ := toSimpleCycleIn e hinj hadj hc
  exact ⟨v,p,hc,hl⟩

private theorem third_neighbor {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (v a b : V)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃! w, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  classical
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]
  have hlt : ({a,b} : Finset V).card < (G.neighborFinset v).card := by
    rw [hcard]
    simp [hab]
  obtain ⟨w, hw, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
  have heq : G.neighborFinset v = {w,a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro u h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hw
      · exact (G.mem_neighborFinset v _).mpr ha
      · exact (G.mem_neighborFinset v _).mpr hb
    · rw [hcard]
      simp [hout.1, hout.2, hab]
  refine ⟨w, ⟨(G.mem_neighborFinset v w).mp hw, hout⟩, ?_⟩
  rintro y ⟨hy, hya, hyb⟩
  have hm := (G.mem_neighborFinset v y).mpr hy
  simpa [heq, hya, hyb] using hm

private theorem near_pair :
    ∀ i : Port, ∃ j k : Port, j ≠ k ∧ ∀ t : Port, Near i t ↔ t = j ∨ t = k := by
  decide

private theorem unique_exterior {B V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (e : Site B ≃ V) (hreg : G.IsRegularOfDegree 3)
    (hp : ∀ (a : B) (i j : Port), Near i j → G.Adj (e (a,i)) (e (a,j)))
    (x : Site B) :
    ∃! y : Site B, G.Adj (e x) (e y) ∧ ¬ (x.1 = y.1 ∧ Near x.2 y.2) := by
  obtain ⟨a, i⟩ := x
  obtain ⟨j, k, hjk, hnear⟩ := near_pair i
  obtain ⟨w, hw, huni⟩ := third_neighbor hreg (e (a,i)) (e (a,j)) (e (a,k))
    (hp a i j ((hnear j).mpr (.inl rfl)))
    (hp a i k ((hnear k).mpr (.inr rfl)))
    (by simpa using hjk)
  have hout : ∀ y : Site B, ¬ (a = y.1 ∧ Near i y.2) ↔
      e y ≠ e (a,j) ∧ e y ≠ e (a,k) := by
    rintro ⟨b,t⟩
    simp [hnear, eq_comm (a := b)]
    tauto
  refine ⟨e.symm w, ⟨by simpa using hw.1, (hout _).mpr (by simpa using hw.2)⟩, ?_⟩
  rintro y ⟨hy, hyout⟩
  exact e.injective (by simpa using huni _ ⟨hy, (hout y).mp hyout⟩)

/-- The pentagons need only be specified as a spanning family of disjoint
cycles. Cubicity forces a unique external neighbor at each port. -/
theorem matching_of_pentagons {B V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (e : Site B ≃ V) (hreg : G.IsRegularOfDegree 3)
    (hp : ∀ (a : B) (i j : Port), Near i j → G.Adj (e (a,i)) (e (a,j))) :
    ∃ f : Site B → Site B, (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
      (∀ x, ¬ (x.1 = (f x).1 ∧ Near x.2 (f x).2)) ∧
      (∀ x y, Adj f x y → G.Adj (e x) (e y)) := by
  have hu := unique_exterior e hreg hp
  let f : Site B → Site B := fun x => Classical.choose (hu x)
  have h := fun x => Classical.choose_spec (hu x)
  refine ⟨f, ?_, ?_, fun x => (h x).1.2, ?_⟩
  · intro x
    apply Eq.symm
    apply (h (f x)).2
    refine ⟨(h x).1.1.symm, ?_⟩
    rintro ⟨heq,hnear⟩
    exact (h x).1.2 ⟨heq.symm, Or.symm hnear⟩
  · intro x heq
    exact (h x).1.1.ne (congrArg e heq.symm)
  · rintro ⟨a,i⟩ ⟨b,j⟩ (⟨heq,hnear⟩|heq)
    · change a = b at heq
      subst b
      exact hp a i j hnear
    · rw [← heq]
      exact (h _).1.1


private theorem succ_on_pentagon {V : Type} {G : SimpleGraph V} {v : V}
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

/-- Disjoint simple pentagons covering all vertices provide the site
coordinates used by the extraction theorem. The indexing set `B` need
not carry any ordering. -/
theorem chart_of_factor {B V : Type} {G : SimpleGraph V}
    (base : B → V) (p : ∀ b : B, G.Walk (base b) (base b))
    (hc : ∀ b, (p b).IsCycle) (hl : ∀ b, (p b).length = 5)
    (hpartition : ∀ v, ∃! b : B, v ∈ (p b).support) :
    ∃ e : Site B ≃ V, ∀ (a : B) (i j : Port), Near i j → G.Adj (e (a,i)) (e (a,j)) := by
  let E : Site B → V := fun x => (p x.1).getVert x.2.val
  have hi : Function.Injective E := by
    rintro ⟨a,i⟩ ⟨b,j⟩ heq
    change (p a).getVert i.val = (p b).getVert j.val at heq
    have hb : a = b := (hpartition ((p a).getVert i.val)).unique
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
  have hs : Function.Surjective E := by
    intro v
    obtain ⟨a, ha, _⟩ := hpartition v
    obtain ⟨k, heq, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
    rcases Nat.eq_or_lt_of_le hk with h | h
    · refine ⟨(a, 0), ?_⟩
      change (p a).getVert 0 = v
      rw [h, (p a).getVert_length] at heq
      rwa [(p a).getVert_zero]
    · exact ⟨(a, ⟨k, by rwa [hl a] at h⟩), heq⟩
  refine ⟨Equiv.ofBijective E ⟨hi, hs⟩, ?_⟩
  rintro a i j (h|h)
  · exact succ_on_pentagon (p a) (hl a) i j h
  · exact (succ_on_pentagon (p a) (hl a) j i h).symm
end EG
