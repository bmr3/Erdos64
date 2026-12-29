import SimpleGraph31

/-! # Transport of the packing theorems to Mathlib
The family is indexed by a finite ordinal. The cycles are disjoint as
sets of undirected edges, and at maximum degree three as vertex lists.
-/

namespace Girth31.MathlibBridge
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {k : ℕ} {x : ℕ → V}

theorem uses_iff {a : V} (w : G.Walk a a) (len : w.length = k)
    (vert : ∀ i, i ≤ k → w.getVert i = x i) (u v : V) :
    Uses k x u v ↔ s(u,v) ∈ w.edgeSet := by
  rw [Walk.mem_edgeSet,Walk.edges,List.mem_map]
  constructor
  · rintro ⟨i,hi,h⟩
    have idart : i < w.darts.length := by rw [w.length_darts,len]; exact hi
    refine ⟨w.darts[i],List.getElem_mem idart,?_⟩
    rw [Walk.darts_getElem_eq_getVert i idart,Dart.edge_mk,vert _ (by omega),vert _ hi,
      Sym2.mk_eq_mk_iff]
    simpa only [Prod.swap_prod_mk,Prod.mk.injEq] using h
  · rintro ⟨d,hd,eq⟩
    obtain ⟨i,idart,rfl⟩ := List.mem_iff_getElem.mp hd
    have hi : i < k := by rw [w.length_darts,len] at idart; exact idart
    rw [Walk.darts_getElem_eq_getVert i idart,Dart.edge_mk,vert _ (by omega),vert _ hi,
      Sym2.mk_eq_mk_iff] at eq
    exact ⟨i,hi,by simpa only [Prod.swap_prod_mk,Prod.mk.injEq] using eq⟩

private theorem supportIndex {a v : V} (w : G.Walk a a)
    (len : w.length = k) (vert : ∀ i, i ≤ k → w.getVert i = x i)
    (pos : 0 < k) (hv : v ∈ w.support) : ∃ i, i < k ∧ x i = v := by
  obtain ⟨i,e,h⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  by_cases hi : i < k
  · exact ⟨i,hi,(vert i hi.le).symm.trans e⟩
  · rw [show i = w.length by omega,w.getVert_length] at e
    exact ⟨0,pos,(vert _ (Nat.zero_le _)).symm.trans (w.getVert_zero.trans e)⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Family (k m : ℕ) : Prop :=
  ∃ (a : Fin m → V) (w : ∀ i, G.Walk (a i) (a i)),
    (∀ i, (w i).IsCycle ∧ (w i).length = k) ∧
    Pairwise (fun i j => Disjoint (w i).edgeSet (w j).edgeSet) ∧
    ((∀ v, G.degree v ≤ 3) →
      Pairwise (fun i j => (w i).support.Disjoint (w j).support))

theorem family {p : List (ℕ → V)} (pack : Packing G.Adj k p) : Family G k p.length := by
  have witness (i : Fin p.length) := cycleOfSimple (G := G) (pack.1 (p.get i) (p.get_mem i))
  let w (i : Fin p.length) := Classical.choose (witness i)
  have spec (i : Fin p.length) :
      (w i).IsCycle ∧ (w i).length = k ∧ ∀ t, t ≤ k → (w i).getVert t = p.get i t :=
    Classical.choose_spec (witness i)
  refine ⟨fun i => p.get i 0,w,fun i => ⟨(spec i).1,(spec i).2.1⟩,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro hi hj
      have a := (uses_iff _ (spec i).2.1 (spec i).2.2 u v).mpr hi
      have b := (uses_iff _ (spec j).2.1 (spec j).2.2 u v).mpr hj
      rcases lt_or_gt_of_ne ne with h|h
      · exact List.pairwise_iff_get.mp pack.2 i j h u v a b
      · exact List.pairwise_iff_get.mp pack.2 j i h u v b a
  · intro deg i j ne
    let xs := (Finset.univ : Finset V).toList
    have nd : xs.Nodup := Finset.nodup_toList _
    have all (v) : v ∈ xs := Finset.mem_toList.mpr (Finset.mem_univ v)
    have vd := pack.vertexDisjoint all (fun {_ _} h => G.symm h)
      (fun v => (degree_eq G nd all v).le.trans (deg v))
    have pos : 0 < k := (spec i).2.1 ▸ Nat.lt_of_lt_of_le
      (by decide : 0 < 3) (spec i).1.three_le_length
    apply List.disjoint_left.mpr
    intro v hi hj
    obtain ⟨b,hb,eb⟩ := supportIndex _ (spec i).2.1 (spec i).2.2 pos hi
    obtain ⟨c,hc,ec⟩ := supportIndex _ (spec j).2.1 (spec j).2.2 pos hj
    rcases lt_or_gt_of_ne ne with h|h
    · exact List.pairwise_iff_get.mp vd i j h b c hb hc (eb.trans ec.symm)
    · exact List.pairwise_iff_get.mp vd j i h c b hc hb (ec.trans eb.symm)

variable [Nonempty V]

private theorem inputs (r : ∀ xs : List V, xs.Nodup → (∀ v, v ∈ xs) →
      0 < xs.length → Robust xs (cap xs.length)) (minimum : 3 ≤ G.minDegree) :
    ∃ xs : List V, xs.Nodup ∧ xs.length = Fintype.card V ∧
      (∀ v, 3 ≤ StageZero.Prune.localDegree G.Adj xs v) ∧ Robust xs (cap (Fintype.card V)) := by
  let xs := (Finset.univ : Finset V).toList
  have nd : xs.Nodup := Finset.nodup_toList _
  have all (v) : v ∈ xs := Finset.mem_toList.mpr (Finset.mem_univ v)
  have len : xs.length = Fintype.card V := Finset.length_toList _
  refine ⟨xs,nd,len,?_,?_⟩
  · intro v
    rw [degree_eq G nd all]
    exact minimum.trans (G.minDegree_le_degree v)
  · rw [← len]
    exact r xs nd all (len.symm ▸ Fintype.card_pos)

theorem dyadic (r : ∀ xs : List V, xs.Nodup → (∀ v, v ∈ xs) →
      0 < xs.length → Robust xs (cap xs.length)) (minimum : 3 ≤ G.minDegree)
    (g : 29 ≤ G.egirth)
    (nc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 30) :
    ∃ (e m : ℕ), 2 ≤ e ∧ 2^e ≤ cap (Fintype.card V) ∧
      Fintype.card V < 12000 * cap (Fintype.card V) * m ∧ Family G (2^e) m := by
  obtain ⟨xs,nd,len,mn,rb⟩ := inputs G r minimum
  have no : ¬ StageZero.Cycle G.Adj 30 := by
    intro h
    obtain ⟨a,w,c,hw⟩ := (cycle_iff G 30).mp h
    exact nc a w c hw
  obtain ⟨e,he,le,p,pp,pl⟩ := dyadicPacking (E := G.Adj) nd
    (fun {_ _} h => G.symm h) G.loopless.irrefl mn ((high_iff G 28).mpr g) no
    (by have := cap_ge (Fintype.card V); omega : 0 < cap (Fintype.card V)) rb
  rw [len] at pl
  exact ⟨e,_,he,le,pl,family G pp⟩

theorem short (r : ∀ xs : List V, xs.Nodup → (∀ v, v ∈ xs) →
      0 < xs.length → Robust xs (cap xs.length)) (minimum : 3 ≤ G.minDegree)
    (miss : ∀ e : ℕ, 2 ≤ e → 2^e ≤ cap (Fintype.card V) →
      ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 2^e) :
    ∃ (k m : ℕ), Short k ∧ Fintype.card V < 2430000*m ∧ Family G k m := by
  obtain ⟨xs,nd,len,mn,rb⟩ := inputs G r minimum
  have no (e : ℕ) (he : 2 ≤ e) (le : 2^e ≤ cap (Fintype.card V)) :
      ¬ StageZero.Cycle G.Adj (2^e) := by
    intro h
    obtain ⟨a,w,c,hw⟩ := (cycle_iff G _).mp h
    exact miss e he le a w c hw
  obtain ⟨k,hk,p,pp,pl⟩ := shortPacking (E := G.Adj) nd
    (fun {_ _} h => G.symm h) G.loopless.irrefl mn
    (by have := cap_ge (Fintype.card V); omega : 16 ≤ cap (Fintype.card V)) rb no
  rw [len] at pl
  exact ⟨k,_,hk,pl,family G pp⟩

theorem thirty (r : ∀ xs : List V, xs.Nodup → (∀ v, v ∈ xs) →
      0 < xs.length → Robust xs (cap xs.length)) (minimum : 3 ≤ G.minDegree)
    (g : 29 ≤ G.egirth)
    (miss : ∀ e : ℕ, 2 ≤ e → 2^e ≤ cap (Fintype.card V) →
      ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 2^e) :
    ∃ m : ℕ, Fintype.card V < 180000*m ∧ Family G 30 m := by
  obtain ⟨xs,nd,len,mn,rb⟩ := inputs G r minimum
  have no (e : ℕ) (he : 2 ≤ e) (le : 2^e ≤ cap (Fintype.card V)) :
      ¬ StageZero.Cycle G.Adj (2^e) := by
    intro h
    obtain ⟨a,w,c,hw⟩ := (cycle_iff G _).mp h
    exact miss e he le a w c hw
  obtain ⟨p,pp,pl⟩ := thirtyPacking (E := G.Adj) nd
    (fun {_ _} h => G.symm h) G.loopless.irrefl mn ((high_iff G 28).mpr g) rb no
  rw [len] at pl
  exact ⟨_,pl,family G pp⟩

end Girth31.MathlibBridge
