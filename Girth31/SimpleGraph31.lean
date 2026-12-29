import Packing31
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! # Mathlib interpretation of the Girth31 statements

The list-based graph language has exactly the same cycles, degrees and
girth tests as Mathlib. We use extended girth so that a forest has
infinite girth. The last theorems transport the robust existence result.
-/

namespace Girth31.MathlibBridge
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {k : ℕ} {x : ℕ → V}

private theorem walk (h : StageZero.Walk G.Adj x k) :
    ∃ w : G.Walk (x 0) (x k), w.length = k ∧ ∀ i, i ≤ k → w.getVert i = x i := by
  induction k generalizing x with
  | zero =>
    refine ⟨.nil,rfl,?_⟩
    intro i hi
    rw [show i = 0 by omega,Walk.getVert_zero]
  | succ k ih =>
    obtain ⟨w,len,vert⟩ := ih (x := fun i => x (i+1)) (fun i hi => h (i+1) (by omega))
    refine ⟨.cons (h 0 (by omega)) w,by rw [Walk.length_cons,len],?_⟩
    intro i hi
    cases i with
    | zero => exact Walk.getVert_zero _
    | succ i => rw [Walk.getVert_cons_succ]; exact vert i (by omega)

theorem cycleOfSimple (h : Simple G.Adj k x) :
    ∃ w : G.Walk (x 0) (x 0), w.IsCycle ∧ w.length = k ∧
      ∀ i, i ≤ k → w.getVert i = x i := by
  obtain ⟨hk,hx,close,inj⟩ := h
  obtain ⟨p,len,vert⟩ := walk hx
  let w := p.copy rfl close.symm
  have wl : w.length = k := (Walk.length_copy ..).trans len
  have wv (i) (hi : i ≤ k) : w.getVert i = x i := (Walk.getVert_copy ..).trans (vert i hi)
  refine ⟨w,?_,wl,wv⟩
  have tl := Walk.length_tail_add_one (p := w)
    (Walk.not_nil_iff_lt_length.mpr (by omega))
  rw [Walk.isCycle_iff_isPath_tail_and_le_length,← Walk.IsPath.getVert_injOn_iff]
  refine ⟨?_,by omega⟩
  have apart (i j : ℕ) (lt : i < j) (hj : j ≤ w.tail.length) :
      w.tail.getVert i ≠ w.tail.getVert j := by
    rw [Walk.getVert_tail,Walk.getVert_tail,wv _ (by omega),wv _ (by omega)]
    by_cases e : j+1 = k
    · rw [e,←close]
      exact (inj 0 (i+1) (by omega) (by omega)).symm
    · exact inj _ _ (by omega) (by omega)
  intro i hi j hj eq
  change i ≤ w.tail.length at hi
  change j ≤ w.tail.length at hj
  exact le_antisymm (le_of_not_gt fun lt => apart _ _ lt hi eq.symm)
    (le_of_not_gt fun lt => apart _ _ lt hj eq)

theorem cycle_iff (G : SimpleGraph V) (k : ℕ) :
    StageZero.Cycle G.Adj k ↔ ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = k := by
  constructor
  · rintro ⟨hk,x,hx,close,inj⟩
    obtain ⟨w,c,l,_⟩ := cycleOfSimple (G := G) (x := x) ⟨hk,hx,close,inj⟩
    exact ⟨_,w,c,l⟩
  · rintro ⟨a,w,c,rfl⟩
    refine ⟨c.three_le_length,w.getVert,fun _ hi => w.adj_getVert_succ hi,
      w.getVert_zero.trans w.getVert_length.symm,?_⟩
    intro i j hi hj eq
    have e := c.getVert_injOn' (x₁ := i) (x₂ := j)
      (by simp only [Set.mem_setOf_eq]; omega) (by simp only [Set.mem_setOf_eq]; omega) eq
    omega

theorem high_iff (G : SimpleGraph V) (k : ℕ) :
    StageZero.High G.Adj k ↔ ((k+1 : ℕ) : ℕ∞) ≤ G.egirth := by
  rw [le_egirth]
  constructor
  · intro high a w c
    apply ENat.coe_le_coe.mpr
    exact Nat.lt_of_not_ge fun le => high _ le ((cycle_iff G _).mpr ⟨a,w,c,rfl⟩)
  · intro ge i hi h
    obtain ⟨a,w,c,rfl⟩ := (cycle_iff G i).mp h
    have := ENat.coe_le_coe.mp (ge a w c)
    omega

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_eq {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (v : V) :
    StageZero.Prune.localDegree G.Adj xs v = G.degree v := by
  classical
  let F := StageZero.Frame.ofList (E := G.Adj) xs all (fun {_ _} h => G.symm h) G.loopless.irrefl
  have e : (F.nbr v).toFinset = G.neighborFinset v := by
    ext u
    rw [List.mem_toFinset,F.mem,G.mem_neighborFinset]
  rw [← StageZero.Prune.degree_eq F nd all,StageZero.degree,← List.toFinset_card_of_nodup (F.nd v),
      e,G.card_neighborFinset_eq_degree]

theorem deficit_eq {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs) :
    deficit G.Adj xs = ∑ v, (3 - G.degree v) := by
  classical
  have eu : xs.toFinset = Finset.univ := by ext v; simp [all]
  unfold deficit StageZero.sumN
  rw [← List.sum_toFinset _ nd,eu]
  exact Finset.sum_congr rfl fun v _ => congrArg (fun n => 3 - n) (degree_eq G nd all v)

variable [Nonempty V]

/-- The full degree-deficit formulation, with the exact dyadic cutoff. -/
theorem robust (r : ∀ xs : List V, xs.Nodup → (∀ v, v ∈ xs) →
      0 < xs.length → Robust xs (cap xs.length))
    (g : 29 ≤ G.egirth)
    (nc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 30)
    (low : 3000 * (∑ v, (3 - G.degree v)) ≤ Fintype.card V) :
    ∃ (e : ℕ) (a : V) (w : G.Walk a a),
      2 ≤ e ∧ 2^e ≤ cap (Fintype.card V) ∧ w.IsCycle ∧ w.length = 2^e := by
  let xs := (Finset.univ : Finset V).toList
  have nd : xs.Nodup := Finset.nodup_toList _
  have all (v) : v ∈ xs := Finset.mem_toList.mpr (Finset.mem_univ v)
  have len : xs.length = Fintype.card V := Finset.length_toList _
  have hn : 0 < xs.length := len.symm ▸ Fintype.card_pos
  have no : ¬ StageZero.Cycle G.Adj 30 := by
    intro h
    obtain ⟨a,w,c,hw⟩ := (cycle_iff G 30).mp h
    exact nc a w c hw
  have high : StageZero.High G.Adj 28 := (high_iff G 28).mpr g
  have d : 3000 * deficit G.Adj xs ≤ xs.length := by
    rw [deficit_eq G nd all,len]; exact low
  obtain ⟨e,ge,le,c⟩ := r xs nd all hn G.Adj (fun {_ _} h => G.symm h) G.loopless.irrefl high no d
  obtain ⟨a,w,c,hw⟩ := (cycle_iff G _).mp c
  rw [len] at le
  exact ⟨e,a,w,ge,le,c,hw⟩

/-- The minimum-degree form in the standard SimpleGraph vocabulary. -/
theorem main (r : ∀ xs : List V, xs.Nodup → (∀ v, v ∈ xs) →
      0 < xs.length → Robust xs (cap xs.length))
    (minimum : 3 ≤ G.minDegree) (g : 31 ≤ G.egirth) :
    ∃ (e : ℕ) (a : V) (w : G.Walk a a),
      2 ≤ e ∧ 2^e < 40960 * ((Fintype.card V).log2 + 1) ∧ w.IsCycle ∧ w.length = 2^e := by
  have no (a : V) (w : G.Walk a a) (c : w.IsCycle) (h : w.length = 30) : False := by
    have h' : (31 : ℕ∞) ≤ w.length := g.trans (egirth_le_length c)
    rw [h] at h'
    exact (by decide : ¬ ((31:ℕ∞) ≤ ((30:ℕ):ℕ∞))) h'
  have low : 3000 * (∑ v, (3 - G.degree v)) ≤ Fintype.card V := by
    have h (v : V) : 3 - G.degree v = 0 :=
      Nat.sub_eq_zero_of_le (minimum.trans (G.minDegree_le_degree v))
    simp [h]
  obtain ⟨e,a,w,ge,le,c,hw⟩ := robust G r (le_trans (by decide : (29:ℕ∞) ≤ 31) g) no low
  exact ⟨e,a,w,ge,le.trans_lt (cap_lt _),c,hw⟩

end Girth31.MathlibBridge
