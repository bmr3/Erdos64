import Split31

/-!
# Girth31 — a terminal column forces a large degree deficit

This theorem is the graph-theoretic conclusion of the logarithmic window
argument. Its two numerical inputs are provided together by Girth31.reach.
-/

namespace Girth31
open Classical Finset StageZero Terminal31 Trails31
variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem endpoint_deficit (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {n : ℕ} (hne : 0 < xs.length) (hN : 10240*(xs.length.log2+1) ≤ n)
    (endpoint : Endpoint F xs all n) : xs.length < 3000 * deficit E xs := by
  letI : Fintype V := ⟨xs.toFinset, fun v => List.mem_toFinset.mpr (all v)⟩
  letI : Nonempty V := ⟨xs[0]⟩
  let C := Path.catalog E xs all
  obtain ⟨loss,T,L,R,hL,ratio,cols⟩ := endpoint
  have sym : ∀ u v, v ∈ nbr F u → u ∈ nbr F v :=
    fun u v h => (nbr_mem _ _ _).mpr (F.symm ((nbr_mem _ _ _).mp h))
  have hn : 1 ≤ n := by omega
  have hnn (S : Finset (Word V)) (v : V) : 0 ≤ via F S v :=
    sum_nonneg (fun w _ => weight_nonneg F w)
  have hd : deficit E xs = ∑ u, (3 - (nbr F u).card) := by
    rw [← to_univ all]
    simp only [nbr_card]
    rw [List.sum_toFinset _ nd]
    unfold deficit sumN
    congr 1
    exact List.map_congr_left (fun v _ => congrArg (fun k => 3-k) (Prune.degree_eq F nd all v).symm)
  rw [hd, ← card_eq nd all]
  apply Matrix31.deficit_lt (nbr F) sym (source F) (massAt F C n)
    (fun v u => via F (kept C n u) v) (fun v u => via F (broken C n u) v)
    (fun v u => via F (cut C n u) v) (source_pos F)
    (fun _ _ _ => hnn _ _) (mass_eq F C n)
    (fun _ _ _ => add_nonneg (hnn _ _) (hnn _ _))
  · intro u v hv
    rw [nbr_card]
    exact recurrence F C n (F.symm ((nbr_mem _ _ _).mp hv))
  · intro u
    rw [nbr_card]
    exact repetition_bound F C all hn loss u
  · intro u
    exact (cut_le_terminal F C n T u).trans (error_bound F nd all hN hL ratio cols u)

end Girth31
#print axioms Girth31.endpoint_deficit
