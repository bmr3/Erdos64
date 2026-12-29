import Collision31
import Comparison31
import Mathlib.Tactic.FieldSimp

/-! # Real form of the missing-cycle bound
The discrete inequality is valid on every positive integer grid.
Round upward on a common grid and remove the rounding using continuity.
-/

namespace Girth31.Collision
open StageZero Comparison31 Filter Topology
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {k : ℕ} {r : Row}

private theorem continuous_bound (r : Row) (k : ℕ) :
    Continuous (fun ε : ℝ => (r (k-2) + ε) + 2 * collision (fun i => r i + ε) k) := by
  apply Continuous.add (continuous_const.add continuous_id)
  apply Continuous.mul continuous_const
  unfold collision
  generalize Finset.range k = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    apply Continuous.add _ ih
    by_cases small : 17 ≤ i ∧ i+17 ≤ k
    · simp only [if_pos small]
      exact (continuous_const.mul (continuous_const.add continuous_id)).mul
        (continuous_const.add continuous_id)
    · simp only [if_neg small]
      exact continuous_const

private theorem weight_eq (u : ℕ → ℕ) (k : ℕ) (L : ℕ) (hL : 0 < L) :
    (sumN (lengths 16 k) (fun q => q*u (k-q)*u q) : ℝ) =
      (L:ℝ)^2 * collision (fun q => (u q:ℝ)/L) k := by
  have l : 0 < (L:ℝ) := by exact_mod_cast hL
  unfold lengths collision
  rw [sn_filter,sumN,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases a : 17 ≤ q ∧ q+17 ≤ k
  · simp only [decide_eq_true_eq,if_pos (by omega : 16 < q ∧ 16 < k-q),if_pos a,Nat.cast_mul]
    field_simp
  · simp only [decide_eq_true_eq,if_neg (by omega : ¬(16 < q ∧ 16 < k-q)),if_neg a,
      Nat.cast_zero,mul_zero]

private theorem weighted_mono {x y : Row} (nn : ∀ i, 0 ≤ x i) (xy : ∀ i, x i ≤ y i)
    (k : ℕ) : collision x k ≤ collision y k := by
  unfold collision
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (xy i) (Nat.cast_nonneg _))
      (xy _) (nn _) (mul_nonneg (Nat.cast_nonneg _) ((nn i).trans (xy i)))
  · exact le_rfl

theorem realBound (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 28) (large : 64 ≤ k) (absent : ¬ Cycle E k)
    (exactRad : ∀ j : ℕ, 0 < j → ∀ L R : ℕ, 0 < L →
      ((powerRadius F xs all j).upper L R ↔ (L:ℝ) * r j ≤ (R:ℝ)))
    (nn : ∀ j, 0 ≤ r j) :
    2 * r k ≤ r (k-2) + 2 * collision r k := by
  let f (ε : ℝ) := (r (k-2) + ε) + 2 * collision (fun i => r i + ε) k
  have cont : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ((continuous_bound r k).tendsto 0).mono_left nhdsWithin_le_nhds
  have aux : 2 * r k ≤ f 0 := by
    apply ge_of_tendsto cont
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    let L := n+1
    have hp : 0 < L := Nat.succ_pos _
    have pos : 0 < (L:ℝ) := by exact_mod_cast hp
    have gridSize : 1/(L:ℝ) < ε := by simpa only [L,Nat.cast_add,Nat.cast_one] using hn
    let u (j : ℕ) := ⌈(L:ℝ) * r j⌉₊
    let z (j : ℕ) := (u j:ℝ)/L
    have step (j : ℕ) (hj : 0 < j) (_ : j < k) :
        (powerRadius F xs all j).upper L (u j) :=
      (exactRad j hj L _ hp).mpr (Nat.le_ceil _)
    have h := (exactRad k (by omega) (2*L*L) _ (by positivity)).mp
      (grid F nd all g large absent u step)
    rw [Nat.cast_add,Nat.cast_mul L,Nat.cast_mul 2,weight_eq u k L hp] at h
    push_cast at h
    have small (j : ℕ) : z j ≤ r j + ε := by
      calc
        z j ≤ ((L:ℝ)*r j+1) / L := div_le_div_of_nonneg_right
          (Nat.ceil_lt_add_one (mul_nonneg pos.le (nn _))).le pos.le
        _ = r j + 1 / (L:ℝ) := by field_simp
        _ ≤ _ := add_le_add (le_refl _) gridSize.le
    calc
      2 * r k ≤ z (k-2) + 2 * collision z k := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
        calc
          _ = 2*(L:ℝ)*L * r k := by ring
          _ ≤ _ := h
          _ = _ := by unfold z; field_simp
      _ ≤ f ε := add_le_add (small _) (mul_le_mul_of_nonneg_left
        (weighted_mono (x := z) (fun j => by unfold z; positivity) small k) (by norm_num))
  simpa only [f,add_zero] using aux

end
end Girth31.Collision
