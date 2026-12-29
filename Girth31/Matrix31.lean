import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Girth31 — the last-edge equations and the degree deficit

This file proves the matrix argument of Section 6 of the window proof
from the last-edge recurrence and the two error estimates (4) and (5).
The graph is represented by symmetric finite neighbor sets. All constants
are exact, and the final strict comparison is in natural numbers.
-/

namespace Matrix31
noncomputable section

open Finset

def rho : ℝ := 999424 / 1000000
def eps : ℝ := 204 / 1000000
def A : ℝ := 1335 / 1000

/-- The weight z / max(2,d-1), with truncated subtraction in the degree. -/
def t (d : ℕ) : ℝ := (1 / rho) / ((max 2 (d-1) : ℕ) : ℝ)

theorem t_pos (d : ℕ) : 0 < t d := by
  have h : 0 < max 2 (d-1) := by omega
  unfold t rho
  positivity

theorem t_le (d : ℕ) : t d ≤ 1001/2000 := by
  have hd : (2:ℝ) ≤ ((max 2 (d-1) : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 (d-1)
  unfold t rho
  rw [div_le_iff₀ (by linarith : 0 < ((max 2 (d-1) : ℕ) : ℝ))]
  linarith

theorem degree_t_le (d : ℕ) : t d * d ≤ 2 := by
  have hd : (2:ℝ) ≤ ((max 2 (d-1) : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 (d-1)
  have h : (d : ℝ) ≤ ((max 2 (d-1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : d ≤ max 2 (d-1) + 1)
  unfold t rho
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < ((max 2 (d-1) : ℕ) : ℝ))]
  linarith

theorem denomA (i j : ℕ) : 1 ≤ A * (1 - t i * t j) := by
  have h := mul_le_mul (t_le i) (t_le j) (t_pos j).le (by norm_num)
  unfold A
  linarith

theorem denom_pos (i j : ℕ) : 0 < 1 - t i * t j := by
  have h := denomA i j
  unfold A at h
  linarith

/-- The part of the diagonal independent of the neighboring weights. -/
def diag (d : ℕ) : ℝ := 1 / t d + A * eps * ((d-1 : ℕ) : ℝ)

/-- The value of the test function paired against its image at one vertex. -/
def g (d : ℕ) : ℝ := (1 + t d) * (diag d * (1 + t d) - (d:ℝ))

theorem degree_estimate (d : ℕ) : g d ≤ (3/2:ℝ) * ((3-d : ℕ) : ℝ) - 1/2000 := by
  by_cases lo : d ≤ 3
  · have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> norm_num [g, diag, t, rho, eps, A]
  have hm : max 2 (d-1) = d-1 := by omega
  have hd : (3:ℝ) ≤ ((d-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ d-1)
  have hd' : (d:ℝ) = ((d-1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : d = d-1+1)
  have tsmall : t d ≤ 334/1000 := by
    unfold t rho
    rw [hm, div_le_iff₀ (by linarith : 0 < ((d-1 : ℕ) : ℝ))]
    linarith
  have recip : 1 / t d = ((d-1 : ℕ) : ℝ) * rho := by
    unfold t
    rw [hm, one_div, inv_div, one_div, div_inv_eq_mul]
  have diag_bound : diag d * (1 + t d) - (d:ℝ) ≤ -(21/100000) * ((d-1 : ℕ) : ℝ) := by
    have hpos := t_pos d
    have hunit : 1 / t d * t d = 1 := one_div_mul_cancel hpos.ne'
    have hprod := mul_le_mul_of_nonneg_left tsmall
        (by linarith : (0:ℝ) ≤ ((d-1 : ℕ) : ℝ))
    unfold rho at recip
    unfold diag A eps
    linarith only [hprod, hd, hd', hunit, recip]
  rw [show 3 - d = 0 by omega, Nat.cast_zero]
  unfold g
  have hneg : diag d * (1 + t d) - (d:ℝ) ≤ -(63/100000) := by linarith
  have hmul := mul_nonpos_of_nonneg_of_nonpos (t_pos d).le (hneg.trans (by norm_num))
  linarith

variable {V : Type*}

/-- The arc contribution includes the part of the diagonal from this arc. -/
def edge (d : V → ℕ) (x : V → ℝ) (u v : V) : ℝ :=
  (t (d v) * x u - x v) / (1 - t (d u) * t (d v))

def action (N : V → Finset V) (d : V → ℕ) (x : V → ℝ) (u : V) : ℝ :=
  diag (d u) * x u + ∑ v ∈ N u, edge d x u v

/-- Symmetry of the sum over ordered adjacent pairs. -/
theorem flip_sum [Fintype V] (N : V → Finset V)
    (sym : ∀ u v, v ∈ N u → u ∈ N v) (f : V → V → ℝ) :
    ∑ u, ∑ v ∈ N u, f v u = ∑ u, ∑ v ∈ N u, f u v := by
  classical
  calc
    _ = ∑ u, ∑ v, if v ∈ N u then f v u else 0 := by
      exact sum_congr rfl (fun u _ => (Fintype.sum_ite_mem (N u) (fun v => f v u)).symm)
    _ = ∑ v, ∑ u, if u ∈ N v then f v u else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      by_cases h : v ∈ N u
      · rw [if_pos h, if_pos (sym u v h)]
      · rw [if_neg h, if_neg (mt (sym v u) h)]
    _ = _ := by exact sum_congr rfl (fun v _ => Fintype.sum_ite_mem (N v) (f v))

/-- Complete a square on the two orientations of an edge. -/
theorem edge_square (d : V → ℕ) (x y : V → ℝ) (hx : ∀ u, 0 < x u) (u v : V) :
    0 ≤ (y u * edge d y u v - y u ^ 2 / x u * edge d x u v) +
          (y v * edge d y v u - y v ^ 2 / x v * edge d x v u) := by
  have hu := hx u
  have hv := hx v
  have hD := denom_pos (d u) (d v)
  have h : 0 ≤ (y u * x v - y v * x u)^2 /
      (x u * x v * (1 - t (d u) * t (d v))) :=
    div_nonneg (sq_nonneg _) (mul_pos (mul_pos hu hv) hD).le
  refine le_of_le_of_eq h ?_
  unfold edge
  rw [mul_comm (t (d v)) (t (d u))]
  field_simp
  ring

/-- A positive vector whose image is positive gives a positive quadratic
form on every positive test vector. This is the needed instance of
the ground-state transform, with each unordered edge counted twice. -/
theorem quadratic_pos [Fintype V] [Nonempty V] (N : V → Finset V)
    (sym : ∀ u v, v ∈ N u → u ∈ N v) (d : V → ℕ) (x y : V → ℝ)
    (hx : ∀ u, 0 < x u) (hy : ∀ u, 0 < y u)
    (hJ : ∀ u, 0 < action N d x u) :
    0 < ∑ u, y u * action N d y u := by
  let f := fun u v => y u * edge d y u v - y u^2 / x u * edge d x u v
  have hs : 0 ≤ ∑ u, ∑ v ∈ N u, (f u v + f v u) :=
    sum_nonneg (fun u _ => sum_nonneg (fun v _ => edge_square d x y hx u v))
  simp only [sum_add_distrib] at hs
  rw [flip_sum N sym f] at hs
  have hs' : 0 ≤ ∑ u, ∑ v ∈ N u, f u v := by linarith only [hs]
  have hp : 0 < ∑ u, y u^2 / x u * action N d x u := by
    apply sum_pos _ univ_nonempty
    intro u _
    exact mul_pos (div_pos (pow_pos (hy u) 2) (hx u)) (hJ u)
  refine lt_of_lt_of_eq (add_pos_of_pos_of_nonneg hp hs') ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have h := hx u
  unfold action
  dsimp only [f]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  field_simp
  ring

/-- Elimination of the reversed last edge. The error on the reverse
orientation has the favorable sign and may be discarded. -/
theorem last_edge (i j : ℕ) (ai aj hij hji cij cji : ℝ)
    (hij' : hij = t i * (ai - hji) - cij)
    (hji' : hji = t j * (aj - hij) - cji)
    (ci : 0 ≤ cij) (cj : 0 ≤ cji) :
    -hji - A * cji ≤ (t j * (t i * ai) - t j * aj) / (1 - t i * t j) := by
  rw [le_div_iff₀ (denom_pos i j)]
  rw [hij'] at hji'
  have h₁ := mul_le_mul_of_nonneg_right (denomA i j) cj
  have h₂ := mul_nonneg (t_pos j).le ci
  linarith only [h₁, h₂, hji']

/-- A scalar bound for the two sums of errors at a vertex. -/
theorem error_margin (d : ℕ) (s a B E : ℝ) (hs : 0 < s)
    (hB : B ≤ t d * eps * ((d:ℝ) * s + ((d-1 : ℕ) : ℝ) * (a-s)))
    (hE : E ≤ 1/100 * s) :
    0 < diag d * (t d * a) - (a - s) - A * (B + E) := by
  have hunit := one_div_mul_cancel (t_pos d).ne'
  have h₁ := mul_le_mul_of_nonneg_right (degree_t_le d) hs.le
  have h₂ : 0 ≤ t d * ((d-1 : ℕ) : ℝ) * s := by
    exact mul_nonneg (mul_nonneg (t_pos d).le (Nat.cast_nonneg _)) hs.le
  have hdiag : diag d * (t d * a) = a + A * eps * ((d-1 : ℕ) : ℝ) * t d * a := by
    unfold diag
    rw [add_mul, ← mul_assoc (1 / t d), hunit, one_mul, mul_assoc _ (t d)]
  rw [hdiag]
  unfold A eps
  unfold eps at hB
  linarith only [h₁, h₂, hs, hB, hE]

/-- The edge equations and estimates (4) and (5) force a positive image. -/
theorem image_pos (N : V → Finset V)
    (sym : ∀ u v, v ∈ N u → u ∈ N v) (d : V → ℕ)
    (s a : V → ℝ) (h b e : V → V → ℝ)
    (hs : ∀ u, 0 < s u)
    (ha : ∀ u, a u = s u + ∑ v ∈ N u, h v u)
    (hcost : ∀ u v, v ∈ N u → 0 ≤ b v u + e v u)
    (hrec : ∀ u v, v ∈ N u → h v u = t (d v) * (a v - h u v) - b v u - e v u)
    (hB : ∀ u, ∑ v ∈ N u, b v u ≤
      t (d u) * eps * ((d u:ℝ) * s u + ((d u-1 : ℕ) : ℝ) * (a u-s u)))
    (hE : ∀ u, ∑ v ∈ N u, e v u ≤ 1/100 * s u) :
    ∀ u, 0 < action N d (fun v => t (d v) * a v) u := by
  intro u
  let x := fun v => t (d v) * a v
  have hl : ∑ v ∈ N u, (-h v u - A * (b v u + e v u)) ≤ ∑ v ∈ N u, edge d x u v := by
    refine sum_le_sum fun v hv => ?_
    apply last_edge (d u) (d v) (a u) (a v) (h u v) (h v u) (b u v + e u v) (b v u + e v u)
    · exact (hrec v u (sym u v hv)).trans (sub_sub _ _ _)
    · exact (hrec u v hv).trans (sub_sub _ _ _)
    · exact hcost v u (sym u v hv)
    · exact hcost u v hv
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_add_distrib] at hl
  have hp := error_margin (d u) (s u) (a u) _ _ (hs u) (hB u) (hE u)
  change 0 < diag (d u) * (t (d u) * a u) + ∑ v ∈ N u, edge d x u v
  linarith only [hp, hl, ha u]

/-- Evaluate each oriented edge on the special vector y = 1 + t. -/
theorem test_edge (d : V → ℕ) (u v : V) :
    edge d (fun w => 1 + t (d w)) u v = -1 := by
  unfold edge
  rw [div_eq_iff (denom_pos _ _).ne']
  ring

/-- A positive vector with positive image forces excess total deficit. -/
theorem deficit_of_positive [Fintype V] [Nonempty V] (N : V → Finset V)
    (sym : ∀ u v, v ∈ N u → u ∈ N v) (x : V → ℝ)
    (hx : ∀ u, 0 < x u)
    (hJ : ∀ u, 0 < action N (fun v => (N v).card) x u) :
    Fintype.card V < 3000 * ∑ u, (3 - (N u).card) := by
  let d := fun v => (N v).card
  let y := fun v => 1 + t (d v)
  have hy : ∀ v, 0 < y v := fun v => add_pos zero_lt_one (t_pos _)
  have hq := quadratic_pos N sym d x y hx hy hJ
  have heq : ∀ u, y u * action N d y u = g (d u) := by
    intro u
    unfold action g
    dsimp only [y]
    simp only [test_edge, sum_const, nsmul_eq_mul, mul_neg, mul_one, sub_eq_add_neg]
    rfl
  have hgt : 0 < ∑ u, ((3/2:ℝ) * ((3-d u : ℕ) : ℝ) - 1/2000) := by
    exact lt_of_lt_of_le hq (sum_le_sum fun u _ => (heq u).le.trans (degree_estimate _))
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hgt
  have hreal : (Fintype.card V : ℝ) < 3000 * ∑ u, ((3-d u : ℕ) : ℝ) := by linarith
  exact_mod_cast hreal

/-- Section 6. For a finite nonempty graph, if the retained masses satisfy
the edge recurrence and the two error estimates then the total deficit
strictly exceeds the threshold in Theorem 1. No constraint on the maximum
degree, on the minimum degree or on the order is used in this step. -/
theorem deficit_lt [Fintype V] [Nonempty V] (N : V → Finset V)
    (sym : ∀ u v, v ∈ N u → u ∈ N v)
    (s a : V → ℝ) (h b e : V → V → ℝ)
    (hs : ∀ u, 0 < s u)
    (hh : ∀ u v, v ∈ N u → 0 ≤ h v u)
    (ha : ∀ u, a u = s u + ∑ v ∈ N u, h v u)
    (hcost : ∀ u v, v ∈ N u → 0 ≤ b v u + e v u)
    (hrec : ∀ u v, v ∈ N u →
      h v u = t (N v).card * (a v - h u v) - b v u - e v u)
    (hB : ∀ u, ∑ v ∈ N u, b v u ≤ t (N u).card * eps *
      (((N u).card:ℝ) * s u + (((N u).card-1 : ℕ) : ℝ) * (a u-s u)))
    (hE : ∀ u, ∑ v ∈ N u, e v u ≤ 1/100 * s u) :
    Fintype.card V < 3000 * ∑ u, (3 - (N u).card) := by
  let d := fun v => (N v).card
  have ha' : ∀ u, 0 < a u := by
    intro u
    rw [ha u]
    exact add_pos_of_pos_of_nonneg (hs u) (sum_nonneg (hh u))
  exact deficit_of_positive N sym (fun u => t (d u) * a u)
    (fun u => mul_pos (t_pos _) (ha' u))
    (image_pos N sym d s a h b e hs ha hcost hrec hB hE)

end
end Matrix31

#print axioms Matrix31.deficit_lt
