import Moments31
import WalkTable31
import Mathlib.Tactic.LinearCombination

/-!
# Interpolation for simple return bounds
A signed probe is tested at a missing even moment. The quadratic comparison
uses the maximizer of the resulting concave scalar quadratic. This avoids
division by a possibly zero second radius.
-/
namespace Comparison31
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem quadratic {A B X : ℝ} (ha : 0 < A)
    (bound : ∀ t : ℝ, 0 ≤ t → 2*t*X ≤ A*t^2+B) :
    X ≤ √(A*B) := by
  by_cases le : X ≤ 0
  · exact le.trans (Real.sqrt_nonneg _)
  have hx : 0 < X := lt_of_not_ge le
  have L := bound (X/A) (by positivity)
  field_simp at L
  apply Real.le_sqrt_of_sq_le
  linarith only [L]

private theorem scaleErr {m j : ℕ} (hj : j+2 ≤ m) :
    2^(m-j)*err m j =
      4*(if j ≤ 6 then ((m+j-15:ℕ):ℝ) else 6*((m-j:ℕ):ℝ)) := by
  unfold err
  rw [show (2:ℝ)^(m-j) = 2^(m-j-2)*4 by
    rw [show (4:ℝ)=2^2 by norm_num, ← pow_add, show m-j-2+2=m-j by omega]]
  field_simp

namespace RootBounds
variable {A : Dynamics E} {test : E → Prop} {C R : Row}
variable (h : RootBounds A test C R) {x : E}

include h
private theorem shortProbe (hx : test x) {m j : ℕ}
    (hm : 17 ≤ m) (hj : 1 ≤ j) (lo : j+2 ≤ m) (small : j ≤ 6)
    (t : ℝ) (ht : 0 ≤ t) :
    -(err m j*t^2 + extra C m j + 2*t*offset m j) ≤
      A.F (A.X x (2*j)-t • x) (m-j) := by
  let u := A.X x (2*j)-t • x
  let b := 15-2*j
  have hb : 2 ≤ b := by unfold b; omega
  have vanish : A.F u b = 0 := by
    unfold u b
    rw [A.F_sub x _ _ (by omega), h.F_zero hx (by omega) (by omega),
      h.F_zero hx (by omega) (by omega), h.F_zero hx (by omega) (by omega)]
    ring
  have L := A.moments u b (m-j) hb (by unfold b; omega)
  rw [vanish, mul_zero, show m-j-b = m+j-15 by unfold b; omega] at L
  have H := mul_le_mul_of_nonneg_left (h.signedShort hx j hj small t ht)
    (by positivity : (0:ℝ) ≤ 2*((m+j-15:ℕ):ℝ))
  have s := scaleErr lo
  rw [if_pos small] at s
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(m-j))
  have separate : 2^(m-j)*(err m j*t^2 + extra C m j + 2*t*offset m j) =
      2*((m+j-15:ℕ):ℝ)*(2*(1/2^(2*j)+t^2) + (if j=1 then t else 0)) := by
    unfold extra offset
    rw [if_pos small]
    by_cases eq : j=1
    · rw [if_pos eq, if_pos eq]
      linear_combination (t^2 + 1/2^(2*j) + t/2)*s
    · rw [if_neg eq, if_neg eq]
      linear_combination (t^2 + 1/2^(2*j))*s
  rw [mul_neg, separate]
  unfold u at L
  linarith only [L,H]

private theorem longProbe (hx : test x) {m j : ℕ}
    (lo : j+2 ≤ m) (hi : m+j ≤ 2048) (large : ¬ j ≤ 6) (t : ℝ) (ht : 0 ≤ t) :
    -(err m j*t^2 + extra C m j + 2*t*offset m j) ≤
      A.F (A.X x (2*j)-t • x) (m-j) := by
  let u := A.X x (2*j)-t • x
  have size : ‖u‖^2 ≤ C (2*j)^2 + t^2 := by
    have p := h.nonneg x hx (2*j) 0
    rw [A.X_zero] at p
    unfold u
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht, h.unit x hx]
    linarith only [mul_nonneg ht p, pow_le_pow_left₀ (norm_nonneg _) (h.column x hx (2*j) (by omega)) 2]
  have L := A.moments u 2 (m-j) le_rfl (by omega)
  have H := mul_le_mul_of_nonneg_left (A.gap_coarse u)
    (by positivity : (0:ℝ) ≤ 2*((m-j-2:ℕ):ℝ))
  have U := (abs_le.mp (A.F_le u 2)).1
  rw [Nat.cast_sub (show 2 ≤ m-j by omega), Nat.cast_ofNat] at H L
  have V := mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ 24*((m-j:ℕ):ℝ))
  have s := scaleErr lo
  rw [if_neg large] at s
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(m-j))
  have separate : 2^(m-j)*(err m j*t^2 + extra C m j + 2*t*offset m j) =
      24*((m-j:ℕ):ℝ)*(C (2*j)^2 + t^2) := by
    unfold extra offset
    rw [if_neg large, if_neg (show j ≠ 1 by omega)]
    linear_combination (t^2 + C (2*j)^2)*s
  rw [mul_neg, separate]
  change _ ≤ _ * A.F u (m-j)
  linarith only [L,H,U,V,sq_nonneg ‖u‖]

/-- The two interpolation rules (4) and (5), including the exceptional
cross term when the shift equals two. -/
theorem interpolation (m j : ℕ) (hm : 17 ≤ m) (hj : 1 ≤ j)
    (lo : j+2 ≤ m) (hi : m+j ≤ 2048) : Interpolates C R m j := by
  unfold Interpolates
  apply h.supR _ (by omega) (by omega)
  intro x hx
  apply sub_le_iff_le_add.mp
  apply quadratic (add_pos_of_nonneg_of_pos (h.Rnonneg _) (err_pos hm lo))
  intro t ht
  have U : -(err m j*t^2 + extra C m j + 2*t*offset m j) ≤
      A.F (A.X x (2*j)-t • x) (m-j) := by
    by_cases small : j ≤ 6
    · exact h.shortProbe hx hm hj lo small t ht
    exact h.longProbe hx lo hi small t ht
  rw [A.F_sub x _ _ (by omega), show m-j+2*j = m+j by omega, show m-j+j=m by omega] at U
  unfold Dynamics.F at U
  have L := h.radius x hx (2*(m+j)) (by omega) (by omega)
  have M := h.radius x hx (2*(m-j)) (by omega) (by omega)
  linarith only [U,L,mul_le_mul_of_nonneg_left M (sq_nonneg t)]

end RootBounds
end
end Comparison31
#print axioms Comparison31.RootBounds.interpolation
