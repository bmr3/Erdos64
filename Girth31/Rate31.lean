import Budget31

namespace Girth31
open StageZero Finset
noncomputable section
set_option maxHeartbeats 1400000

theorem twoExp : 2 ≤ Real.exp (7/10) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 4)
  norm_num [sum_range_succ,Nat.factorial]

private theorem gainReal {a b : ℝ} {t k : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (margin : 7*(k:ℝ) ≤ 10*t*(b-a)) :
    2^k*a^t ≤ b^t := by
  have pb := ha.trans_le hab
  have aux : Real.exp (b-a) * a ≤ b := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha pb)
    have v : a/b ≤ 1 + (a-b) := (div_le_iff₀ pb).mpr (by nlinarith)
    have h1 : Real.log (a/b) ≤ -(b-a) := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (div_pos ha pb), Real.exp_neg, div_le_iff₀ pb,
      ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm] at h2
    exact h2
  calc
    _ ≤ (Real.exp (7/10))^k*a^t := by gcongr; exact twoExp
    _ ≤ (Real.exp (b-a))^t*a^t := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) aux _

structure Rate (i t A B : ℕ) : Prop where
  T : 65536 ≤ t
  den : 0 < B
  floor : 2497*B ≤ 2500*A
  room : 3859+747*(i:ℝ) ≤ 100*t*(999389/1000000 - (A:ℝ)/B)

variable {i t A B : ℕ}
theorem Rate.lower (h : Rate i t A B) : 0 < A ∧ A ≤ B ∧ 981*B ≤ 1000*A := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) h.T
  have hb := h.den
  have f := h.floor
  have e : (A:ℝ)/B ≤ 1 := by
    by_contra! gt
    have r := h.room
    nlinarith [show 0 ≤ (i:ℝ) by positivity]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < B),one_mul,Nat.cast_le] at e
  omega

theorem Rate.raise (h : Rate i t A B) (j : ℕ) (hj : j ≤ 1) :
    ∃ U W : ℕ, 0 < U ∧ 0 < W ∧ A*W ≤ U*B ∧ 986*W ≤ 1000*U ∧
      (U:ℝ)/W ≤ 999389/1000000 ∧
      4*2^(49+10*i+j)*(A*W)^t ≤ (U*B)^t ∧
      (j = 0 → Rate (i+1) (16*t) U W) := by
  have hp := h.den
  have ht : 0 < t := lt_of_lt_of_le (by decide) h.T
  have pa := h.lower.1
  let U := A*10*t+(357+70*i+7*j)*B
  let W := B*10*t
  have pu : 0 < U := by unfold U; positivity
  have pw : 0 < W := by unfold W; positivity
  have step : A*W ≤ U*B := by
    unfold W U
    rw [add_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.le_add_right _ _)
  have lower : 2497*W ≤ 2500*U := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = 2497*B*W := by ring
      _ ≤ 2500*A*W := Nat.mul_le_mul_right _ h.floor
      _ = 2500*(A*W) := by ring
      _ ≤ _ := by exact le_trans
                       (Nat.mul_le_mul_left 2500 step) (le_of_eq (by ring))
  have diff : 10*(t:ℝ)*((U:ℝ)/W-(A:ℝ)/B) = 357+70*i+7*j := by
    unfold U W
    push_cast
    field_simp
    ring
  have room := h.room
  have tu : (0:ℝ) < t := by exact_mod_cast ht
  have j1 : (j:ℝ) ≤ 1 := by exact_mod_cast hj
  have upper : (U:ℝ)/W ≤ 999389/1000000 := by
    apply le_of_mul_le_mul_left _ tu
    linarith [show 0 ≤ (i:ℝ) by positivity]
  refine ⟨U,W,pu,pw,step,by omega,upper,?_,?_⟩
  · have l : (A:ℝ)/B ≤ (U:ℝ)/W := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by exact_mod_cast step)
    have p := gainReal (k := 51+10*i+j) (t := t) (by positivity) l
      (upper.trans (by norm_num)) (by push_cast; linarith)
    rw [div_pow, div_pow] at p
    field_simp at p
    rw [show 51+10*i+j=2+(49+10*i+j) by omega, pow_add] at p
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    rw [mul_pow,mul_pow]
    linarith only [p]
  · intro ej
    refine ⟨by have := h.T; omega,pw,lower,?_⟩
    rw [ej] at diff
    push_cast at diff ⊢
    linarith [show 0 ≤ (i:ℝ) by positivity]

end
end Girth31
