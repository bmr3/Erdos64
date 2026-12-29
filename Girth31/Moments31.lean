import Dynamics31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Sqrt

/-! Signed vector estimates for the real oriented-edge dynamics. -/
namespace Comparison31
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Dynamics
variable (A : Dynamics E)

def F (x : E) (i : ℕ) := A.f x (2*i)
def Y (x : E) (i : ℕ) := A.X x i - (1/2:ℝ) • A.X x (i-2)
def gap (x : E) (i : ℕ) := 4*‖A.Y x i‖^2 - 2*A.F x i + A.F x (i-1)

@[simp] theorem X_zero (x : E) : A.X x 0 = x := rfl
theorem X_succ (x : E) (i : ℕ) : A.X x (i+1) = A.P (A.X x i) :=
  Function.iterate_succ_apply' _ _ _
theorem X_add (x : E) (i j : ℕ) : A.X (A.X x i) j = A.X x (i+j) := by
  unfold X
  rw [add_comm, Function.iterate_add_apply]

theorem X_sub (x y : E) (t : ℝ) (i : ℕ) :
    A.X (x-t • y) i = A.X x i - t • A.X y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [X_succ, ih, map_sub, map_smul, X_succ, X_succ]

theorem X_le (x : E) (i : ℕ) : ‖A.X x i‖ ≤ ‖x‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [X_succ]; exact (A.contract _).trans ih

theorem pair (x : E) (p q : ℕ) : ⟪A.X x p, A.J (A.X x q)⟫ = A.f x (p+q+1) := by
  induction p generalizing q with
  | zero => simp [f]
  | succ p ih =>
    rw [X_succ, A.rev_adjoint, ←X_succ, ih, show p+1+q+1 = p+(q+1)+1 by omega]

theorem pair_le (x y : E) : ⟪x, A.J y⟫ ≤ ‖x‖*‖y‖ :=
  (le_abs_self _).trans (by simpa only [A.rev_iso] using abs_real_inner_le_norm x (A.J y))

theorem F_le (x : E) (i : ℕ) : |A.F x i| ≤ ‖x‖^2 := by
  unfold F f
  apply (abs_real_inner_le_norm _ _).trans
  rw [A.rev_iso, sq]
  exact mul_le_mul_of_nonneg_left (A.X_le x _) (norm_nonneg _)

/-- A use of the probe combination at shift 2j. No sign restriction on t. -/
theorem F_sub (x : E) (i j : ℕ) (hi : 1 ≤ i) (t : ℝ) :
    A.F (A.X x (2*j) - t • x) i =
      A.F x (i+2*j) - 2*t*A.F x (i+j) + t^2*A.F x i := by
  let q := 2*i-1
  have a : ⟪x, A.J (A.X x (2*j+q))⟫ = A.F x (i+j) := by
    unfold F f
    rw [show 2*j+q = 2*(i+j)-1 by unfold q; omega]
  change ⟪_ - _, A.J (A.X _ q)⟫ = _
  rw [X_sub, X_add, map_sub, map_smul, inner_sub_left, real_inner_smul_left,
    inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    pair, pair, a]
  rw [show 2*j+(2*j+q)+1 = 2*(i+2*j) by unfold q; omega,
    show 2*j+q+1 = 2*(i+j) by unfold q; omega]
  unfold F f q
  ring

theorem basic (x : E) (i : ℕ) (hi : 1 ≤ i) :
    2*‖A.X x i‖^2 ≤ ‖A.X x (i-1)‖^2 + A.F x i := by
  have step := A.step (A.X x (i-1))
  rw [←X_succ, Nat.sub_add_cancel hi, pair, show i-1+i+1=2*i by omega] at step
  exact step

theorem P_Y (x : E) (i : ℕ) (hi : 2 ≤ i) : A.P (A.Y x i) = A.Y x (i+1) := by
  unfold Y
  rw [map_sub, map_smul, ← X_succ, ← X_succ, show i-2+1 = i+1-2 by omega]

theorem gap_step (x : E) (i : ℕ) (hi : 2 ≤ i) :
    2*A.gap x (i+1) ≤ A.gap x i := by
  have step := A.step (A.Y x i)
  rw [A.P_Y _ _ hi] at step
  have cross : ⟪A.Y x i, A.J (A.Y x (i+1))⟫ =
      A.F x (i+1) - A.F x i + A.F x (i-1)/4 := by
    unfold Y F
    rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left,
      inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      pair, pair, pair, pair]
    rw [show i+(i+1)+1 = 2*(i+1) by omega, show i+(i+1-2)+1 = 2*i by omega,
      show i-2+(i+1)+1 = 2*i by omega, show i-2+(i+1-2)+1 = 2*(i-1) by omega]
    ring
  rw [cross] at step
  unfold gap
  rw [Nat.add_sub_cancel]
  linarith only [step]

theorem decay (x : E) (i : ℕ) (hi : 2 ≤ i) :
    2^i*A.gap x i ≤ 4*A.gap x 2 := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (A.gap_step x i hi) (by positivity)).trans ih

/-- The real signed-moment inequality, with the powers of two cleared. -/
theorem moments (x : E) (b y : ℕ) (hb : 2 ≤ b) (hy : b ≤ y) :
    2^b*A.F x b ≤ 2^y*A.F x y + 2*((y-b:ℕ):ℝ)*A.gap x 2 := by
  induction y, hy using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have d := A.decay x (i+1) (by omega)
    have s := sq_nonneg ‖A.Y x (i+1)‖
    unfold gap at d
    rw [pow_succ, Nat.add_sub_cancel] at d
    rw [pow_succ, show i+1-b = i-b+1 by omega, Nat.cast_add, Nat.cast_one]
    unfold gap at ih ⊢
    linarith only [d, ih, mul_nonneg (pow_pos (by norm_num : (0:ℝ)<2) i).le s]

theorem gap_coarse (x : E) : A.gap x 2 ≤ 12*‖x‖^2 := by
  have v : ‖A.Y x 2‖ ≤ ‖x‖ + (1/2)*‖x‖ := by
    unfold Y
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact add_le_add (A.X_le _ _) (mul_le_mul_of_nonneg_left (A.X_le _ _) (by norm_num))
  unfold gap
  linarith only [pow_le_pow_left₀ (norm_nonneg _) v 2, (abs_le.mp (A.F_le x 2)).1,
    (abs_le.mp (A.F_le x (2-1))).2]

end Dynamics

namespace RootBounds
variable {A : Dynamics E} {test : E → Prop} {C R : Row}
variable (h : RootBounds A test C R) {x : E}

include h
theorem F_zero (hx : test x) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 16) : A.F x i = 0 := by
  have t := h.radius x hx (2*i) (by omega) (by omega)
  rw [h.zero (2*i) (by omega) (by omega)] at t
  exact le_antisymm t (h.fpos x hx _ (by omega) (by omega))

theorem early (hx : test x) (i : ℕ) (hi : i ≤ 16) :
    2^i*‖A.X x i‖^2 ≤ 1 := by
  induction i with
  | zero => simp [h.unit x hx]
  | succ i ih =>
    have basic := A.basic x (i+1) (by omega)
    rw [h.F_zero hx (by omega) hi, Nat.add_sub_cancel, add_zero] at basic
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left basic (by positivity)).trans (ih (by omega))

theorem shortY (hx : test x) (j : ℕ) (hj : j ≤ 7) :
    ‖A.Y x (2*j+2)‖^2 ≤ 1/2/2^(2*j) := by
  unfold Dynamics.Y
  rw [Nat.add_sub_cancel, norm_sub_sq_real, real_inner_smul_right,
    show 2*j+2=2*(j+1) by omega, h.orth x hx (j+1) j (by omega) (by omega) (by omega),
    norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have s := h.early hx (2*(j+1)) (by omega)
  rw [show 2*(j+1)=2*j+2 by omega, pow_add] at s
  rw [show 2*(j+1)=2*j+2 by omega]
  field_simp
  linarith only [h.early hx (2*j) (by omega), s]

theorem gap_initial (hx : test x) : A.gap x 2 ≤ 2 := by
  unfold Dynamics.gap
  rw [h.F_zero hx (by decide) (by decide), h.F_zero hx (by decide) (by decide)]
  have s := h.shortY hx 0 (by decide)
  norm_num at s
  linarith only [s]

theorem shortCross (hx : test x) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6) :
    -(if j=1 then (1/8:ℝ) else 0) ≤ ⟪A.Y x (2*j+2), A.Y x 2⟫ := by
  unfold Dynamics.Y
  rw [Nat.add_sub_cancel, inner_sub_left, real_inner_smul_left, inner_sub_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    show 2*j+2=2*(j+1) by omega, show (2-2:ℕ) = 2*0 by decide,
    h.orth x hx (j+1) 1 (by omega) (by omega) (by omega),
    h.orth x hx (j+1) 0 (by omega) (by omega) (by omega),
    h.orth x hx j 0 (by omega) (by omega) (by omega)]
  by_cases eq : j=1
  · rw [if_pos eq, eq, real_inner_self_eq_norm_sq]
    have s := h.early hx (2*1) (by decide)
    norm_num at s ⊢
    linarith only [s]
  rw [if_neg eq, h.orth x hx j 1 (by omega) (by omega) eq]
  norm_num

theorem signedShort (hx : test x) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6)
    (t : ℝ) (ht : 0 ≤ t) :
    A.gap (A.X x (2*j)-t • x) 2 ≤
      2*(1/2^(2*j)+t^2) + (if j=1 then t else 0) := by
  let u := A.X x (2*j)-t • x
  have vanish (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) : A.F u i = 0 := by
    unfold u
    rw [A.F_sub x i j hi, h.F_zero hx (by omega) (by omega),
      h.F_zero hx (by omega) (by omega), h.F_zero hx (by omega) (by omega)]
    ring
  have y : A.Y u 2 = A.Y x (2*j+2) - t • A.Y x 2 := by
    unfold Dynamics.Y u
    rw [A.X_sub, A.X_add, Nat.add_sub_cancel, show 2-2 = (0:ℕ) by decide, A.X_zero, A.X_zero]
    simp only [smul_sub, smul_comm (1/2:ℝ) t]
    abel
  change A.gap u 2 ≤ _
  unfold Dynamics.gap
  rw [vanish 2 (by decide) (by decide), vanish (2-1) (by decide) (by decide), y,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht]
  have L := h.shortY hx j (by omega)
  have M := h.shortY hx 0 (by decide)
  norm_num at M
  have U := mul_le_mul_of_nonneg_left (h.shortCross hx j hj hj') ht
  have W := mul_le_mul_of_nonneg_left M (sq_nonneg t)
  rw [show (1:ℝ)/2/2^(2*j) = 1/2^(2*j)/2 by ring] at L
  by_cases e : j = 1
  · rw [if_pos e] at U ⊢; linarith only [L,U,W]
  · rw [if_neg e] at U ⊢; linarith only [L,U,W]

end RootBounds
end
end Comparison31
#print axioms Comparison31.Dynamics.moments
