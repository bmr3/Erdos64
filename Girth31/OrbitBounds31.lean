import Signed31

/-!
# Passing from the oriented-edge orbits to the finite certificate

The exceptional estimate at length 62 uses a supremum. Multiplying by a
positive scalar absorbs the loss from nonmaximal test vectors before taking
the supremum. This avoids assuming pointwise cancellation at different roots.
-/
namespace Comparison31
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def packet (A : Dynamics E) (x : E) : ℕ → E
  | 0 => 0
  | j+1 => packet A x j + (1/2^j : ℝ) • A.X x (2*(8-j))

namespace RootBounds
variable {A : Dynamics E} {test : E → Prop} {C R : Row}
variable (h : RootBounds A test C R) {x : E}

include h
private theorem packet_orth (hx : test x) (l j : ℕ) (le : l ≤ j) (small : j ≤ 8) :
    ⟪packet A x l, A.X x (2*(8-j))⟫ = 0 := by
  induction l with
  | zero => simp [packet]
  | succ l ih =>
    rw [packet, inner_add_left, ih (by omega), real_inner_smul_left,
      h.orth x hx (8-l) (8-j) (by omega) (by omega) (by omega)]
    ring

private theorem packet_sq (hx : test x) (j : ℕ) (small : j ≤ 9) :
    2^16*‖packet A x j‖^2 ≤ j := by
  induction j with
  | zero => simp [packet]
  | succ j ih =>
    have prev := ih (by omega)
    have term := h.early hx (2*(8-j)) (by omega)
    have term' : 2^16 * ((1/2^j)*‖A.X x (2*(8-j))‖)^2 ≤ 1 := by
      rw [show (2:ℝ)^16 = 2^(2*(8-j))*(2^j)^2 by
        rw [←pow_mul, ←pow_add, show 2*(8-j)+j*2=16 by omega]]
      field_simp
      exact term
    rw [packet, norm_add_sq_real, real_inner_smul_right,
      h.packet_orth hx j j le_rfl (by omega), norm_smul,
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/2^j), Nat.cast_add, Nat.cast_one]
    linarith only [prev, term']

omit h in
private theorem packet_tel (A : Dynamics E) (x : E) (i j : ℕ)
    (hi : 17 ≤ 2*i) (hj : j ≤ 9) (ji : j ≤ i) :
    2*‖A.X x i‖^2 ≤ (2/2^j)*‖A.X x (i-j)‖^2 +
      ⟪packet A x j, A.J (A.X x (2*i-17))⟫ := by
  induction j with
  | zero => simp [packet]
  | succ j ih =>
    have L := mul_le_mul_of_nonneg_left (A.basic x (i-j) (by omega))
      (by positivity : (0:ℝ) ≤ 1/2^j)
    apply (ih (by omega) (by omega)).trans
    rw [packet, inner_add_left, real_inner_smul_left, A.pair,
      show 2*(8-j)+(2*i-17)+1 = 2*(i-j) by omega, show i-(j+1) = i-j-1 by omega,
      pow_succ (2:ℝ) j]
    unfold Dynamics.F at L
    rw [show (2:ℝ)/(2^j*2) = 1/2^j by field_simp,
      show (2:ℝ)/2^j = 2*(1/2^j) by ring]
    linarith only [L]

private theorem supSquare {i : ℕ} (hi : i ≤ 2048) {b : ℝ} (hb : 0 ≤ b)
    (le : ∀ x, test x → 2*‖A.X x i‖^2 ≤ b) : 2*C i^2 ≤ b := by
  have t := h.supC i hi (√(b/2)) (fun x hx =>
    Real.le_sqrt_of_sq_le (by linarith only [le x hx]))
  have u := pow_le_pow_left₀ (h.Cnonneg _) t 2
  rw [Real.sq_sqrt (by positivity)] at u
  linarith only [u]

theorem refined (i l : ℕ) (_lo : 1 ≤ l) (small : l ≤ 8) (li : l < i)
    (hi : 17 ≤ 2*i) (top : 2*i-17 ≤ 2048) :
    2*C i^2 ≤ (1/2^l)*C (i-l-1)^2 + (√((l:ℝ)+1)/2^8)*C (2*i-17) := by
  have p := h.Cnonneg (2*i-17)
  apply h.supSquare (by omega) (by positivity)
  intro x hx
  apply (packet_tel A x i (l+1) hi (by omega) (by omega)).trans
  have gram := h.packet_sq hx (l+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at gram
  have rad : ‖packet A x (l+1)‖ ≤ √((l:ℝ)+1)/2^8 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [gram]
  rw [show (2:ℝ)/2^(l+1)=1/2^l by rw [pow_succ]; field_simp,
    show i-(l+1) = i-l-1 by omega]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (h.column x hx _ (by omega)) 2) (by positivity))
    ((A.pair_le _ _).trans (mul_le_mul rad (h.column x hx _ top) (norm_nonneg _) (by positivity)))

private theorem backStep (hx : test x) (j : ℕ) (lo : 46 ≤ j) (hi : j ≤ 62) :
    2*A.f x j ≤ A.f x (j-2) + 2*‖A.Y x 32‖*C (j-33) := by
  have u := (A.pair_le (A.Y x 32) (A.X x (j-33))).trans
    (mul_le_mul_of_nonneg_left (h.column x hx _ (by omega)) (norm_nonneg _))
  conv_lhs at u => unfold Dynamics.Y
  rw [inner_sub_left, real_inner_smul_left, A.pair, A.pair, show 32+(j-33)+1=j by omega,
    show 32-2+(j-33)+1=j-2 by omega] at u
  linarith only [u]

private theorem backTrack (hx : test x) (l : ℕ) (hl : l ≤ 9) :
    2^l*A.f x 62 ≤ correction C ‖A.Y x 32‖ l + A.f x (62-2*l) := by
  induction l with
  | zero => simp [correction]
  | succ l ih =>
    have p := h.backStep hx (62-2*l) (by omega) (by omega)
    rw [show 62-2*l-33 = 29-2*l by omega, show 62-2*l-2 = 62-2*(l+1) by omega] at p
    rw [correction, pow_succ]
    linarith only [ih (by omega), p]

private theorem correction_pos (l : ℕ) : 0 ≤ correction C 1 l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    have := h.Cnonneg (29-2*l)
    rw [correction]
    positivity

omit h in
private theorem correction_linear (v : ℝ) (l : ℕ) :
    correction C v l = v*correction C 1 l := by
  induction l with
  | zero => simp [correction]
  | succ l ih => rw [correction, correction, ih]; ring

private theorem Y_bound (hx : test x) {V : ℝ}
    (s : 2^32*V^2 = 2 + 2^31*collision R 64) :
    8*V*‖A.Y x 32‖ ≤ 8*V^2 + (R 62 - A.f x 62) := by
  have L := (A.decay x 32 (by decide)).trans
    (mul_le_mul_of_nonneg_left (h.gap_initial hx) (by norm_num))
  have T := h.cut 64 (by decide) (by decide) (by decide)
  have U := h.radius x hx 64 (by decide) (by decide)
  unfold Dynamics.gap Dynamics.F at L
  norm_num at L T s
  linarith only [L,T,U,s,sq_nonneg (V-‖A.Y x 32‖)]

/-- Estimate at 62. The loss from a nonmaximal test at 62 is kept on both
sides of the inequality and cancels only after taking the supremum. -/
theorem special : ∃ V : ℝ, 0 ≤ V ∧ 2^32*V^2 ≤ 2 + 2^31*collision R 64 ∧
    2^9*R 62 ≤ correction C V 9 + R 44 := by
  have cp : 0 ≤ collision R 64 := by
    unfold collision
    apply Finset.sum_nonneg
    intro q _
    split
    · have p := h.Rnonneg q
      have t := h.Rnonneg (64-q)
      positivity
    · exact le_rfl
  let V := √((2 + 2^31*collision R 64)/2^32)
  have p : 0 < V := by unfold V; positivity
  have s : 2^32*V^2 = 2 + 2^31*collision R 64 := by
    unfold V
    rw [Real.sq_sqrt (by positivity)]
    ring
  refine ⟨V,p.le,s.le,?_⟩
  let K := correction C 1 9
  have hp : 0 ≤ K := h.correction_pos _
  have q : 0 < 8*V*2^9 + K := by positivity
  have main := h.supR 62 (by decide) (by decide)
    ((8*V*(V*K+R 44)+R 62*K)/(8*V*2^9 + K)) (by
      intro x hx
      apply (le_div_iff₀ q).mpr
      have T := h.backTrack hx 9 (by decide)
      rw [correction_linear, show 62-2*9=44 by decide] at T
      have U := h.radius x hx 44 (by decide) (by decide)
      have M := mul_le_mul_of_nonneg_right (h.Y_bound hx s) hp
      change 2^9*A.f x 62 ≤ ‖A.Y x 32‖ * K + A.f x 44 at T
      linarith only [M, mul_le_mul_of_nonneg_left T (by positivity : (0:ℝ) ≤ 8*V),
        mul_le_mul_of_nonneg_left U (by positivity : (0:ℝ) ≤ 8*V)])
  rw [correction_linear]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 8*V)
  unfold K at main q
  linarith only [(le_div_iff₀ q).mp main]

theorem walkBounds : WalkBounds C R := by
  refine ⟨h.supC 0 (by decide) 1 (fun x hx => (h.unit x hx).le),
    h.Cnonneg, h.Rnonneg, h.zero, h.cap, ?_, h.refined, ?_, h.interpolation, h.cut, h.special⟩
  · intro i hi hi'
    have p := h.Rnonneg (2*i)
    apply h.supSquare hi' (by positivity)
    intro x hx
    exact (A.basic x i hi).trans (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (h.column x hx _ (by omega)) 2)
      (h.radius x hx _ (by omega) (by omega)))
  · intro p q hp hq hk
    apply h.supR _ (by omega) hk
    intro x hx
    rw [← A.pair]
    exact (A.pair_le _ _).trans (mul_le_mul (h.column x hx p hp) (h.column x hx q hq)
      (norm_nonneg _) (h.Cnonneg _))

end RootBounds

/-- All the comparison consequences of the real walk hypotheses,
including the table choice and its finite kernel verification. -/
theorem of_rootBounds {A : Dynamics E} {test : E → Prop} {C R : Row}
    (h : RootBounds A test C R) :
    (∀ i, i ≤ 2048 → C i ≤ scale Check64.col i) ∧
    (∀ k, 1 ≤ k → k ≤ 4096 → R k ≤ scale Check64.rad k) :=
  of_walkBounds h.walkBounds

end
end Comparison31
#print axioms Comparison31.of_rootBounds
