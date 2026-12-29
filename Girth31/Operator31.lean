import Edges31

namespace Girth31
open StageZero StageZero.Block StageZero.OrbitGraph Comparison31 Finset Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {E : V → V → Prop} {xs : List V}

theorem reverse_iso (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (x : Space E) :
    ‖reverse F x‖ = ‖x‖ := by
  have cont := (reverse F).continuous_of_finiteDimensional
  refine rays (P := fun v => ‖reverse F v‖ = ‖v‖) (isClosed_eq cont.norm continuous_norm) ?_ x
  intro c z
  rw [map_smul,norm_smul,norm_smul,lift_rev]
  congr 1
  have e : ‖liftZ E (rev z)‖^2 = ‖liftZ E z‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      lift_inner F nd all, lift_inner F nd all]
    exact congrArg Int.cast (swap_iso F nd all z z)
  nlinarith [norm_nonneg (liftZ E z), norm_nonneg (liftZ E (rev z))]

theorem adjoint (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (x y : Space E) :
    ⟪forward F x, reverse F y⟫ = ⟪x,reverse F (forward F y)⟫ := by
  have cp := (forward F).continuous_of_finiteDimensional
  have cj := (reverse F).continuous_of_finiteDimensional
  refine rays (P := fun a => ⟪forward F a, reverse F y⟫ = ⟪a,reverse F (forward F y)⟫)
    (isClosed_eq (cp.inner continuous_const) (continuous_id.inner continuous_const)) ?_ x
  intro c z
  refine rays (P := fun b => ⟪forward F (c • liftZ E z), reverse F b⟫ =
      ⟪c • liftZ E z,reverse F (forward F b)⟫)
    (isClosed_eq (continuous_const.inner cj) (continuous_const.inner (cj.comp cp))) ?_ y
  intro d w
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right,lift_forward F nd all,
    lift_rev,lift_inner F nd all,rev_adjoint F nd all]

theorem one_step (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (x : Space E) :
    2 * ‖forward F x‖^2 ≤ (F.D:ℝ)^2*‖x‖^2 + F.D*⟪x,reverse F (forward F x)⟫ ∧
    ‖forward F x‖^2 ≤ (F.D:ℝ)^2*‖x‖^2 := by
  have cp := (forward F).continuous_of_finiteDimensional
  have cj := (reverse F).continuous_of_finiteDimensional
  refine rays (P := fun a => 2 * ‖forward F a‖^2 ≤
    (F.D:ℝ)^2*‖a‖^2 + F.D*⟪a,reverse F (forward F a)⟫ ∧
    ‖forward F a‖^2 ≤ (F.D:ℝ)^2*‖a‖^2) ?_ ?_ x
  · apply IsClosed.inter
    · exact isClosed_le (continuous_const.mul (cp.norm.pow 2))
        ((continuous_const.mul (continuous_norm.pow 2)).add
          (continuous_const.mul (continuous_id.inner (cj.comp cp))))
    · exact isClosed_le (cp.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  intro c z
  have p := equation_two_signed F nd all z 0
  have q := contraction F nd all z 0
  apply Int.ofNat_le.mpr at q
  simp only [cross,Int.natCast_mul, Int.natCast_pow,energy_cast, Nat.zero_add,
    orbit] at p q
  have p' := (Int.cast_le (R:=ℝ)).mpr p
  have q' := (Int.cast_le (R:=ℝ)).mpr q
  push_cast at p' q'
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq,lift_forward F nd all,lift_rev,
    lift_inner F nd all]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p' (sq_nonneg c)]
  · linarith only [mul_le_mul_of_nonneg_left q' (sq_nonneg c)]

def dynamics (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) : Dynamics (Space E) where
  P := (F.D:ℝ)⁻¹ • forward F
  J := reverse F
  rev_adjoint x y := by
    simp only [LinearMap.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right,
      adjoint F nd all]
  rev_iso := reverse_iso F nd all
  contract x := by
    have p : (0:ℝ) < F.D := by exact_mod_cast F.pos
    rw [LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_le_iff₀ p]
    nlinarith [norm_nonneg (forward F x), mul_nonneg p.le (norm_nonneg x),
      (one_step F nd all x).2]
  step x := by
    have p : (0:ℝ) < F.D := by exact_mod_cast F.pos
    rw [LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      map_smul,real_inner_smul_right]
    field_simp
    linarith only [(one_step F nd all x).1]

end
end Girth31
