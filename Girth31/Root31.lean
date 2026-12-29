import Operator31
import Moments31
import Paths31

/-! Normalized integer inputs suffice. The supremum is characterized by
the original formal upper cut, without positing a maximizing root. -/
namespace Girth31
open StageZero StageZero.Block StageZero.OrbitGraph StageZero.Embed StageZero.Scalar
open Comparison31 Finset Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {E : V → V → Prop} {xs : List V} {F : Frame E}

def rootVec (s : Test F) : Space E :=
  (√(StageZero.energy (F.nbr s.v) s.u : ℝ))⁻¹ • liftZ E (incoming s)

theorem root_norm (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) :
    ‖rootVec s‖ = 1 := by
  have p : (0:ℝ) < StageZero.energy (F.nbr s.v) s.u := by exact_mod_cast s.nz
  have h : ‖liftZ E (incoming s)‖ ^ 2 = (StageZero.energy (F.nbr s.v) s.u : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, lift_inner F nd all, ← incoming_energy nd all s,
      ← Int.cast_natCast,energy_cast,orbit]
  rw [rootVec,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← h,
    Real.sqrt_sq (norm_nonneg _),inv_mul_cancel₀]
  exact ne_of_gt (by rw [← h] at p; nlinarith [norm_nonneg (liftZ E (incoming s))])

theorem orbit_eq (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (i : ℕ) :
    (dynamics F nd all).X (rootVec s) i =
    ((√(StageZero.energy (F.nbr s.v) s.u : ℝ))⁻¹ * ((F.D:ℝ)^i)⁻¹) •
      liftZ E (orbit F xs (incoming s) i) := by
  induction i with
  | zero => simp [rootVec,orbit]
  | succ i ih =>
    rw [Dynamics.X_succ,ih,map_smul]
    change _ • ((F.D:ℝ)⁻¹ • forward F _) = _
    rw [lift_forward F nd all,smul_smul,pow_succ,mul_inv,orbit,mul_assoc]

theorem root_value (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (k : ℕ) :
    (dynamics F nd all).f (rootVec s) k =
    (num xs k s:ℝ) / ((F.D:ℝ)^(k-1) * StageZero.energy (F.nbr s.v) s.u) := by
  have ep : (0:ℝ) < StageZero.energy (F.nbr s.v) s.u := by exact_mod_cast s.nz
  have dp : (0:ℝ) < F.D := by exact_mod_cast F.pos
  rw [Dynamics.f,orbit_eq nd all,rootVec,map_smul,real_inner_smul_left,real_inner_smul_right]
  change _ * (_ * ⟪_, reverse F _⟫) = _
  rw [lift_rev,lift_inner F nd all,←num_edge nd all s k,Int.cast_natCast]
  field_simp
  rw [Real.sq_sqrt ep.le,mul_comm]

theorem nz_power (s : Test F) (xs : List V) (k : ℕ) (u : V × V)
    (h : orbit F xs (incoming s) k u ≠ 0) :
    ∃ b, E s.v b ∧ matPow xs (stepP E F.w) k u (b,s.v) ≠ 0 := by
  by_contra! fail
  apply h
  rw [incoming_power]
  refine (total_congr (y := fun _ => 0) ?_).trans (by rw [total_const,mul_zero])
  intro b hb
  rw [fail b ((F.mem _ _).mp hb)]
  simp

theorem root_orth (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    (free : EvenFree E) (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ 8) (ne : i ≠ j) :
    ⟪(dynamics F nd all).X (rootVec s) (2*i), (dynamics F nd all).X (rootVec s) (2*j)⟫ = 0 := by
  rw [orbit_eq nd all,orbit_eq nd all,real_inner_smul_left,real_inner_smul_right]
  suffices h : ⟪liftZ E (orbit F xs (incoming s) (2*i)), liftZ E (orbit F xs (incoming s) (2*j))⟫ = 0 by
    rw [h,mul_zero,mul_zero]
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  intro u _
  by_cases a : orbit F xs (incoming s) (2*i) u.val = 0
  · simp [liftZ,a]
  by_cases b : orbit F xs (incoming s) (2*j) u.val = 0
  · simp [liftZ,b]
  obtain ⟨v,hv,p⟩ := nz_power s _ _ _ a
  obtain ⟨w,hw,q⟩ := nz_power s _ _ _ b
  rw [stepP_power_reverse nd all (fun {_ _} => F.symm) F.w] at p q
  have eq := disjointSupport (E:=E) nd all (fun {_ _} => F.symm) free hv hw
    (k:=2*i) (l:=2*j) (b:=u.val.2) (v:=u.val.1) (by omega) (by omega) (by omega) (by omega) p q
  omega

theorem root_nonneg (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (i j : ℕ) :
    0 ≤ ⟪(dynamics F nd all).X (rootVec s) i, (dynamics F nd all).X (rootVec s) j⟫ := by
  have h (k : ℕ) (u : V × V) : 0 ≤ orbit F xs (incoming s) k u := by
    rw [incoming_power]
    have z := total_le (xs := F.nbr s.v) (x := fun _ => 0)
      (y := fun b => (matPow xs (stepP E F.w) k u (b,s.v):ℤ) * s.u b)
      (fun _ _ => by positivity)
    rw [total_const,mul_zero] at z
    exact z
  rw [orbit_eq nd all,orbit_eq nd all,real_inner_smul_left,real_inner_smul_right]
  apply mul_nonneg (by positivity)
  apply mul_nonneg (by positivity)
  rw [PiLp.inner_apply]
  apply sum_nonneg
  intro u _
  simp only [liftZ,WithLp.ofLp_toLp, RCLike.inner_apply,conj_trivial]
  exact mul_nonneg (by exact_mod_cast h _ _) (by exact_mod_cast h _ _)

end
end Girth31
