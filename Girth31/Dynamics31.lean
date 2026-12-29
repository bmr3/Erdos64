import Comparison31
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Real oriented-edge dynamics and the hypotheses used by the signed estimates. -/
namespace Comparison31
noncomputable section
open scoped RealInnerProductSpace

structure Dynamics (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : E →ₗ[ℝ] E
  J : E →ₗ[ℝ] E
  rev_adjoint : ∀ x y, ⟪P x, J y⟫ = ⟪x, J (P y)⟫
  rev_iso : ∀ x, ‖J x‖ = ‖x‖
  contract : ∀ x, ‖P x‖ ≤ ‖x‖
  step : ∀ x, 2*‖P x‖^2 ≤ ‖x‖^2 + ⟪x, J (P x)⟫

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Dynamics.X (A : Dynamics E) (x : E) (i : ℕ) : E := A.P^[i] x
def Dynamics.f (A : Dynamics E) (x : E) (k : ℕ) : ℝ := ⟪x, A.J (A.X x (k-1))⟫

structure RootBounds (A : Dynamics E) (test : E → Prop) (C R : Row) : Prop where
  Cnonneg : ∀ i, 0 ≤ C i
  Rnonneg : ∀ k, 0 ≤ R k
  unit : ∀ x, test x → ‖x‖ = 1
  nonneg : ∀ x, test x → ∀ i j : ℕ, 0 ≤ ⟪A.X x i, A.X x j⟫
  orth : ∀ x, test x → ∀ i j : ℕ, i ≤ 8 → j ≤ 8 → i ≠ j →
    ⟪A.X x (2*i), A.X x (2*j)⟫ = 0
  fpos : ∀ x, test x → ∀ k, 1 ≤ k → k ≤ 4096 → 0 ≤ A.f x k
  column : ∀ x, test x → ∀ i, i ≤ 2048 → ‖A.X x i‖ ≤ C i
  radius : ∀ x, test x → ∀ k, 1 ≤ k → k ≤ 4096 → A.f x k ≤ R k
  supC : ∀ i, i ≤ 2048 → ∀ b : ℝ, (∀ x, test x → ‖A.X x i‖ ≤ b) → C i ≤ b
  supR : ∀ k, 1 ≤ k → k ≤ 4096 → ∀ b : ℝ, (∀ x, test x → A.f x k ≤ b) → R k ≤ b
  zero : ∀ k, 1 ≤ k → (k ≤ 28 ∨ k = 30 ∨ k = 32) → R k = 0
  cap : ∀ k, 17 ≤ k → k ≤ 4096 → R k ≤ 1/2^16
  cut : ∀ k, 64 ≤ k → k ≤ 2048 → k = 2^k.log2 →
    2*R k ≤ R (k-2)+2*collision R k

end
end Comparison31
