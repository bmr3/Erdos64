import Base
import Dynamics31
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp

/-! Extension of the integer arc operators to real Euclidean space.
We use the actual directed edges, so nonedges contribute no extra coordinates. -/
namespace Girth31
open StageZero StageZero.Block StageZero.OrbitGraph Comparison31 Finset Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type} [Fintype V] {E : V → V → Prop} {xs : List V}

abbrev Arc (E : V → V → Prop) := {i : V × V // E i.1 i.2}
abbrev Space (E : V → V → Prop) := EuclideanSpace ℝ (Arc E)
def liftZ (E : V → V → Prop) (z : V × V → ℤ) : Space E :=
  WithLp.toLp 2 fun i : Arc E => (z i.val : ℝ)

private theorem total_eq (g : V → ℤ) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) :
    total xs g = ∑ i, g i := by
  have e : xs.toFinset = univ := by ext; simp [all]
  rw [← e,List.sum_toFinset _ nd]; rfl

private theorem edge_sum (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (f : V × V → ℤ) :
    (∑ i : Arc E, f i.val) = total xs (fun v => total (F.nbr v) (fun u => f (v,u))) := by
  let s := univ.filter (fun i : V × V => E i.1 i.2)
  rw [← sum_subtype s (p := fun i : V × V => E i.1 i.2) (by simp [s]) f]
  unfold s
  rw [sum_filter,Fintype.sum_prod_type,total_eq _ nd all]
  apply sum_congr rfl
  intro v hv
  have e : (univ.filter (fun u => E v u)) = (F.nbr v).toFinset := by
    ext u; simp [F.mem]
  change (∑ u : V, if E v u then f (v,u) else 0) = _
  rw [← sum_filter,e,List.sum_toFinset _ (F.nd v)]
  rfl

theorem lift_inner (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (x y : V × V → ℤ) :
    ⟪liftZ E x, liftZ E y⟫ = (edgeDot F xs x y : ℝ) := by
  change _ = ((total xs (fun v => total (F.nbr v) (fun u => x (v,u)*y (v,u)))):ℝ)
  rw [← edge_sum F nd all (fun i => x i*y i), PiLp.inner_apply, Int.cast_sum]
  apply sum_congr rfl
  intro a _
  simp [liftZ,mul_comm]

def reverse (F : Frame E) : Space E →ₗ[ℝ] Space E where
  toFun x := WithLp.toLp 2 fun i : Arc E => x ⟨i.val.swap,F.symm i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def forward (F : Frame E) : Space E →ₗ[ℝ] Space E where
  toFun x := WithLp.toLp 2 fun i : Arc E =>
    ∑ a : Arc E, (stepP E F.w i.val a.val:ℝ) * x a
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum,mul_left_comm]

theorem lift_rev (F : Frame E) (z : V × V → ℤ) : reverse F (liftZ E z) = liftZ E (rev z) := rfl

theorem lift_forward (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (z : V × V → ℤ) : forward F (liftZ E z) = liftZ E (step F xs z) := by
  ext i
  let g (a : V × V) := (stepP E F.w i.val a:ℤ)*z a
  have e : (∑ a : Arc E, g a.val) = step F xs z i.val := by
    rw [edge_sum F nd all g]
    apply total_congr
    intro v _
    rw [total_eq _ nd all]
    have sub : (F.nbr v).toFinset = univ.filter (fun u => E v u) := by
      ext; simp [F.mem]
    change ((F.nbr v).map (fun u => g (v,u))).sum = ∑ u, g (v,u)
    rw [← List.sum_toFinset _ (F.nd v), sub, sum_filter]
    apply sum_congr rfl
    intro u _
    split
    · rfl
    · next h => simp [g, stepP, show ¬ (i.val.2 = v ∧ E i.val.1 i.val.2 ∧ E i.val.2 u ∧ i.val.1 ≠ u) from fun t => h (t.1 ▸ t.2.2.1)]
  change (∑ a : Arc E, (stepP E F.w i.val a.val:ℝ) * (z a.val:ℝ)) =
    (step F xs z i.val:ℝ)
  rw [← e, Int.cast_sum]
  simp [g]

theorem rays {P : Space E → Prop} (closed : IsClosed {x | P x})
    (h : ∀ (c : ℝ) (z : V × V → ℤ), P (c • liftZ E z)) (x : Space E) : P x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Arc E => ℝ)).symm
  let f (_ : Arc E) := (Rat.cast : ℚ → ℝ)
  have d : DenseRange (e ∘ Pi.map f) :=
    e.surjective.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast) e.continuous
  refine d.induction_on (p := P) x closed ?_
  intro a
  let m := ∏ i, (a i).den
  have hm : 0 < m := Finset.prod_pos (fun i _ => (a i).den_pos)
  have dv (i : Arc E) : (a i).den ∣ m :=
    dvd_prod_of_mem (fun i => (a i).den) (mem_univ i)
  choose t ht using dv
  let z (i : V × V) : ℤ := if hi : E i.1 i.2 then
      (a ⟨i,hi⟩).num * (t ⟨i,hi⟩ : ℤ) else 0
  have eq : (e ∘ Pi.map f) a = (1/(m:ℝ)) • liftZ E z := by
    ext i
    change ((a i:ℚ):ℝ) = 1/(m:ℝ) * (z i.val:ℝ)
    have zi : z i.val = (a i).num * (t i:ℤ) := dif_pos i.property
    have hp := (a i).den_pos
    rw [zi,Rat.cast_def]
    push_cast
    field_simp
    rw [ht i]
    push_cast
    ring
  rw [eq]
  exact h _ _

end
end Girth31
