import Root31
import Opening31

namespace Girth31
open StageZero StageZero.Block StageZero.OrbitGraph StageZero.Embed StageZero.Scalar
open Comparison31 Finset Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V] {E : V → V → Prop} {xs : List V} {F : Frame E}
variable (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)

def atRoot : Space E → Prop := fun x => ∃ s : Test F, x = rootVec s

def cols (i : ℕ) : ℝ := ⨆ s : Test F, ‖(dynamics F nd all).X (rootVec s) i‖
def rad (k : ℕ) : ℝ := ⨆ s : Test F, (dynamics F nd all).f (rootVec s) k

theorem cols_bdd (i : ℕ) : BddAbove (Set.range (fun s : Test F =>
    ‖(dynamics F nd all).X (rootVec s) i‖)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨s,rfl⟩
  exact ((dynamics F nd all).X_le (rootVec s) i).trans_eq (root_norm nd all s)

theorem rad_bdd (k : ℕ) : BddAbove (Set.range (fun s : Test F =>
    (dynamics F nd all).f (rootVec s) k)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨s,rfl⟩
  let A := dynamics F nd all
  have ne := root_norm nd all s
  apply (A.pair_le (rootVec s) (A.X (rootVec s) (k-1))).trans
  rw [ne,one_mul]
  exact (A.X_le _ _).trans_eq ne

theorem normalized_iff (s : Test F) {k L R : ℕ} :
    (quotient xs k s).upper L R ↔ (L:ℝ) * (dynamics F nd all).f (rootVec s) k ≤ R := by
  have p : (0:ℝ) < StageZero.energy (F.nbr s.v) s.u := by exact_mod_cast s.nz
  have d : (0:ℝ) < F.D := by exact_mod_cast F.pos
  rw [quotient_iff,root_value nd all,←mul_div_assoc,div_le_iff₀ (by positivity),←mul_assoc]
  exact_mod_cast Iff.rfl

theorem radius_iff [Nonempty (Test F)] (k L R : ℕ) (hl : 0 < L) :
    (powerRadius F xs all k).upper L R ↔ (L:ℝ) * rad F nd all k ≤ (R:ℝ) := by
  have p : (0:ℝ) < L := by exact_mod_cast hl
  rw [quotient_test F nd all, mul_comm,← le_div_iff₀ p,rad,ciSup_le_iff (rad_bdd F nd all k)]
  apply forall_congr'
  intro s
  rw [normalized_iff F nd all s,le_div_iff₀ p,mul_comm]

theorem rad_nonneg [Nonempty (Test F)] (k : ℕ) : 0 ≤ rad F nd all k := by
  obtain ⟨s⟩ := ‹Nonempty (Test F)›
  refine le_trans ?_ (le_ciSup (rad_bdd F nd all k) s)
  rw [root_value nd all]
  positivity

theorem roots [Nonempty (Test F)] (g : High E 28) (n30 : ¬ Cycle E 30)
    (n32 : ¬ Cycle E 32)
    (cut : ∀ k, 64 ≤ k → k ≤ 2048 → k = 2^k.log2 →
      2*rad F nd all k ≤ rad F nd all (k-2)+2*collision (rad F nd all) k) :
    RootBounds (dynamics F nd all) (atRoot F) (cols F nd all) (rad F nd all) where
  Cnonneg i := by
    obtain ⟨s⟩ := ‹Nonempty (Test F)›
    exact (norm_nonneg _).trans (le_ciSup (cols_bdd F nd all i) s)
  Rnonneg := rad_nonneg F nd all
  unit := by rintro _ ⟨s,rfl⟩; exact root_norm nd all s
  nonneg := by rintro _ ⟨s,rfl⟩; exact root_nonneg nd all s
  orth := by rintro _ ⟨s,rfl⟩; exact root_orth nd all s (evenFree F.ir g n30 n32)
  fpos := by rintro _ ⟨s,rfl⟩ k _ _; rw [root_value nd all]; positivity
  column := by rintro _ ⟨s,rfl⟩ i _; exact le_ciSup (cols_bdd F nd all i) s
  radius := by rintro _ ⟨s,rfl⟩ k _ _; exact le_ciSup (rad_bdd F nd all k) s
  supC := fun _ _ _ h => ciSup_le (fun s => h _ ⟨s,rfl⟩)
  supR := fun _ _ _ _ h => ciSup_le (fun s => h _ ⟨s,rfl⟩)
  zero := by
    intro k pos small
    have b := (radius_iff F nd all k 1 0 (by decide)).mp (initialZero F nd all g n30 n32 pos small)
    exact le_antisymm (by simpa using b) (rad_nonneg F nd all k)
  cap := by
    intro k ge _
    have b := (radius_iff F nd all k (2^16) 1 (by decide)).mp (uniformReturn F nd all g n30 n32 ge)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2^16),mul_comm]
    exact_mod_cast b
  cut := cut

end
end Girth31
