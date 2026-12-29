import Blocks31
import Small31
namespace Girth31
open StageZero
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 90000

private theorem ratio {A B U W r n i : ℕ} (hw : 0 < W)
    (upper : (U:ℝ)/W ≤ 999389/1000000)
    (gain : 4*2^(49+10*i+1)*(A*W)^(2*r) ≤ (U*B)^(2*r)) :
    2^50 * ((↑(2*A^r*W^r*U^n)):ℝ)^2 ≤
      (999389/1000000:ℝ)^(2*n) * ((↑(B^r*U^r*W^n)):ℝ)^2 := by
  have h : (4:ℝ) * 2^50 * ((A:ℝ)*W)^(2*r) ≤ ((U:ℝ)*B)^(2*r) := by
    have e := (Nat.cast_le (α := ℝ)).mpr gain
    push_cast at e
    apply le_trans _ e
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 50 ≤ 49+10*i+1)) (by norm_num)) (by positivity)
  have p : (U:ℝ)^(2*n) ≤ (999389/1000000:ℝ)^(2*n)*W^(2*n) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity : 0 < (W:ℝ))).mp upper) _
  have b := mul_le_mul h p (by positivity) (by positivity)
  rw [mul_pow,mul_pow] at b
  simp only [mul_comm 2 r,mul_comm 2 n,pow_mul] at b
  push_cast
  rw [mul_comm 2 n, pow_mul]
  convert b using 1 <;> ring

variable {V : Type} {E : V → V → Prop} {xs : List V}

def Endpoint (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) (n : ℕ) :=
  FinalLoss (Path.simpleRadius F xs all) (2*n) ∧
  ∃ t L R : ℕ, 0 < L ∧ 2^50 * (R:ℝ)^2 ≤ (999389/1000000:ℝ)^(2*n) * (L:ℝ)^2 ∧
    Path.ColumnBound F xs (Path.legal (Path.catalog E xs all) F t (n+1)) n L R

theorem terminalBlock (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {i t n : ℕ} (h : Ready (Path.simpleRadius F xs all) i t)
    (ev : t%2 = 0) (lo : 2*t < 2*n) (hi : 2*n ≤ 32*t) (missing : ¬ Cycle E (2*n)) :
    Endpoint F xs all n := by
  obtain ⟨r,rfl⟩ : ∃ r, t = 2*r := ⟨t/2,by omega⟩
  obtain ⟨size,A,B,rate,b⟩ := h
  have ht := rate.T
  obtain ⟨ha,hab,large⟩ := rate.lower
  have hb := rate.den
  obtain ⟨U,W,hu,hw,le,big,upper,gain,_⟩ := rate.raise 1 (by decide)
  have fit : 16*(2*n)*(2*n) ≤ 2^(49+10*i+1) := by
    rw [pow_succ]
    change _ ≤ fuel i * 2
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hi) hi
    exact hh.trans (by nlinarith only [size])
  have short := b.short ha hb (cost_le _ _)
  have cols := Walk64.terminalColumns F nd all short ha hb hab hu hw le large big gain
    (by omega) (by omega) fit missing
  have step := Walk64.jump F nd all short (by positivity) ha hb hab hu hw le large big gain
    (by omega) (by omega) lo fit (by omega) missing
  refine ⟨final_loss b hi (by omega) hw ?_ upper step,2*r,_,_,by positivity,
    ratio hw upper gain,cols⟩
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast le)

theorem reach (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {n : ℕ} (absent : ∀ e : ℕ, 2 ≤ e → 2^e ≤ 2*n → ¬ Cycle E (2^e))
    (missing : ¬ Cycle E (2*n)) (big : 2*65536 < 2*n)
    (seed : Seed (Path.simpleRadius F xs all)) : Endpoint F xs all n := by
  have start := ready_zero F nd all seed (absent 16 (by decide) (by change 65536 ≤ _; omega))
  suffices aux : ∀ k i j t : ℕ, 2*n ≤ 32*t+k → t=2^j → 2*t < 2*n →
      Ready (Path.simpleRadius F xs all) i t → Endpoint F xs all n by
    exact aux (2*n) 0 16 65536 (by omega) rfl big start
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i j t hk eq lo h
    obtain ⟨A,B,hA,_⟩ := h.2
    have ht := hA.T
    have ev : t%2=0 := by
      cases j with
      | zero => simp at eq; omega
      | succ j => rw [eq,pow_succ,Nat.mul_mod_left]
    by_cases last : 2*n ≤ 32*t
    · exact terminalBlock F nd all h ev lo last missing
    have en : 16*t=2^(4+j) := by rw [pow_add,← eq]; rfl
    have miss : ¬ Cycle E (16*t) := by
      rw [en]
      exact absent _ (by omega) (by rw [← en]; omega)
    exact ih (k-1) (by omega) (i+1) (4+j) (16*t) (by omega) en (by omega)
      (advanceBlock F nd all h ev miss)

end Girth31
