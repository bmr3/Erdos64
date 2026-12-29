import Rate31
import Opening31
import Matrix31

/-! Iterating the certified estimates. Explicit reserves pay for all future
blocks. They are inequalities on finite sums, including the last step. -/
namespace Girth31
open StageZero Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100000

def fuel (i : ℕ) : ℕ := 2^(49+10*i)
def charge (t m : ℕ) : ℝ := 1-14000*(t:ℝ)^2/m
def remaining (t m : ℕ) : ℝ := 408/1000000-33*t/(m:ℝ)

theorem fuel_pos (i : ℕ) : 0 < fuel i := by unfold fuel; positivity
theorem fuel_next (i : ℕ) : fuel (i+1) = fuel i * 1024 := by
  unfold fuel
  rw [show 49+10*(i+1)=49+10*i+10 by omega,pow_add]
  rfl

theorem cost_le (t m : ℕ) : charge t m ≤ 1 := sub_le_self _ (by positivity)

private theorem total_cost (n : ℕ) (v : ℝ) :
    80 * ∑ i ∈ range n, ((i:ℝ)+1)*v = 40*n*(n+1:ℝ)*v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem pay {t m : ℕ} (ht : 65536 ≤ t) (hm : 0 < m) :
    charge t m + 80 * ∑ i ∈ range (16*t), ((i:ℝ)+1)*(1/m:ℝ) ≤
      charge (16*t) (m*1024) ∧
    remaining t m + 2 * ∑ _i ∈ range (16*t), (1/m:ℝ) ≤
      remaining (16*t) (m*1024) := by
  have hh : (65536:ℝ) ≤ t := by exact_mod_cast ht
  rw [total_cost, sum_const,card_range,nsmul_eq_mul]
  unfold charge remaining
  push_cast
  constructor <;> field_simp <;> nlinarith

private theorem extra {r : ℕ → NNcut} {t q m U W : ℕ} (hm : 0 < m) (hw : 0 < W)
    (p : ∀ j, t ≤ j → j < q → (r (j+1)).upper (m*W^j) (U^j)) :
    ∀ j, t ≤ j → j < q → Covers (r (j+1)) ((1/m:ℝ)*((U:ℝ)/W)^j) := by
  intro j hj hq
  refine ⟨_,_,by positivity,p j hj hq,?_⟩
  push_cast
  rw [div_pow]
  apply le_of_eq
  field_simp

variable {V : Type} {E : V → V → Prop} {xs : List V}
variable {i A B t q : ℕ}

def Ready (r : ℕ → NNcut) (i t : ℕ) : Prop :=
  16384*t*t ≤ fuel i ∧ ∃ A B : ℕ, Rate i t A B ∧
    Allow r t ((A:ℝ)/B) (charge t (fuel i)) (remaining t (fuel i))

theorem ready_zero (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (seed : Seed (Path.simpleRadius F xs all)) (absent : ¬ Cycle E 65536) :
    Ready (Path.simpleRadius F xs all) 0 65536 := by
  refine ⟨by decide,2497,2500,⟨by decide,by decide,by decide,by norm_num⟩,?_⟩
  simpa only [remaining,charge,fuel,Nat.cast_ofNat,Nat.cast_pow,Nat.mul_zero,Nat.add_zero]
    using firstBlock F nd all seed absent

theorem advanceBlock (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (h : Ready (Path.simpleRadius F xs all) i t) (ev : t%2 = 0)
    (absent : ¬ Cycle E (16*t)) :
    Ready (Path.simpleRadius F xs all) (i+1) (16*t) := by
  obtain ⟨size,A,B,rate,budget⟩ := h
  have ht := rate.T
  have hm := fuel_pos i
  obtain ⟨ha,hab,large⟩ := rate.lower
  obtain ⟨U,W,hu,hw,le,big,_,gain,next⟩ := rate.raise 0 (by decide)
  have step := Walk64.jump F nd all (budget.short ha rate.den (cost_le _ _))
    hm ha rate.den hab hu hw le large big gain (by omega) ev (q := 16*t)
    (by omega) (by nlinarith only [size]) (by omega) absent
  rw [Ready,fuel_next]
  refine ⟨?_,U,W,next rfl,?_⟩
  · nlinarith only [size]
  have hle : (A:ℝ)/B ≤ (U:ℝ)/W := by
    have := rate.den
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast le)
  obtain ⟨c,l⟩ := pay ht hm
  exact budget.grow (by omega) (by positivity) hle _ (fun _ => by positivity) (extra hm hw step) c l

def FinalLoss (r : ℕ → NNcut) (q : ℕ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ i, i < q → 0 ≤ w i ∧ Covers (r (i+1)) (w i * Matrix31.rho^i)) ∧
    ∑ i ∈ range q, w i ≤ Matrix31.eps

theorem final_loss {r : ℕ → NNcut} (b : Allow r t ((A:ℝ)/B)
    (charge t (fuel i)) (remaining t (fuel i)))
    (qmax : q ≤ 32*t) (ht : t ≤ q) {U W : ℕ} (hw : 0 < W)
    (le : (A:ℝ)/B ≤ (U:ℝ)/W) (upper : (U:ℝ)/W ≤ 999389/1000000)
    (step : ∀ j, t ≤ j → j < q → (r (j+1)).upper (2^(49+10*i+1)*W^j) (U^j)) :
    FinalLoss r q := by
  have hm := fuel_pos i
  rw [pow_succ] at step
  change ∀ j, t ≤ j → j < q → (r (j+1)).upper (fuel i*2*W^j) (U^j) at step
  have hq : (q:ℝ) ≤ 32*(t:ℝ) := by exact_mod_cast qmax
  have z : remaining t (fuel i) + 2 * ∑ _i ∈ range q, (1/(↑(fuel i*2):ℝ)) ≤ 408/1000000 := by
    rw [sum_const,card_range,nsmul_eq_mul]
    unfold remaining
    push_cast
    field_simp
    linarith [show 0 ≤ (t:ℝ) by positivity]
  obtain ⟨w,p,_,s⟩ := b.grow ht (by positivity) le (fun _ => 1/↑(fuel i*2))
    (fun _ => by positivity) (extra (by positivity) hw step) le_rfl z
  refine ⟨w,?_,by unfold Matrix31.eps; linarith⟩
  intro j hj
  have hj' := p j hj
  exact ⟨hj'.1, hj'.2.mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (upper.trans (by unfold Matrix31.rho; norm_num)) _) hj'.1)⟩

end
end Girth31
