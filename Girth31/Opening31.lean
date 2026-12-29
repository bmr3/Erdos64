import Budget31

namespace Girth31
open StageZero Finset Check64
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 90000
set_option maxRecDepth 30000
noncomputable section

def Seed (r : ℕ → NNcut) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 4096 → (r k).upper D (rad k)

private theorem sum_div (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by simp only [div_eq_mul_inv, Finset.sum_mul]

theorem total_sum (f : Table) (n : ℕ) :
    total f n = sumN (List.range n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, List.range_succ, sn_append, sn_cons, sn_nil, Nat.add_zero, ih, Nat.add_comm]

theorem initial {r : ℕ → NNcut} (seed : Seed r) : Low.Short r 4096 3101 3125 := by
  have p : 0 < D := by decide
  refine ⟨D,winA,p,?_,?_⟩
  · rw [← total_sum]; exact opening.first
  intro i hi
  apply (r (i+1)).mono p (Nat.mul_pos p (Nat.pow_pos (by decide))) _
    (seed (i+1) (by omega) (by omega))
  rw [Nat.mul_left_comm, Nat.mul_comm _ D, Nat.mul_comm (rad _)]
  exact Nat.mul_le_mul_left D (opening.earlyBound i hi)

private theorem late {r : ℕ → NNcut} (seed : Seed r) :
    Allow r 4096 (2497/2500) (64/100) (407/1000000) := by
  have p : 0 < D := by decide
  have dp : 0 < (D:ℝ) := by exact_mod_cast p
  refine ⟨fun i => (winC i:ℝ)/D, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨by positivity, D, rad (i+1), p, seed _ (by omega) (by omega), ?_⟩
    have e : (2500:ℝ)^i*rad (i+1) ≤ (winC i:ℝ)*2497^i := by
      exact_mod_cast opening.lateBound i hi
    rw [div_pow]
    field_simp
    linarith only [e]
  · have e := (Nat.cast_le (α := ℝ)).mpr opening.second
    rw [total_sum, Nat.cast_mul, sn_real] at e
    push_cast at e
    simp_rw [← mul_div_assoc, ← sum_div]
    rw [← mul_div_assoc, div_le_iff₀ dp]
    linarith only [e]
  · have e := (Nat.cast_le (α := ℝ)).mpr opening.loss
    rw [total_sum, Nat.cast_mul, Nat.cast_mul 407, sn_real] at e
    push_cast at e
    rw [← sum_div, ← mul_div_assoc, div_le_iff₀ dp]
    linarith only [e]

variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem firstBlock (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (seed : Seed (Path.simpleRadius F xs all)) (absent : ¬ Cycle E 65536) :
    Allow (Path.simpleRadius F xs all) 65536 (2497/2500)
      (1-14000*(65536:ℝ)^2/2^49) (408/1000000-33*65536/2^49) := by
  have gain : 4*2^36*(3101*100000)^4096 ≤ (99873*3125)^4096 := by
    have a := Nat.mul_le_mul_right (3125^4096) opening.gain
    rw [Nat.mul_assoc (4*2^36), ← Nat.mul_pow, ← Nat.mul_pow] at a
    exact a
  have step := Walk64.jump F nd all (initial seed) (m := 2^36) (U := 99873) (W := 100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) gain (by decide) (by decide) (by decide)
      (by decide) (by decide) absent
  let x : ℝ := 99873/99880
  have hx : 0 ≤ x := by unfold x; norm_num
  have hlt : x < 1 := by unfold x; norm_num
  obtain ⟨s,t⟩ := series x hx hlt 65536
  apply (late seed).grow (by decide) (by norm_num) le_rfl
    (fun i => x^i / 2^36) (fun _ => by positivity)
  · intro i hi hu
    refine ⟨_,_,by positivity, step i hi hu, ?_⟩
    push_cast
    apply le_of_eq
    calc
      _ = (x * (2497/2500) * 100000)^i := by
        have e : x * (2497/2500) * 100000 = 99873 := by unfold x; norm_num
        rw [e]
      _ = _ := by rw [mul_pow, mul_pow]; ring
  · simp_rw [← mul_div_assoc, ← sum_div]
    apply le_trans (b := 64/100 + 80 * ((1/(1-x)^2)/2^36))
    · gcongr
    · unfold x; norm_num
  · rw [← sum_div]
    apply le_trans (b := 407/1000000 + 2 * ((1/(1-x))/2^36))
    · gcongr
    · unfold x; norm_num

end
end Girth31
