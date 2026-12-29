import Cut31
import Window31

/-! # Girth31 — simple suffixes and the two-neighbor charge

For every nonempty prefix ending at u remove its penultimate vertex from
both sides of the test vector. This makes the cost proportional to d(u)-1.
For the empty prefix the full vector costs d(u).
-/

namespace Trails31
noncomputable section
open Classical Finset Matrix31 Terminal31 StageZero StageZero.Survival
variable {V : Type} {E : V → V → Prop} {u v : V} {n k i : ℕ}
  {w : Word V} {xs : List V}

def mask (w : Word V) (v : V) : ℕ := if prev w v then 0 else 1

def price (d : ℕ) (w : Word V) := if 0 < w.1 then d-1 else d

theorem mask_energy (F : Frame E) (h : Valid E u w) :
    energy (F.nbr u) (mask w) = price (F.nbr u).length w := by
  by_cases hp : 0 < w.1
  · have he : mask w = turn 1 (w.2 (w.1-1)) := by
      funext v
      simp [mask,prev,hp,turn]
    rw [he,turn_energy _ (F.nd _) (List.mem_toFinset.mp (h.prev_mem F hp))]
    simp [price,hp]
  · have he : mask w = fun _ => 1 := by funext v; simp [mask,prev,hp]
    rw [he,energy,sn_const]
    simp [price,hp]

def admissible (w : Word V) (k : ℕ) (x : ℕ → V) : Prop :=
  (3 ≤ k ∧ ∀ i j, i < j → j < k → x i ≠ x j) ∧ ¬prev w (x 1) ∧ ¬prev w (x (k-1))

def returns (K : Catalog E) (u : V) (w : Word V) (k : ℕ) :=
  ((K.words u k).toFinset).filter (admissible w k)

theorem charge_returns (F : Frame E) (K : Catalog E) (u : V) (w : Word V) (k : ℕ) :
    sumN (K.words u k) (fun x => if admissible w k x then wt F.w x k else 0)
      ≤ sumN (F.nbr u) (fun a =>
        mask w a * act (F.nbr u) (Path.simpleRet K F k u) (mask w) a) := by
  simp only [Path.simpleRet,act,← sn_mul,← mul_sn]
  conv => rhs; arg 2; ext a; rw [sn_swap]
  rw [sn_swap (F.nbr u) (K.words u k)]
  apply sn_le
  intro x hx
  by_cases h : admissible w k x
  · rw [if_pos h]
    obtain ⟨hw,_,r,s⟩ := ((K.mem _ _ _).mp hx).1
    have hp := h.1.1
    have e₁ := hw 0 (by omega)
    have e₂ := hw (k-1) (by omega)
    rw [r] at e₁
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega),s] at e₂
    apply le_trans _ (sn_one ((F.mem _ _).mpr e₁) _)
    apply le_trans _ (sn_one ((F.mem _ _).mpr (F.symm e₂)) _)
    simp only [if_pos h.1,mask,if_neg h.2.1,if_neg h.2.2,entry, Nat.mul_one, Nat.one_mul]
    simp
  · rw [if_neg h]
    exact Nat.zero_le _

theorem return_bound_nat (F : Frame E) (all : ∀ v, v ∈ xs) (h : Valid E u w) {L R : ℕ}
    (hr : (Path.simpleRadius F xs all (i+1)).upper L R) :
    L * sumN ((catalog E xs all).words u (i+1)) (fun x =>
      if admissible w (i+1) x then wt F.w x (i+1) else 0) ≤
      R * F.D^i * price (F.nbr u).length w := by
  have hc := (hr u).bilin (mask w) (mask w)
  rw [mask_energy F h,Nat.add_sub_cancel] at hc
  refine le_trans (Nat.mul_le_mul_left L (charge_returns F _ _ _ _)) ?_
  rw [Nat.mul_assoc 2, Nat.mul_add] at hc
  omega

theorem return_bound (F : Frame E) (all : ∀ v, v ∈ xs) (h : Valid E u w)
    {x : ℝ} (hr : Girth31.Covers (Path.simpleRadius F xs all (i+1)) (x * rho^i)) :
    ∑ y ∈ returns (catalog E xs all) u w (i+1),
      ((wt F.w y (i+1):ℝ) / ((F.D:ℝ)*rho)^i) ≤ x * (price (F.nbr u).length w : ℝ) := by
  obtain ⟨L,R,hl,hr,hR⟩ := hr
  have hd : (0:ℝ) < F.D := by exact_mod_cast F.pos
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have hp := pow_pos (mul_pos hd rho_pos) i
  have hb := (Nat.cast_le (α := ℝ)).mpr (return_bound_nat F all h hr)
  rw [Nat.cast_mul,cast_sumN _ ((catalog E xs all).nd _ _)] at hb
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ite,Nat.cast_zero] at hb
  unfold returns
  simp only [div_eq_mul_inv, ← sum_mul, sum_filter]
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hl'
  apply le_trans hb
  have h' := mul_le_mul_of_nonneg_right hR
    (mul_nonneg (pow_nonneg hd.le i) (Nat.cast_nonneg (α := ℝ) (price (F.nbr u).length w)))
  rw [mul_pow]
  linarith only [h']

abbrev LoopWord (V : Type) := Σ _ : ℕ, (ℕ → V)

def suffixes (K : Catalog E) (u : V) (w : Word V) (q : ℕ) : Finset (LoopWord V) :=
  (range q).sigma fun j => returns K u w (j+1)

def charge (F : Frame E) (u : V) (w : Word V) (z : LoopWord V) : ℝ :=
  weight F w * t (F.nbr u).length * ((wt F.w z.2 (z.1+1) : ℝ) / ((F.D:ℝ)*rho)^z.1)

theorem charge_nonneg (F : Frame E) (u : V) (w : Word V) (z : LoopWord V) :
    0 ≤ charge F u w z :=
  mul_nonneg (mul_nonneg (weight_nonneg _ _) (t_pos _).le)
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) rho_pos.le) _))

theorem charge_bound (F : Frame E) (all : ∀ v, v ∈ xs) (h : Valid E u w)
    {q : ℕ} (loss : Girth31.FinalLoss (Path.simpleRadius F xs all) q) :
    ∑ z ∈ suffixes (catalog E xs all) u w q, charge F u w z ≤
      t (F.nbr u).length * eps * (weight F w * (price (F.nbr u).length w : ℝ)) := by
  obtain ⟨x,hx,hs⟩ := loss
  rw [suffixes,sum_sigma]
  let f := weight F w * t (F.nbr u).length
  have hf : 0 ≤ f := mul_nonneg (weight_nonneg _ _) (t_pos _).le
  calc
    _ ≤ ∑ i ∈ range q, f * (x i * (price (F.nbr u).length w : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      unfold charge
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (return_bound F all h (hx i (mem_range.mp hi)).2) hf
    _ = f * ((∑ i ∈ range q, x i) * (price (F.nbr u).length w : ℝ)) := by
      rw [← mul_sum, ← sum_mul]
    _ ≤ f * (eps * (price (F.nbr u).length w : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) hf
    _ = _ := by unfold f; ring

theorem price_sum [Fintype V] (F : Frame E) (C : Path.Catalog E) (n : ℕ) (u : V) :
    ∑ w ∈ kept C n u, weight F w * (price (F.nbr u).length w : ℝ) =
      ((F.nbr u).length:ℝ) * source F u +
        (((F.nbr u).length-1 : ℕ):ℝ) * (massAt F C n u - source F u) := by
  let S := kept C n u
  have h1 : ∑ w ∈ S with 0 < w.1, weight F w = massAt F C n u - source F u := by
    rw [mass_eq F C n u, add_sub_cancel_left,
      partition_prev F (kept C n u) (fun w hw => (mem_kept.mp hw).2.1)]
  have h2 : ∑ w ∈ S with ¬ 0 < w.1, weight F w = source F u := by
    have hh := sum_filter_add_sum_filter_not S (fun w => 0 < w.1) (weight F)
    rw [h1] at hh
    change _ = massAt F C n u at hh
    linarith
  rw [← h1, ← h2, mul_comm _ (∑ w ∈ S with 0 < w.1, weight F w),
    mul_comm _ (∑ w ∈ S with ¬0 < w.1, weight F w), sum_mul, sum_mul,
    sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hp : 0 < w.1 <;> simp [price,hp]

end
end Trails31
#print axioms Trails31.charge_bound
