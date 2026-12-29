import Base
import Matrix31
import Mathlib.Data.Real.Sqrt

/-!
# Girth31 — the terminal column error

Apply the existing discrete ColumnBound to the all-ones test vector at
each endpoint. Cauchy–Schwarz uses the degree-weighted source on the
starting arcs. A finite Bernoulli estimate suffices to absorb the order
of the graph. We use a little slack in the source norm to simplify the
arithmetic.
-/

namespace Terminal31
noncomputable section
open Finset Matrix31 StageZero Classical

def cap : ℝ := 999389 / 1000000

theorem rho_pos : 0 < rho := by norm_num [rho]
theorem cap_pos : 0 < cap := by norm_num [cap]

/-- One bit of the order costs 10240 steps in the squared estimate. -/
theorem one_bit : (2:ℝ) * cap^20480 ≤ rho^20480 := by
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 35/1000000 by norm_num) 1024
  have h : (2:ℝ) ≤ (1 + 35/1000000 : ℝ)^20480 := by
    calc
      _ ≤ (1 + (1024:ℕ) * (35/1000000) : ℝ)^20 := by norm_num
      _ ≤ ((1 + 35/1000000 : ℝ)^1024)^20 :=
        pow_le_pow_left₀ (by positivity) hb 20
      _ = _ := by rw [← pow_mul]
  have hu : (1+35/1000000) * cap ≤ rho := by norm_num [cap, rho]
  calc
    _ ≤ (1 + 35/1000000 : ℝ)^20480 * cap^20480 :=
      mul_le_mul_of_nonneg_right h (pow_nonneg cap_pos.le _)
    _ = ((1 + 35/1000000) * cap)^20480 := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) cap_pos.le) hu _

theorem decay (k n : ℕ) (hn : 10240 * (k.log2+1) ≤ n) :
    (k:ℝ) * cap^(2*n) ≤ rho^(2*n) := by
  let b := k.log2 + 1
  let j := 2*n-20480*b
  have he : 2*n = 20480*b + j := by unfold j b; omega
  have h : (k:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_log2_self (n := k)).le
  have hb := pow_le_pow_left₀ (mul_nonneg (by norm_num)
      (pow_nonneg cap_pos.le _)) one_bit b
  rw [mul_pow, ← pow_mul, ← pow_mul] at hb
  have hj := pow_le_pow_left₀ cap_pos.le (by norm_num [cap, rho] : cap ≤ rho) j
  rw [he, pow_add, pow_add, ← mul_assoc]
  have h₁ := mul_le_mul_of_nonneg_right h (pow_nonneg cap_pos.le (20480*b))
  exact mul_le_mul (h₁.trans hb) hj (pow_nonneg cap_pos.le _) (pow_nonneg rho_pos.le _)

variable {V : Type} {E : V → V → Prop} {xs : List V}

/-- Finite neighbor sets associated with the original list-based Frame. -/
def nbr (F : Frame E) (u : V) := (F.nbr u).toFinset

@[simp] theorem nbr_mem (F : Frame E) (u v : V) : v ∈ nbr F u ↔ E u v := by
  simp [nbr, F.mem]

@[simp] theorem nbr_card (F : Frame E) (u : V) : (nbr F u).card = (F.nbr u).length :=
  List.toFinset_card_of_nodup (F.nd u)

def source (F : Frame E) (u : V) : ℝ := √(max 1 ((F.nbr u).length : ℝ))

theorem source_pos (F : Frame E) (u : V) : 0 < source F u :=
  Real.sqrt_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem source_sq (F : Frame E) (u : V) : source F u ^ 2 = max 1 ((F.nbr u).length : ℝ) :=
  Real.sq_sqrt ((show (0:ℝ) ≤ 1 by norm_num).trans (le_max_left _ _))

def coeff (F : Frame E) (u : V) : ℝ := source F u * t (F.nbr u).length

theorem coeff_pos (F : Frame E) (u : V) : 0 < coeff F u := mul_pos (source_pos _ _) (t_pos _)

theorem coeff_sq (F : Frame E) (u : V) :
    ∑ _ ∈ nbr F u, coeff F u ^ 2 ≤ 4 := by
  rw [sum_const, nbr_card, nsmul_eq_mul, coeff, mul_pow, source_sq]
  let d := (F.nbr u).length
  change (d:ℝ) * (max 1 (d:ℝ) * t d ^ 2) ≤ 4
  by_cases h : d = 0
  · simp [h]
  have hc : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  rw [max_eq_right hc]
  have hsq := pow_le_pow_left₀ (mul_nonneg (t_pos d).le (Nat.cast_nonneg d))
    (degree_t_le d) 2
  linarith only [hsq]

theorem cast_sumN (xs : List V) (nd : xs.Nodup) (f : V → ℕ) :
    (sumN xs f : ℝ) = ∑ v ∈ xs.toFinset, (f v:ℝ) := by
  rw [← Nat.cast_sum, List.sum_toFinset f nd]
  rfl

theorem to_univ [Fintype V] (all : ∀ v, v ∈ xs) : xs.toFinset = univ := by
  ext v
  simp [all]

theorem card_eq [Fintype V] (nd : xs.Nodup) (all : ∀ v, v ∈ xs) :
    Fintype.card V = xs.length := by
  rw [← card_univ, ← to_univ all, List.toFinset_card_of_nodup nd]

def raw [Fintype V] (F : Frame E) (M : StageZero.mat (V × V)) (u : V) : ℝ :=
  ∑ v, ∑ a ∈ nbr F v, coeff F v * Path.run F M u (fun _ => 1) (v,a)

def terminal [Fintype V] (F : Frame E) (M : StageZero.mat (V × V)) (n : ℕ) (u : V) : ℝ :=
  raw F M u / ((F.D:ℝ)*rho)^n

theorem raw_bound [Fintype V] (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (M : StageZero.mat (V × V)) (u : V) :
    raw F M u ^ 2 ≤ (4 * xs.length : ℝ) * Path.output F xs M u (fun _ => 1) := by
  let p := fun v a => (Path.run F M u (fun _ => 1) (v,a) : ℝ)
  have hCS := sum_mul_sq_le_sq_mul_sq
    (Finset.univ.sigma (α := fun _ : V => V) (nbr F))
    (fun w => coeff F w.1) (fun w => p w.1 w.2)
  simp only [sum_sigma] at hCS
  have hw : ∑ v, ∑ _ ∈ nbr F v, coeff F v ^ 2 ≤ (4 * xs.length : ℝ) := by
    calc
      _ ≤ ∑ _ : V, (4:ℝ) := sum_le_sum (fun v _ => coeff_sq F v)
      _ = _ := by rw [sum_const, card_univ, card_eq nd all, nsmul_eq_mul, mul_comm]
  have hp : (Path.output F xs M u (fun _ => 1) : ℝ) = ∑ v, ∑ a ∈ nbr F v, p v a ^ 2 := by
    unfold Path.output
    rw [cast_sumN xs nd, to_univ all]
    refine sum_congr rfl (fun v _ => ?_)
    rw [energy, cast_sumN _ (F.nd _)]
    simp only [Nat.cast_mul, nbr, p, sq]
  rw [hp]
  exact hCS.trans (mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _))

theorem scaled_column (F : Frame E) {n L R : ℕ} {M : StageZero.mat (V × V)}
    (cols : Path.ColumnBound F xs M n L R) (u : V) :
    (L:ℝ)^2 * Path.output F xs M u (fun _ => 1) ≤
      (R:ℝ)^2 * (F.D:ℝ)^(2*n) * (F.nbr u).length := by
  have hc := cols u (fun _ => 1)
  rw [energy, sn_const, one_mul, mul_one] at hc
  have h := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at h
  rw [mul_comm 2 n, pow_mul]
  linarith only [h]

theorem compress (x y z d k l r c : ℝ) (n : ℕ)
    (hx : x^2 ≤ (4*k)*y)
    (hy : l^2*y ≤ r^2*z^(2*n)*d)
    (hk : k*cap^(2*n) ≤ rho^(2*n))
    (hr : 2^50*r^2 ≤ cap^(2*n)*l^2)
    (hd : d ≤ c^2) (hd0 : 0 ≤ d) (hc : 0 < c)
    (hz : 0 < z) (hk0 : 0 ≤ k) (hl : 0 < l) :
    x / (z*rho)^n ≤ 1/100 * c := by
  have h1 : (2:ℝ)^50*k*r^2 ≤ rho^(2*n)*l^2 := by
    have p := mul_le_mul_of_nonneg_left hr hk0
    have q := mul_le_mul_of_nonneg_right hk (sq_nonneg l)
    linarith only [p, q]
  have h2 : (2:ℝ)^50*l^2*x^2 ≤ 4*l^2*(z*rho)^(2*n)*c^2 := by
    calc
      _ ≤ 2^50*l^2*((4*k)*y) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (4*2^50*k)*(l^2*y) := by ring
      _ ≤ (4*2^50*k)*(r^2*z^(2*n)*d) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = (2^50*k*r^2)*(4*z^(2*n))*d := by ring
      _ ≤ (rho^(2*n)*l^2)*(4*z^(2*n))*c^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hd hd0
          (by have := rho_pos; positivity)
      _ = _ := by rw [mul_pow]; ring
  have h3 : x^2 ≤ (1/100*c*(z*rho)^n)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^50*l^2 by positivity)
    rw [mul_comm 2 n, pow_mul] at h2
    have hs := sq_nonneg (l*(z*rho)^n*c)
    linarith only [h2, hs]
  have pos := pow_pos (mul_pos hz rho_pos) n
  exact (div_le_iff₀ pos).mpr ((le_abs_self x).trans (abs_le_of_sq_le_sq h3 (by positivity)))

/-- The terminal estimate (5), including the conversion from the exact
integer ColumnBound and the graph-order dependence on the length. -/
theorem error_bound [Fintype V] (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {M : StageZero.mat (V × V)} {n L R : ℕ} (hN : 10240*(xs.length.log2+1) ≤ n)
    (hL : 0 < L) (ratio : 2^50 * (R:ℝ)^2 ≤ (999389/1000000:ℝ)^(2*n) * (L:ℝ)^2)
    (cols : Path.ColumnBound F xs M n L R) (u : V) :
    terminal F M n u ≤ 1/100 * source F u := by
  exact compress _ _ _ _ _ _ _ _ _ (raw_bound F nd all M u) (scaled_column F cols u)
    (decay _ _ hN) ratio (by rw [source_sq]; exact le_max_right _ _) (Nat.cast_nonneg _)
    (source_pos _ _) (by exact_mod_cast F.pos) (Nat.cast_nonneg _) (by exact_mod_cast hL)

end
end Terminal31
#print axioms Terminal31.error_bound
