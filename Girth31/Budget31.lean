import Shift
import WindowData
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Passing between the exact natural certificates and analytic budgets.
The real numbers below only majorize rational witnesses of an NNcut. -/
namespace Girth31
open StageZero Finset
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 90000
noncomputable section

def Covers (X : NNcut) (x : ℝ) : Prop :=
  ∃ L R : ℕ, 0 < L ∧ X.upper L R ∧ (R:ℝ) ≤ x*L

theorem Covers.mono {X : NNcut} {x y : ℝ} (h : Covers X x) (le : x ≤ y) :
    Covers X y := by
  obtain ⟨l,r,hl,p,b⟩ := h
  exact ⟨l,r,hl,p,b.trans (by gcongr)⟩

def Allow (r : ℕ → NNcut) (t : ℕ) (a cost loss : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ i, i < t → 0 ≤ w i ∧ Covers (r (i+1)) (w i * a^i)) ∧
    80 * ∑ i ∈ range t, ((i:ℝ)+1)*w i ≤ cost ∧
    2 * ∑ i ∈ range t, w i ≤ loss

variable {r : ℕ → NNcut} {t A B : ℕ} {a cost loss : ℝ}

private theorem align (w : ℕ → ℝ) (ha : 0 < A) (hb : 0 < B)
    (h : ∀ i, i < t → Covers (r (i+1)) (w i * ((A:ℝ)/B)^i)) :
    ∃ (s : ℕ) (f : ℕ → ℕ), 0 < s ∧ ∀ i, i < t →
      (r (i+1)).upper (s * B^i) (f i * A^i) ∧ (f i:ℝ) ≤ s * w i := by
  induction t with
  | zero => exact ⟨1, fun _ => 0, by decide, fun _ hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨s,f,hs,old⟩ := ih fun i hi => h i (by omega)
    obtain ⟨l,y,hl,val,ineq⟩ := h n (by omega)
    let m := l*A^n
    have hm : 0 < m := by unfold m; positivity
    refine ⟨m*s, fun i => if i=n then y*B^n*s else m*f i, Nat.mul_pos hm hs, ?_⟩
    intro i hi
    dsimp only
    by_cases eq : i=n
    · subst i
      rw [if_pos rfl]
      constructor
      · apply (r (n+1)).mono hl (by positivity) _ val
        unfold m
        exact le_of_eq (by ring)
      · rw [div_pow] at ineq
        have bpos : (0:ℝ) < B := by positivity
        field_simp at ineq
        unfold m
        push_cast
        calc
          _ ≤ (w n * A^n * l) * s := by gcongr
          _ = _ := by ring
    · rw [if_neg eq]
      obtain ⟨p,q⟩ := old i (by omega)
      constructor
      · simpa only [Nat.mul_assoc] using NNcut.rescale p (Nat.mul_pos hs (Nat.pow_pos hb)) hm
      · push_cast
        rw [mul_assoc]
        gcongr

theorem sn_real (t : ℕ) (f : ℕ → ℕ) :
    (sumN (List.range t) f : ℝ) = ∑ i ∈ range t, (f i:ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, sn_append, sn_cons, sn_nil, Nat.add_zero, Nat.cast_add,
      ih, sum_range_succ]

theorem Allow.short (h : Allow r t ((A:ℝ)/B) cost loss)
    (ha : 0 < A) (hb : 0 < B) (le : cost ≤ 1) : Low.Short r t A B := by
  obtain ⟨w,hw,hwc,_⟩ := h
  obtain ⟨s,f,hs,p⟩ := align w ha hb (fun i hi => (hw i hi).2)
  refine ⟨s,f,hs,?_,fun i hi => (p i hi).1⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, sn_real]
  push_cast
  calc
    _ ≤ 80 * ∑ i ∈ range t, ((i:ℝ)+1)*(s*w i) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (p i (mem_range.mp hi)).2 (by positivity)
    _ = s * (80 * ∑ i ∈ range t, ((i:ℝ)+1)*w i) := by
      simp_rw [mul_left_comm ((_ : ℝ)+1) (s:ℝ), ← Finset.mul_sum]
      ring
    _ ≤ s := by simpa using mul_le_mul_of_nonneg_left (hwc.trans le) (Nat.cast_nonneg (α := ℝ) s)

theorem Allow.grow {u : ℕ} {b c d : ℝ}
    (h : Allow r t a cost loss) (ht : t ≤ u) (ha : 0 ≤ a) (hab : a ≤ b)
    (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i)
    (new : ∀ i, t ≤ i → i < u → Covers (r (i+1)) (v i * b^i))
    (bud : cost + 80 * ∑ i ∈ range u, ((i:ℝ)+1)*v i ≤ c)
    (los : loss + 2 * ∑ i ∈ range u, v i ≤ d) :
    Allow r u b c d := by
  obtain ⟨w,hw,old,est⟩ := h
  let f (i : ℕ) := if i<t then w i else 0
  have pos (i : ℕ) : 0 ≤ f i := by
    unfold f
    split
    · exact (hw i ‹_›).1
    · exact le_rfl
  have eq (g : ℕ → ℝ) : ∑ i ∈ range u, g i*f i = ∑ i ∈ range t, g i*w i := by
    rw [← Finset.sum_subset (range_mono ht) (f := fun i => g i*f i)
      (fun i _ hi => by simp [f,mem_range.not.mp hi])]
    exact sum_congr rfl (fun i hi => by simp [f,mem_range.mp hi])
  refine ⟨fun i => f i + v i,?_,?_,?_⟩
  · intro i hi
    refine ⟨add_nonneg (pos i) (hv i),?_⟩
    by_cases lt : i < t
    · apply (hw i lt).2.mono
      have e : f i = w i := if_pos lt
      rw [← e]
      exact mul_le_mul (le_add_of_nonneg_right (hv i)) (pow_le_pow_left₀ ha hab i)
        (pow_nonneg ha i) (add_nonneg (pos i) (hv i))
    · exact (new i (le_of_not_gt lt) hi).mono
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (pos i)) (pow_nonneg (ha.trans hab) _))
  · simp_rw [mul_add, sum_add_distrib]
    rw [eq (fun i => (i:ℝ)+1), mul_add]
    linarith
  · have e : ∑ i ∈ range u, f i = ∑ i ∈ range t, w i := by simpa using eq (fun _ => 1)
    rw [sum_add_distrib,e,mul_add]
    linarith

theorem series (x : ℝ) (hx : 0 ≤ x) (hlt : x < 1) (n : ℕ) :
    (∑ j ∈ range n, x^j) ≤ 1/(1-x) ∧
    (∑ j ∈ range n, ((j:ℝ)+1)*x^j) ≤ 1/(1-x)^2 := by
  have a : (1-x)*(∑ j ∈ range n, x^j) = 1-x^n := by
    induction n with
    | zero => simp
    | succ i ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  have b : (1-x)*(∑ j ∈ range n, ((j:ℝ)+1)*x^j) =
      (∑ j ∈ range n, x^j) - (n:ℝ)*x^n := by
    clear a
    induction n with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih, pow_succ]
      push_cast
      ring
  have p : 0 < 1-x := by linarith
  refine ⟨(le_div_iff₀ p).mpr ?_, (le_div_iff₀ (sq_pos_of_pos p)).mpr ?_⟩
  · rw [mul_comm, a]
    exact sub_le_self _ (by positivity)
  · rw [sq, ← mul_assoc, mul_comm (∑ j ∈ range n, ((j:ℝ)+1)*x^j) (1-x), b, sub_mul, mul_comm (∑ j ∈ range n, x^j) (1-x), a]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

end
end Girth31
