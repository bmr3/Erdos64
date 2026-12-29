import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-!
# Simultaneous comparison of the walk radii

This is the circularity argument in Section 5 of the walk proof. Variables
`C,R` denote the actual column norms and return radii. Lowercase `c,r` are
proposed upper tables. Each witness pairs an analytic inequality and its
oppositely directed numerical check. No acyclicity assumption is imposed.
-/
namespace Comparison31
noncomputable section

abbrev Row := ℕ → ℝ

/-- Weighted excess produced by cutting a walk at a repeated vertex. -/
def collision (R : Row) (k : ℕ) : ℝ :=
  ∑ q ∈ Finset.range k, if 17 ≤ q ∧ q+17 ≤ k then q*R q*R (k-q) else 0

/-- Cleared version of the nine corrections in equation (7). -/
def correction (C : Row) (v : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 2*correction C v j + 2*v*C (29-2*j)

/-- Equations (1) and (2). The refined form needs only the signs
of the coefficients and the exponents of the contributing columns. -/
inductive Column (C R c r : Row) (i : ℕ) : Prop
| basic (bound : 2*C i^2 ≤ C (i-1)^2 + R (2*i))
        (check : c (i-1)^2 + r (2*i) ≤ 2*c i^2)
| refined (p q : ℕ) (α β : ℝ)
    (hp : p < i) (hq : q < 2*i) (hq' : q ≤ 2048)
    (ha : 0 ≤ α) (hb : 0 ≤ β)
    (bound : 2*C i^2 ≤ α*C p^2 + β*C q)
    (check : α*c p^2 + β*c q ≤ 2*c i^2)

/-- Equations (1), (4) through (7) and the absolute starting estimates.
In the two interpolation cases, use `g + v*C w^2` with either `g` or `v` zero.
The first disjunct in `bound` avoids squaring a possibly negative difference. -/
inductive Return (C R c r : Row) (k : ℕ) : Prop
| start (bound : R k ≤ r k)
| split (p q : ℕ) (hp : p ≤ 2048) (hq : q ≤ 2048)
    (hk : p+q+1=k) (bound : R k ≤ C p*C q) (check : c p*c q ≤ r k)
| interp (a d w : ℕ) (e g v b : ℝ)
    (ha : 2 ≤ a) (hd : 33 ≤ d) (hd' : d ≤ 4096) (ha' : a ≤ 4096)
    (hw : 2*w < d) (hk : a+d=2*k)
    (he : 0 < e) (hg : 0 ≤ g) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (bound : R k ≤ b ∨ (R k-b)^2 ≤ (R a+e)*(R d+(g+v*C w^2)))
    (offset : b ≤ r k)
    (check : (r a+e)*(r d+(g+v*c w^2)) ≤ (r k-b)^2)
| cut (hk : 64 ≤ k)
    (bound : R (k-2) + 2*collision R k ≥ 2*R k)
    (check : r (k-2) + 2*collision r k ≤ 2*r k)
| special (hk : k = 62) (V v : ℝ) (hV : 0 ≤ V) (hv : 0 ≤ v)
    (square : 2^32*V^2 ≤ 2 + 2^31*collision R 64)
    (sqcheck : 2 + 2^31*collision r 64 ≤ 2^32*v^2)
    (bound : 2^9*R 62 ≤ correction C V 9 + R 44)
    (check : correction c v 9 + r 44 ≤ 2^9*r 62)

structure Rules (C R c r : Row) : Prop where
  C0 : C 0 ≤ c 0
  Cnonneg : ∀ i, 0 ≤ C i
  Rnonneg : ∀ k, 0 ≤ R k
  cpos : ∀ i, i ≤ 2048 → 0 < c i
  rnonneg : ∀ k, 0 ≤ r k
  rpos : ∀ k, 33 ≤ k → k ≤ 4096 → 0 < r k
  init : ∀ k, 1 ≤ k → k ≤ 32 → R k ≤ r k
  columns : ∀ i, 1 ≤ i → i ≤ 2048 → Column C R c r i
  returns : ∀ k, 33 ≤ k → k ≤ 4096 → Return C R c r k

/-- Insert one constraint at a time. If it is violated, raise the scale
until the new constraint is tight, retaining every earlier inequality. -/
private theorem attain (X x : Row) (N : ℕ)
    (hx : ∀ i, i ≤ N → 0 ≤ x i) (base : X 0 ≤ x 0)
    (nonzero : ∀ i, i ≤ N → x i = 0 → X i ≤ x i) :
    ∃ t : ℝ, 1 ≤ t ∧ (∀ i, i ≤ N → X i ≤ t^i*x i) ∧
      (1 < t → ∃ i, 1 ≤ i ∧ i ≤ N ∧ 0 < x i ∧ X i = t^i*x i) := by
  induction N with
  | zero =>
    refine ⟨1, le_rfl, ?_, fun ht => (lt_irrefl _ ht).elim⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using base
  | succ N ih =>
    obtain ⟨t,ht,hfit,hbind⟩ :=
      ih (fun i h => hx i (by omega)) (fun i h => nonzero i (by omega))
    by_cases ok : X (N+1) ≤ t^(N+1)*x (N+1)
    · refine ⟨t, ht, ?_, ?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl|lt
        · exact ok
        exact hfit i (by omega)
      · intro h
        obtain ⟨i, hi, hi', hpos, hb⟩ := hbind h
        exact ⟨i, hi, by omega, hpos, hb⟩
    have hp : 0 < x (N+1) := by
      rcases (hx _ le_rfl).eq_or_lt with eq|lt
      · have h := nonzero (N+1) le_rfl eq.symm
        rw [←eq, mul_zero] at ok
        exact (ok (h.trans_eq eq.symm)).elim
      exact lt
    let u := max t (X (N+1)/x (N+1))
    have htu : t ≤ u := le_max_left _ _
    have high : X (N+1) ≤ u^(N+1)*x (N+1) :=
      (div_le_iff₀ hp).mp ((le_max_right _ _).trans
        (le_self_pow₀ (ht.trans htu) (Nat.succ_ne_zero _)))
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc htu
      (((continuous_id' : Continuous (fun y : ℝ => y)).pow (N+1)).mul
        (continuous_const (y := x (N+1)))).continuousOn
      (show X (N+1) ∈ Set.Icc (t^(N+1)*x (N+1)) (u^(N+1)*x (N+1)) from
        ⟨(lt_of_not_ge ok).le, high⟩)
    refine ⟨z, ht.trans hz.1, ?_, fun _ => ⟨N+1, by omega, le_rfl, hp, hz'.symm⟩⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact hz'.symm.le
    exact (hfit _ (by omega)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans ht) hz.1 i) (hx i hi))

variable {C R c r : Row} {t : ℝ}

private def Fits (C R c r : Row) (t : ℝ) : Prop :=
  (∀ i, i ≤ 2048 → C i ≤ t^i*c i) ∧
  (∀ k, 1 ≤ k → k ≤ 4096 → R k ≤ t^(k-1)*r k)

private theorem larger {x y : ℝ} {u v : ℕ} (ht : 1 ≤ t)
    (hy : 0 ≤ y) (hu : x ≤ t^u*y) (huv : u ≤ v) :
    x ≤ t^v*y :=
  hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht huv) hy)

private theorem square_le {x y : ℝ} {i : ℕ} (hx : 0 ≤ x) (h : x ≤ t^i*y) :
    x^2 ≤ t^(i*2)*y^2 := by
  rw [pow_mul, ←mul_pow]
  exact pow_le_pow_left₀ hx h 2

private theorem strictColumn (h : Rules C R c r) (ht : 1 < t)
    (f : Fits C R c r t) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2048) :
    C i < t^i*c i := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hp := h.cpos i hi'
  let u := t^(2*i-1)
  have hu : 0 ≤ u := (pow_pos ht0 _).le
  have sq (p : ℕ) (pp : p < i) : C p^2 ≤ u*c p^2 :=
    larger ht.le (sq_nonneg _) (square_le (h.Cnonneg p) (f.1 p (by omega))) (by omega)
  have left : 2*C i^2 ≤ u*(2*c i^2) := by
    cases h.columns i hi hi' with
    | basic bound check =>
      apply bound.trans
      exact (add_le_add (sq (i-1) (by omega)) (f.2 (2*i) (by omega) (by omega))).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left check hu)
    | refined p q α β pp hq hq' ha hb bound check =>
      have hn := larger ht.le (h.cpos q hq').le (f.1 q hq') (show q ≤ 2*i-1 by omega)
      apply bound.trans
      have L := add_le_add (mul_le_mul_of_nonneg_left (sq p pp) ha)
        (mul_le_mul_of_nonneg_left hn hb)
      apply L.trans
      calc
        _ = u*(α*c p^2 + β*c q) := by unfold u; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left check hu
  have right : u*(2*c i^2) < 2*(t^i*c i)^2 := by
    calc
      _ < t^(2*i)*(2*c i^2) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_right₀ ht (by omega : 2*i-1 < 2*i)) (by positivity)
      _ = _ := by rw [mul_comm 2 i, pow_mul]; ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (lt_of_mul_lt_mul_left (left.trans_lt right) (by norm_num : (0:ℝ) ≤ 2))

private theorem collisionScale (h : Rules C R c r) (ht : 1 < t)
    (f : Fits C R c r t) (k : ℕ) (hk : k ≤ 4096) :
    collision R k ≤ t^(k-2)*collision r k := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  unfold collision
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro q _
  split
  next cut =>
    have a := f.2 q (by omega) (by omega)
    have d := f.2 (k-q) (by omega) (by omega)
    have nn := h.rnonneg q
    calc
      _ ≤ q * (t^(q-1)*r q) * (t^(k-q-1)*r (k-q)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity))
          d (h.Rnonneg _) (by positivity)
      _ = _ := by
        rw [show k-2 = q-1 + (k-q-1) by omega, pow_add]
        ring
  next => simp

private theorem correctionScale (h : Rules C R c r) (ht : 1 < t)
    (f : Fits C R c r t) {V v : ℝ}
    (hv : 0 ≤ v) (scale : V ≤ t^31*v) (j : ℕ) :
    correction C V j ≤ t^60*correction c v j := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  induction j with
  | zero => simp [correction]
  | succ j ih =>
    rw [correction, correction, mul_add]
    apply add_le_add
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
    · let w := 29-2*j
      have hw : w ≤ 2048 := by unfold w; omega
      have col := larger ht.le (h.cpos w hw).le (f.1 w hw) (show w ≤ 29 by unfold w; omega)
      calc
        _ ≤ 2*(t^31*v)*(t^29*c w) :=
          mul_le_mul (mul_le_mul_of_nonneg_left scale (by norm_num)) col
            (h.Cnonneg _) (by positivity)
        _ = _ := by unfold w; ring

private theorem specialScale (h : Rules C R c r) (ht : 1 < t)
    (f : Fits C R c r t) {V v : ℝ} (hv : 0 ≤ v)
    (square : 2^32*V^2 ≤ 2 + 2^31*collision R 64)
    (sqcheck : 2 + 2^31*collision r 64 ≤ 2^32*v^2)
    (bound : 2^9*R 62 ≤ correction C V 9 + R 44)
    (check : correction c v 9 + r 44 ≤ 2^9*r 62) :
    R 62 < t^(62-1)*r 62 := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have scale : V ≤ t^31*v := by
    have hcoll : collision R 64 ≤ t^62*collision r 64 :=
      collisionScale h ht f 64 (by decide)
    have L : 2^32*V^2 ≤ 2^32*(t^31*v)^2 :=
      calc
        _ ≤ _ := square
        _ ≤ t^62*2 + 2^31*(t^62*collision r 64) :=
          add_le_add (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ ht.le))
            (mul_le_mul_of_nonneg_left hcoll (by positivity))
        _ = t^62*(2+2^31*collision r 64) := by ring
        _ ≤ t^62*(2^32*v^2) := mul_le_mul_of_nonneg_left sqcheck (by positivity)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
      (le_of_mul_le_mul_left L (by positivity))
  have back := larger ht.le (h.rnonneg 44) (f.2 44 (by decide) (by decide))
    (show 44-1 ≤ 60 by decide)
  have L : 2^9*R 62 ≤ t^60*(2^9*r 62) := by
    apply bound.trans
    apply (add_le_add (correctionScale h ht f hv scale 9) back).trans
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left check (by positivity)
  have p := h.rpos 62 (by decide) (by decide)
  rw [mul_left_comm] at L
  exact (le_of_mul_le_mul_left L (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ ht (by decide : 60 < 62-1)) p)

/-- The two factors of the interpolation formula have exponents summing
to `2*(k-1)`. The first is strictly improved by its positive constant. -/
private theorem interpolationScale (h : Rules C R c r) (ht : 1 < t)
    (f : Fits C R c r t) {k a d w : ℕ} {e g v b : ℝ} (kr : 0 < r k)
    (ha : 2 ≤ a) (hd : 33 ≤ d) (hd' : d ≤ 4096) (ha' : a ≤ 4096)
    (hw : 2*w < d) (hk : a+d=2*k)
    (he : 0 < e) (hg : 0 ≤ g) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (bound : R k ≤ b ∨ (R k-b)^2 ≤ (R a+e)*(R d+(g+v*C w^2)))
    (offset : b ≤ r k)
    (check : (r a+e)*(r d+(g+v*c w^2)) ≤ (r k-b)^2) :
    R k < t^(k-1)*r k := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  rcases bound with old|ineq
  · exact (old.trans offset).trans_lt (lt_mul_of_one_lt_left kr (one_lt_pow₀ ht (by omega)))
  have first : R a + e < t^(a-1)*(r a+e) := by
    rw [mul_add]
    exact add_lt_add_of_le_of_lt (f.2 a (by omega) ha')
      (lt_mul_of_one_lt_left he (one_lt_pow₀ ht (by omega)))
  have second : R d+(g+v*C w^2) ≤ t^(d-1)*(r d+(g+v*c w^2)) := by
    have sq := larger ht.le (sq_nonneg _) (square_le (h.Cnonneg w) (f.1 w (by omega)))
      (show w*2 ≤ d-1 by omega)
    rw [mul_add, mul_add, mul_left_comm _ v]
    exact add_le_add (f.2 d (by omega) hd') (add_le_add
      (le_mul_of_one_le_left hg (one_le_pow₀ ht.le)) (mul_le_mul_of_nonneg_left sq hv))
  have left : (R k-b)^2 < (t^(k-1)*(r k-b))^2 := by
    have hr := h.rpos d hd hd'
    have hR := h.Rnonneg a
    calc
      _ ≤ _ := ineq
      _ ≤ (R a+e)*(t^(d-1)*(r d+(g+v*c w^2))) :=
        mul_le_mul_of_nonneg_left second (by positivity)
      _ < (t^(a-1)*(r a+e))*(t^(d-1)*(r d+(g+v*c w^2))) :=
        mul_lt_mul_of_pos_right first (by positivity)
      _ = t^((k-1)*2)*((r a+e)*(r d+(g+v*c w^2))) := by
        rw [show (k-1)*2 = a-1+(d-1) by omega, pow_add]
        ring
      _ ≤ t^((k-1)*2)*(r k-b)^2 := mul_le_mul_of_nonneg_left check (by positivity)
      _ = _ := by rw [pow_mul, mul_pow]
  have diff := lt_of_pow_lt_pow_left₀ 2
    (mul_nonneg (pow_pos ht0 _).le (sub_nonneg.mpr offset)) left
  rw [mul_sub] at diff
  have hb' : b ≤ t^(k-1)*b := le_mul_of_one_le_left hb (one_le_pow₀ ht.le)
  exact (sub_lt_sub_iff_right b).mp (diff.trans_le (sub_le_sub_left hb' _))

private theorem strictReturn (h : Rules C R c r) (ht : 1 < t)
    (f : Fits C R c r t) (k : ℕ) (k1 : 2 ≤ k) (k2 : k ≤ 4096) (pos : 0 < r k) :
    R k < t^(k-1)*r k := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have start : r k < t^(k-1)*r k :=
    lt_mul_of_one_lt_left pos (one_lt_pow₀ ht (by omega))
  by_cases small : k ≤ 32
  · exact (h.init k (by omega) small).trans_lt start
  cases h.returns k (by omega) k2 with
  | start bound => exact bound.trans_lt start
  | split p q hp hq hk bound check =>
    have xp := h.cpos p hp
    have xq := h.cpos q hq
    have prod : C p*C q < t^p*c p*(t^q*c q) := by
      by_cases pp : 1 ≤ p
      · exact (mul_le_mul_of_nonneg_left (f.1 q hq) (h.Cnonneg p)).trans_lt
          (mul_lt_mul_of_pos_right (strictColumn h ht f p pp hp) (by positivity))
      exact (mul_le_mul_of_nonneg_right (f.1 p hp) (h.Cnonneg q)).trans_lt
          (mul_lt_mul_of_pos_left (strictColumn h ht f q (by omega) hq) (by positivity))
    apply (bound.trans_lt prod).trans_le
    rw [show k-1=p+q by omega, pow_add, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left check (by positivity)
  | interp a d w e g v b ha hd hd' ha' hw hk he hg hv hb bound offset check =>
    exact interpolationScale h ht f pos ha hd hd' ha' hw hk he hg hv hb bound offset check
  | special hk V v _ hv square sqcheck bound check =>
    subst k
    exact specialScale h ht f hv square sqcheck bound check
  | cut hk bound check =>
    have prev := larger ht.le (h.rnonneg (k-2)) (f.2 (k-2) (by omega) (by omega))
      (show k-2-1 ≤ k-2 by omega)
    have L : 2*R k ≤ t^(k-2)*(2*r k) := by
      apply bound.trans
      apply (add_le_add prev (mul_le_mul_of_nonneg_left (collisionScale h ht f k k2)
        (by norm_num : (0:ℝ) ≤ 2))).trans
      rw [mul_left_comm 2, ←mul_add]
      exact mul_le_mul_of_nonneg_left check (by positivity)
    rw [mul_left_comm] at L
    exact (le_of_mul_le_mul_left L (by norm_num)).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ ht (by omega)) pos)

/-- Cyclic comparison for both finite families, with weights i and k-1.
No upper estimate on the actual norms at positive indices beyond the
initial values and the recurrences is needed. -/
theorem simultaneous (h : Rules C R c r) :
    (∀ i, i ≤ 2048 → C i ≤ c i) ∧ (∀ k, 1 ≤ k → k ≤ 4096 → R k ≤ r k) := by
  obtain ⟨s, hs, fs, bs⟩ := attain C c 2048 (fun i hi => (h.cpos i hi).le) h.C0
    (fun i hi hz => ((h.cpos i hi).ne' hz).elim)
  obtain ⟨u, hu, fu, bu⟩ := attain (fun i => R (i+1)) (fun i => r (i+1)) 4095
    (fun i _ => h.rnonneg (i+1)) (h.init 1 le_rfl (by decide)) (by
      intro i hi hz
      by_cases small : i+1 ≤ 32
      · exact h.init (i+1) (by omega) small
      exact ((h.rpos (i+1) (by omega) (by omega)).ne' hz).elim)
  have both {t : ℝ} (st : s ≤ t) (ut : u ≤ t) : Fits C R c r t := by
    constructor
    · intro i hi
      exact (fs i hi).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hs) st i) (h.cpos i hi).le)
    · intro k hk hk'
      obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
      rw [Nat.add_sub_cancel]
      exact (fu i (by omega)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hu) ut i) (h.rnonneg _))
  have result : Fits C R c r 1 := by
    rcases le_total u s with le|le
    · have fit := both le_rfl le
      rcases hs.eq_or_lt with eq|lt
      · exact eq.symm ▸ fit
      obtain ⟨i, hi, hi', _, eq⟩ := bs lt
      exact ((strictColumn h lt fit i hi hi').ne eq).elim
    · have fit := both le le_rfl
      rcases hu.eq_or_lt with eq|lt
      · exact eq.symm ▸ fit
      obtain ⟨i, hi, hi', pos, eq⟩ := bu lt
      have falsehood := strictReturn h lt fit (i+1) (by omega) (by omega) pos
      rw [Nat.add_sub_cancel] at falsehood
      exact (falsehood.ne eq).elim
  simpa [Fits] using result

end
end Comparison31
#print axioms Comparison31.simultaneous
