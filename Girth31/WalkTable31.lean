import Comparison31
import Data
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Sqrt

/-!
# Reading the checked integer table as a real comparison theorem

Only the estimates for the actual walks are assumed. The witness choices,
rounding inequalities, and all supersolution inequalities come from the
finite numerical certificate. The comparison itself is in Comparison31.
-/
namespace Comparison31
noncomputable section
open Check64
set_option maxHeartbeats 1500000

def err (m j : ℕ) : ℝ :=
  (if j ≤ 6 then ((m+j-15 : ℕ):ℝ) else 6*((m-j:ℕ):ℝ)) / 2^(m-j-2)

def extra (C : Row) (m j : ℕ) : ℝ :=
  if j ≤ 6 then err m j / 2^(2*j) else err m j * C (2*j)^2

def offset (m j : ℕ) : ℝ :=
  if j = 1 then err m j / 4 else 0

def Interpolates (C R : Row) (m j : ℕ) : Prop :=
  R (2*m) ≤ √((R (2*(m-j))+err m j)*(R (2*(m+j))+extra C m j)) + offset m j

/-- The estimates used on the graph side, for girth at least 29 and
no 30-cycle. These are independent of all tags, tables and rounding. -/
structure WalkBounds (C R : Row) : Prop where
  C0 : C 0 ≤ 1
  Cnonneg : ∀ i, 0 ≤ C i
  Rnonneg : ∀ k, 0 ≤ R k
  zero : ∀ k, 1 ≤ k → (k ≤ 28 ∨ k = 30 ∨ k = 32) → R k = 0
  cap : ∀ k, 17 ≤ k → k ≤ 4096 → R k ≤ 1/2^16
  basic : ∀ i, 1 ≤ i → i ≤ 2048 → 2*C i^2 ≤ C (i-1)^2 + R (2*i)
  refined : ∀ i l, 1 ≤ l → l ≤ 8 → l < i → 17 ≤ 2*i → 2*i-17 ≤ 2048 →
    2*C i^2 ≤ (1/2^l)*C (i-l-1)^2 + (√((l:ℝ)+1)/2^8)*C (2*i-17)
  split : ∀ p q, p ≤ 2048 → q ≤ 2048 → p+q+1 ≤ 4096 → R (p+q+1) ≤ C p*C q
  interp : ∀ m j, 17 ≤ m → 1 ≤ j → j+2 ≤ m → m+j ≤ 2048 → Interpolates C R m j
  cut : ∀ k, 64 ≤ k → k ≤ 2048 → k = 2^k.log2 →
    2*R k ≤ R (k-2)+2*collision R k
  special : ∃ V : ℝ, 0 ≤ V ∧ 2^32*V^2 ≤ 2 + 2^31*collision R 64 ∧
    2^9*R 62 ≤ correction C V 9 + R 44

def scale (x : Table) (i : ℕ) : ℝ := (x i:ℝ)/D

private theorem Dpos : (0:ℝ) < D := by
  exact_mod_cast (show 0 < D by decide)

private theorem total_eq (F : ℕ → ℕ) (k : ℕ) :
    (total F k : ℝ) = ∑ i ∈ Finset.range k, (F i:ℝ) := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, Nat.cast_add, ih, Finset.sum_range_succ, add_comm]

private theorem collision_eq (r : Table) (k : ℕ) :
    collision (scale r) k = (Check64.collision r k:ℝ)/(D:ℝ)^2 := by
  unfold collision Check64.collision
  rw [total_eq, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  split
  · unfold scale
    push_cast
    ring
  · simp

private theorem correction_eq (c : Table) (v j : ℕ) :
    correction (scale c) ((v:ℝ)/D) j = (Check64.correction c v j:ℝ)/(D:ℝ)^2 := by
  induction j with
  | zero => simp [correction, Check64.correction]
  | succ j ih =>
    rw [correction, Check64.correction, ih]
    unfold scale
    push_cast
    ring

private theorem ceil_le (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≤ ceiling a b * (b:ℝ) := by
  have h := Nat.lt_div_mul_add (a := a+b-1) hb
  exact_mod_cast (show a ≤ ceiling a b * b by unfold ceiling; omega)

private theorem refined_check {i l : ℕ} {c : Table}
    (le : c (i-l-1)^2 ≤ 2*c i^2*2^l)
    (sq : (l+1)*(D*c (2*i-17)*2^l)^2 ≤
      (2*c i^2*2^l - c (i-l-1)^2)^2*2^16) :
    (1/2^l)*scale c (i-l-1)^2 + (√((l:ℝ)+1)/2^8)*scale c (2*i-17)
      ≤ 2*scale c i^2 := by
  have de := Dpos
  have le' := (Nat.cast_le (α := ℝ)).mpr le
  have sq' := (Nat.cast_le (α := ℝ)).mpr sq
  rw [Nat.cast_mul _ (2^16), Nat.cast_pow (_-_) 2, Nat.cast_sub le] at sq'
  push_cast at sq' le'
  have t : √((l:ℝ)+1)*(D*(c (2*i-17):ℝ)*2^l) ≤
      (2*(c i:ℝ)^2*2^l - (c (i-l-1):ℝ)^2)*2^8 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
      (mul_nonneg (sub_nonneg.mpr le') (by positivity))
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow _ (2^8), ←pow_mul]
    norm_num at sq' ⊢; exact sq'
  unfold scale
  field_simp
  linarith only [t]

variable {C R : Row}

private theorem column {c r cut : Table} (h : WalkBounds C R) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ 2048)
    (test : columnTest c r cut i = true) :
    0 < scale c i ∧ Column C R (scale c) (scale r) i := by
  have d := Dpos
  unfold columnTest at test
  simp only [show (i == 0) = false by simp [show i ≠ 0 by omega], Bool.false_eq_true,
    ↓reduceIte] at test
  split at test
  · obtain ⟨pos, ok⟩ := of_decide_eq_true test
    refine ⟨by unfold scale; positivity, .basic (h.basic i hi hi') ?_⟩
    have t := (Nat.cast_le (α := ℝ)).mpr ok
    push_cast at t
    unfold scale
    field_simp
    linarith only [t]
  · obtain ⟨pos, lo, big, lt, mid, top, le, sq⟩ := of_decide_eq_true test
    exact ⟨by unfold scale; positivity,
      .refined (i-cut i-1) (2*i-17) _ _ (by omega) (by omega) top (by positivity)
        (by positivity) (h.refined i (cut i) lo big lt mid top) (refined_check le sq)⟩

private def rawE (m j : ℕ) :=
  if j ≤ 6 then ceiling (D*(m+j-15)) (2^(m-j-2)) else ceiling (D*(6*(m-j))) (2^(m-j-2))

private def rawG (c : Table) (m j : ℕ) :=
  if j ≤ 6 then ceiling (rawE m j) (2^(2*j)) else ceiling (rawE m j*c (2*j)^2) (D*D)

private def rawB (m j : ℕ) :=
  if j == 1 then ceiling (rawE m j) 4 else 0

theorem err_pos {m j : ℕ} (hm : 17 ≤ m) (hj : j+2 ≤ m) : 0 < err m j := by
  unfold err
  have a : 0 < m+j-15 := by omega
  have b : 0 < m-j := by omega
  split <;> positivity

private theorem err_up (m j : ℕ) : err m j ≤ (rawE m j:ℝ)/D := by
  have hp := Dpos
  unfold err rawE
  split
  · have b := ceil_le (D*(m+j-15)) (2^(m-j-2)) (by positivity)
    rw [Nat.cast_mul D _, Nat.cast_pow 2, Nat.cast_ofNat] at b
    field_simp
    linarith only [b]
  · have b := ceil_le (D*(6*(m-j))) (2^(m-j-2)) (by positivity)
    rw [Nat.cast_mul D _, Nat.cast_mul 6 _, Nat.cast_pow 2, Nat.cast_ofNat,
      Nat.cast_ofNat] at b
    field_simp
    linarith only [b]

private theorem extra_up (c : Table) (m j : ℕ) :
    extra (scale c) m j ≤ (rawG c m j:ℝ)/D := by
  have hp := Dpos
  unfold extra rawG
  split
  · have b := ceil_le (rawE m j) (2^(2*j)) (by positivity)
    rw [Nat.cast_pow 2, Nat.cast_ofNat] at b
    apply (div_le_div_of_nonneg_right (err_up m j) (by positivity : (0:ℝ) ≤ 2^(2*j))).trans
    field_simp
    linarith only [b]
  · have b := ceil_le (rawE m j*c (2*j)^2) (D*D) (Nat.mul_pos (by decide) (by decide))
    rw [Nat.cast_mul _ (_^2), Nat.cast_pow _ 2, Nat.cast_mul D D] at b
    apply (mul_le_mul_of_nonneg_right (err_up m j) (sq_nonneg _)).trans
    unfold scale
    field_simp
    linarith only [b]

private theorem offset_up (m j : ℕ) : offset m j ≤ (rawB m j:ℝ)/D := by
  have hp := Dpos
  by_cases eq : j = 1
  · simp only [offset, rawB, eq, ↓reduceIte, beq_self_eq_true]
    have b := ceil_le (rawE m 1) 4 (by decide)
    rw [Nat.cast_ofNat] at b
    apply (div_le_div_of_nonneg_right (err_up m 1) (by norm_num : (0:ℝ) ≤ 4)).trans
    field_simp
    linarith only [b]
  · simp [offset, rawB, eq]

private theorem interp_check {c r : Table} {k j m : ℕ}
    (hm : 17 ≤ m) (hj : j+2 ≤ m) (off : rawB m j ≤ r k)
    (cmp : (r (2*(m-j))+rawE m j)*(r (2*(m+j))+rawG c m j) ≤ (r k-rawB m j)^2) :
    offset m j ≤ scale r k ∧
    (scale r (2*(m-j))+err m j)*(scale r (2*(m+j))+extra (scale c) m j) ≤
      (scale r k-offset m j)^2 := by
  have hp := Dpos
  have he := err_pos hm hj
  have ext : 0 ≤ extra (scale c) m j := by unfold extra; split <;> positivity
  have bound : (rawB m j:ℝ)/D ≤ scale r k :=
    div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr off) hp.le
  have nn : 0 ≤ scale r (2*(m+j)) := by unfold scale; positivity
  refine ⟨(offset_up m j).trans bound, ?_⟩
  apply (mul_le_mul (add_le_add_right (err_up m j) _) (add_le_add_right (extra_up c m j) _)
    (add_nonneg nn ext) (by unfold scale; positivity)).trans
  apply le_trans _ (pow_le_pow_left₀ (sub_nonneg.mpr bound)
    (sub_le_sub_left (offset_up m j) _) 2)
  have b := (Nat.cast_le (α := ℝ)).mpr cmp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_sub off] at b
  unfold scale
  rw [←add_div, ←add_div, ←sub_div, div_pow, div_mul_div_comm, ←sq]
  exact div_le_div_of_nonneg_right b (by positivity)

private theorem interp {c r : Table} {k j : ℕ} (h : WalkBounds C R)
    (test : interpolation c r k j = true) : Return C R (scale c) (scale r) k := by
  let m := k/2
  change decide (k=2*m ∧ 17 ≤ m ∧ 1 ≤ j ∧ j+2 ≤ m ∧ m+j ≤ 2048 ∧
    rawB m j ≤ r k ∧ (r (2*(m-j))+rawE m j)*(r (2*(m+j))+rawG c m j)
      ≤ (r k-rawB m j)^2) = true at test
  obtain ⟨hk, hm, hj, lo, hi, off, cmp⟩ := of_decide_eq_true test
  have he := err_pos hm lo
  obtain ⟨hb, check⟩ := interp_check hm lo off cmp
  let g : ℝ := if j ≤ 6 then err m j / 2^(2*j) else 0
  let v : ℝ := if j ≤ 6 then 0 else err m j
  have hg : 0 ≤ g := by unfold g; split <;> positivity
  have hv : 0 ≤ v := by unfold v; split <;> positivity
  have extra_eq (X : Row) : extra X m j = g+v*X (2*j)^2 := by
    unfold extra g v
    split <;> ring
  rw [extra_eq] at check
  refine .interp (2*(m-j)) (2*(m+j)) (2*j) (err m j) g v (offset m j)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he hg hv
    (by unfold offset; split <;> positivity) ?_ hb check
  by_cases le : R k ≤ offset m j
  · exact .inl le
  right
  have step := h.interp m j hm hj lo hi
  unfold Interpolates at step
  rw [← hk, extra_eq] at step
  have L := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge le)) (sub_le_iff_le_add.mpr step) 2
  have a := h.Rnonneg (2*(m-j))
  have d := h.Rnonneg (2*(m+j))
  rw [Real.sq_sqrt (by positivity)] at L
  exact L

private theorem capped {k : ℕ} {r : Table} (h : WalkBounds C R) (hk : 17 ≤ k)
    (hk' : k ≤ 4096) (check : D ≤ 2^16*r k) : R k ≤ scale r k := by
  have t := (Nat.cast_le (α := ℝ)).mpr check
  have hp := Dpos
  apply (h.cap k hk hk').trans
  unfold scale
  push_cast at t
  field_simp
  linarith only [t]

private theorem checkedReturn {c r tag root : Table} (h : WalkBounds C R) (k : ℕ)
    (hk : 33 ≤ k) (hk' : k ≤ 4096)
    (test : returnTest c r tag root k = true) :
    Return C R (scale c) (scale r) k := by
  have hp := Dpos
  dsimp only [returnTest] at test
  split at test
  · split at test
    · omega
    split at test
    · omega
    obtain ⟨le, _⟩ := of_decide_eq_true test
    omega
  split at test
  · obtain ⟨lo,check⟩ := of_decide_eq_true test
    exact .start (capped h lo hk' check)
  split at test
  · obtain ⟨lo,hi,power,check⟩ := of_decide_eq_true test
    refine .cut lo (h.cut k lo hi power) ?_
    have t := (Nat.cast_le (α := ℝ)).mpr check
    push_cast at t
    rw [collision_eq]
    unfold scale
    field_simp
    linarith only [t]
  split at test
  · obtain ⟨eq,sq,check⟩ := of_decide_eq_true test
    obtain ⟨V,hV,s,b⟩ := h.special
    refine .special eq V ((root 32:ℝ)/D) hV (by positivity) s ?_ b ?_
    · have t := (Nat.cast_le (α := ℝ)).mpr sq
      push_cast at t
      rw [collision_eq]
      field_simp
      linarith only [t]
    · have t := (Nat.cast_le (α := ℝ)).mpr check
      push_cast at t
      rw [correction_eq]
      unfold scale
      field_simp
      linarith only [t]
  split at test
  · obtain ⟨a,b,eq,check⟩ := of_decide_eq_true test
    refine .split _ _ a b eq (by simpa only [eq] using h.split _ _ a b (by omega)) ?_
    have t := (Nat.cast_le (α := ℝ)).mpr check
    push_cast at t
    unfold scale
    field_simp
    linarith only [t]
  exact interp h test

set_option maxRecDepth 30000 in
set_option maxHeartbeats 75000000 in
private theorem posRad : ∀ k, 33 ≤ k → k ≤ 4096 → 0 < rad k := by
  have h : allTest (fun i => decide (33 ≤ i → 0 < rad i)) 4097 = true := by decide +kernel
  intro k hk hk'
  exact (of_decide_eq_true (readTest h k (by omega))) hk

theorem of_walkBounds (h : WalkBounds C R) :
    (∀ i, i ≤ 2048 → C i ≤ scale col i) ∧ (∀ k, 1 ≤ k → k ≤ 4096 → R k ≤ scale rad k) := by
  have hp := Dpos
  have zeroCol : scale col 0 = 1 := by
    have eq : col 0 = D := by decide +kernel
    unfold scale
    rw [eq, div_self hp.ne']
  have first := Check64.validated
  refine simultaneous ⟨h.C0.trans_eq zeroCol.symm, h.Cnonneg, h.Rnonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases eq : i = 0
    · rw [eq, zeroCol]; norm_num
    exact (column h i (by omega) hi (first.columns i (by omega))).1
  · intro k
    unfold scale
    positivity
  · intro k hk hk'
    have t := posRad k hk hk'
    unfold scale
    positivity
  · intro k hk hk'
    by_cases small : k ≤ 28 ∨ k = 30 ∨ k = 32
    · rw [h.zero k hk small]
      unfold scale
      positivity
    apply capped h (by omega) (by omega)
    rcases (show k = 29 ∨ k = 31 by omega) with eq|eq <;> rw [eq] <;> decide +kernel
  · intro i hi hi'
    exact (column h i hi hi' (first.columns i (by omega))).2
  · intro k hk hk'
    exact checkedReturn h k hk hk' (first.returns k (by omega))

end
end Comparison31
#print axioms Comparison31.of_walkBounds
