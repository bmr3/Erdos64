import Terminal31

/-!
# Girth31 — finite simple paths and the last-edge recurrence

Use the same canonical walk representation as StageZero. Each word
carries its length, so that a finite set of such words can combine many
different lengths. All trial extensions split exactly into retained paths,
first repetitions, and simple paths cut off by the length horizon.
-/

namespace Trails31
noncomputable section
open Classical Finset Matrix31 Terminal31 StageZero StageZero.Survival

abbrev Word (V : Type) := ℕ × (ℕ → V)

variable {V : Type} {E : V → V → Prop} {u v : V} {n k : ℕ}

def prev (w : Word V) (v : V) : Prop := 0 < w.1 ∧ w.2 (w.1-1) = v

def weight (F : Frame E) (w : Word V) : ℝ :=
  source F (w.2 0) * (paid F w.2 w.1 : ℝ) / ((F.D:ℝ)*rho)^w.1

theorem weight_nonneg (F : Frame E) (w : Word V) : 0 ≤ weight F w :=
  div_nonneg (mul_nonneg (source_pos F _).le (Nat.cast_nonneg _))
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) rho_pos.le) _)

theorem t_scale (F : Frame E) (v : V) :
    t (F.nbr v).length = (F.w v : ℝ) / ((F.D:ℝ)*rho) := by
  have hd : (0:ℝ) < F.D := by exact_mod_cast F.pos
  have hp := rho_pos
  have hm : (0:ℝ) < ((max 2 ((F.nbr v).length-1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < max 2 ((F.nbr v).length-1))
  have h : ((max 2 ((F.nbr v).length-1) : ℕ) : ℝ) * F.w v = F.D :=
    by exact_mod_cast F.scale v
  unfold t
  field_simp
  linarith only [h]

theorem weight_succ (F : Frame E) (x : ℕ → V) (k : ℕ) :
    weight F (k+1,x) = t (F.nbr (x k)).length * weight F (k,canon k x) := by
  have he := paid_congr F (x := canon k x) (y := x) (k := k) (fun _ h => canon_eval x h)
  simp only [weight, canon_eval _ (Nat.zero_le k), paid_succ, he, t_scale, pow_succ,
    Nat.cast_mul]
  ring

/-- A finite superset of canonical walks of length at most n. -/
def book [Fintype V] (C : Path.Catalog E) (n : ℕ) : Finset (Word V) :=
  (range (n+1)).biUnion fun k => univ.biUnion fun v =>
    ((C.words v k).toFinset.image (fun x => (k,x)))

structure Valid (E : V → V → Prop) (u : V) (w : Word V) : Prop where
  walk : Walk E w.2 w.1
  nb : NB w.2 w.1
  canonical : canon w.1 w.2 = w.2
  sink : w.2 w.1 = u

theorem Valid.prev_mem {w : Word V} (F : Frame E) (h : Valid E u w)
    (hp : 0 < w.1) : w.2 (w.1-1) ∈ nbr F u := by
  have he := h.walk (w.1-1) (by omega)
  rw [Nat.sub_add_cancel hp, h.sink] at he
  exact (nbr_mem _ _ _).mpr (F.symm he)

variable [Fintype V] {C : Path.Catalog E} {w : Word V}

theorem mem_book : w ∈ book C n ↔
    w.1 ≤ n ∧ Walk E w.2 w.1 ∧ NB w.2 w.1 ∧ canon w.1 w.2 = w.2 := by
  obtain ⟨k,x⟩ := w
  simp only [book, mem_biUnion, mem_range, mem_univ, true_and, mem_image, List.mem_toFinset,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,lt,v,_,h,rfl,rfl⟩
    obtain ⟨h,he⟩ := (C.mem _ _ _).mp h
    exact ⟨Nat.le_of_lt_succ lt,h.1,h.2.1,he⟩
  · rintro ⟨hn,hw,hnb,hc⟩
    exact ⟨k,Nat.lt_succ_of_le hn,x 0,x,(C.mem _ _ _).mpr ⟨⟨hw,hnb,rfl⟩,hc⟩,rfl,rfl⟩

def kept (C : Path.Catalog E) (n : ℕ) (u : V) : Finset (Word V) :=
  (book C n).filter fun w => w.2 w.1 = u ∧ distinct w.2 w.1

theorem mem_kept : w ∈ kept C n u ↔ w.1 ≤ n ∧ Valid E u w ∧ distinct w.2 w.1 := by
  rw [kept, mem_filter, mem_book]
  exact ⟨fun ⟨⟨l,a,b,c⟩,d,e⟩ => ⟨l,⟨a,b,c,d⟩,e⟩,
    fun ⟨l,h,e⟩ => ⟨⟨l,h.walk,h.nb,h.canonical⟩,h.sink,e⟩⟩

def trialSet (C : Path.Catalog E) (n : ℕ) (u : V) : Finset (Word V) :=
  (book C (n+1)).filter fun w => 0 < w.1 ∧ w.2 w.1 = u ∧ distinct w.2 (w.1-1)

theorem mem_trial : w ∈ trialSet C n u ↔
    0 < w.1 ∧ w.1 ≤ n+1 ∧ Valid E u w ∧ distinct w.2 (w.1-1) := by
  rw [trialSet, mem_filter, mem_book]
  exact ⟨fun ⟨⟨l,a,b,c⟩,p,d,e⟩ => ⟨p,l,⟨a,b,c,d⟩,e⟩,
    fun ⟨p,l,h,e⟩ => ⟨⟨l,h.walk,h.nb,h.canonical⟩,p,h.sink,e⟩⟩

def broken (C : Path.Catalog E) (n : ℕ) (u : V) :=
  (trialSet C n u).filter fun w => ¬ distinct w.2 w.1

def cut (C : Path.Catalog E) (n : ℕ) (u : V) :=
  (trialSet C n u).filter fun w => distinct w.2 w.1 ∧ w.1 = n+1

def massAt (F : Frame E) (C : Path.Catalog E) (n : ℕ) (u : V) : ℝ :=
  ∑ w ∈ kept C n u, weight F w

def via (F : Frame E) (S : Finset (Word V)) (v : V) : ℝ :=
  ∑ w ∈ S with prev w v, weight F w

omit [Fintype V] in
theorem partition_prev (F : Frame E) (S : Finset (Word V)) (h : ∀ w ∈ S, Valid E u w) :
    ∑ v ∈ nbr F u, via F S v = ∑ w ∈ S with 0 < w.1, weight F w := by
  simp only [via, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  by_cases hp : 0 < w.1
  · simp only [prev, hp, true_and, if_true]
    rw [sum_ite_eq (nbr F u) _ (fun _ => weight F w), if_pos ((h w hw).prev_mem F hp)]
  · simp [prev,hp]

theorem via_trial (F : Frame E) (S : Finset (Word V))
    (h : S ⊆ trialSet C n u) : ∑ v ∈ nbr F u, via F S v = ∑ w ∈ S, weight F w := by
  rw [partition_prev F S (fun w hw => (mem_trial.mp (h hw)).2.2.1)]
  rw [filter_true_of_mem (fun w hw => (mem_trial.mp (h hw)).1)]

theorem mass_eq (F : Frame E) (C : Path.Catalog E) (n : ℕ) (u : V) :
    massAt F C n u = source F u + ∑ v ∈ nbr F u, via F (kept C n u) v := by
  rw [partition_prev F _ (fun w hw => (mem_kept.mp hw).2.1)]
  let z : Word V := (0,fun _ => u)
  have h0 : z ∈ kept C n u := by
    refine mem_kept.mpr ⟨Nat.zero_le _, ⟨?_,?_,rfl,rfl⟩,?_⟩
    · intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
    · intro i hi; change i+2 ≤ 0 at hi; omega
    · intro i j hi hj; change j ≤ 0 at hj; omega
  have hz : weight F z = source F u := by simp [weight,z,paid]
  have hsingle : ∑ w ∈ kept C n u with ¬0 < w.1, weight F w = source F u := by
    rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨h0,Nat.lt_irrefl _⟩), hz]
    rintro ⟨k,x⟩ hw ne
    obtain ⟨hw,hk⟩ := mem_filter.mp hw
    have ht := (mem_kept.mp hw).2.1
    change ¬0 < k at hk
    have hk0 : k = 0 := by omega
    subst k
    apply False.elim ∘ ne
    refine Prod.ext rfl ?_
    funext i
    have hcanon : canon 0 x = x := ht.canonical
    have hxu : x 0 = u := ht.sink
    exact (congrFun hcanon i).symm.trans (by simp [canon,hxu,z])
  rw [← hsingle, add_comm, sum_filter_add_sum_filter_not]
  rfl

def dropEnd (w : Word V) : Word V := (w.1-1, canon (w.1-1) w.2)

def extend (u : V) (w : Word V) : Word V :=
  (w.1+1, fun i => if i ≤ w.1 then w.2 i else u)

theorem drop_mem (ht : w ∈ trialSet C n u) (hv : prev w v) :
    dropEnd w ∈ (kept C n v).filter (fun z => ¬prev z u) := by
  obtain ⟨hp,hl,ht,hd⟩ := mem_trial.mp ht
  refine mem_filter.mpr ⟨mem_kept.mpr ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  · change w.1-1 ≤ n; omega
  · change Walk E (canon (w.1-1) w.2) (w.1-1)
    intro i hi
    rw [canon_eval _ (by omega : i ≤ w.1-1), canon_eval _ hi]
    exact ht.walk _ (by omega)
  · change NB (canon (w.1-1) w.2) (w.1-1)
    intro i hi
    rw [canon_eval _ (by omega : i ≤ w.1-1), canon_eval _ hi]
    exact ht.nb _ (by omega)
  · exact canon_idem _ _
  · exact (canon_eval w.2 le_rfl).trans hv.2
  · change distinct (canon (w.1-1) w.2) (w.1-1)
    intro i j hij hj
    rw [canon_eval _ (by omega : i ≤ w.1-1), canon_eval _ hj]
    exact hd _ _ hij hj
  · rintro ⟨hp',he⟩
    change 0 < w.1-1 at hp'
    change canon (w.1-1) w.2 (w.1-1-1) = u at he
    rw [canon_eval _ (by omega : w.1-1-1 ≤ w.1-1)] at he
    have hh := ht.nb (w.1-1-1) (by omega)
    rw [show w.1-1-1+2 = w.1 by omega, ht.sink] at hh
    exact hh he

theorem ext_mem (he : E v u) (hw : w ∈ kept C n v) (hu : ¬prev w u) :
    extend u w ∈ (trialSet C n u).filter (fun z => prev z v) := by
  obtain ⟨hl,hw,hd⟩ := mem_kept.mp hw
  refine mem_filter.mpr ⟨mem_trial.mpr ⟨Nat.succ_pos _, Nat.succ_le_succ hl,
    ⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  · intro i hi
    change i < w.1+1 at hi
    by_cases h : i = w.1
    · subst i
      simpa [extend,hw.sink] using he
    simp only [extend, if_pos (by omega : i ≤ w.1), if_pos (by omega : i+1 ≤ w.1)]
    exact hw.walk _ (by omega)
  · intro i hi
    change i+2 ≤ w.1+1 at hi
    by_cases h : i+2 = w.1+1
    · simp only [extend, if_pos (by omega : i ≤ w.1), if_neg (by omega : ¬i+2 ≤ w.1)]
      intro eq
      exact hu ⟨by omega, by rwa [show w.1-1=i by omega]⟩
    simp only [extend, if_pos (by omega : i ≤ w.1), if_pos (by omega : i+2 ≤ w.1)]
    exact hw.nb _ (by omega)
  · funext i
    by_cases h : i ≤ w.1+1
    · exact canon_eval _ h
    · simp [extend,canon,min_eq_right (show w.1+1 ≤ i by omega),show ¬ i ≤ w.1 by omega]
  · simp [extend]
  · intro i j hij hj
    simp only [extend,Nat.add_sub_cancel] at hj
    simp only [extend,if_pos hj,if_pos (by omega : i ≤ w.1)]
    exact hd _ _ hij hj
  · exact ⟨Nat.succ_pos _,by simp [extend,hw.sink]⟩

theorem ext_drop (ht : w ∈ trialSet C n u) : extend u (dropEnd w) = w := by
  obtain ⟨hp,_,ht,_⟩ := mem_trial.mp ht
  refine Prod.ext (Nat.sub_add_cancel hp) ?_
  funext i
  change (if i ≤ w.1-1 then canon (w.1-1) w.2 i else u) = w.2 i
  by_cases h : i ≤ w.1-1
  · rw [if_pos h,canon_eval _ h]
  rw [if_neg h]
  have hh := congrFun ht.canonical i
  rw [canon, min_eq_right (by omega : w.1 ≤ i), ht.sink] at hh
  exact hh

theorem drop_ext (hw : w ∈ kept C n v) (u : V) : dropEnd (extend u w) = w := by
  obtain ⟨_,hw,_⟩ := mem_kept.mp hw
  refine Prod.ext (Nat.add_sub_cancel w.1 1) ?_
  funext i
  simp only [dropEnd, extend, Nat.add_sub_cancel, canon, if_pos (min_le_right i w.1)]
  exact congrFun hw.canonical i

theorem trial_sum (F : Frame E) (C : Path.Catalog E) (n : ℕ) (he : E v u) :
    via F (trialSet C n u) v = t (F.nbr v).length *
      (massAt F C n v - via F (kept C n v) u) := by
  have hsplit := sum_filter_add_sum_filter_not (kept C n v) (fun z => prev z u) (weight F)
  unfold via massAt
  rw [← hsplit, add_sub_cancel_left,mul_sum]
  refine sum_bij' (fun w _ => dropEnd w) (fun w _ => extend u w)
    (fun w hw => drop_mem (mem_filter.mp hw).1 (mem_filter.mp hw).2)
    (fun w hw => ext_mem he (mem_filter.mp hw).1 (mem_filter.mp hw).2)
    (fun w hw => ext_drop (mem_filter.mp hw).1)
    (fun w hw => drop_ext (mem_filter.mp hw).1 _) ?_
  rintro ⟨k,x⟩ hw
  obtain ⟨hk,hv⟩ := (mem_filter.mp hw).2
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ k =>
    change x k = v at hv
    subst v
    exact weight_succ F x k

theorem recurrence (F : Frame E) (C : Path.Catalog E) (n : ℕ) (he : E v u) :
    via F (kept C n u) v = t (F.nbr v).length *
      (massAt F C n v - via F (kept C n v) u) -
      via F (broken C n u) v - via F (cut C n u) v := by
  rw [← trial_sum F C n he]
  have hkeep : (kept C n u).filter (fun w => prev w v) =
      (trialSet C n u).filter (fun w => prev w v ∧ distinct w.2 w.1 ∧ w.1 ≤ n) := by
    ext w
    simp only [mem_filter, mem_kept, mem_trial]
    constructor
    · rintro ⟨⟨l,h,d⟩,p⟩
      exact ⟨⟨p.1,by omega,h,fun i j a b => d _ _ a (by omega)⟩,p,d,l⟩
    · rintro ⟨⟨_,_,h,_⟩,p,d,l⟩
      exact ⟨⟨l,h,d⟩,p⟩
  apply eq_sub_of_add_eq
  apply eq_sub_of_add_eq
  unfold via broken cut
  rw [hkeep, filter_filter, filter_filter, sum_filter, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hw' := (mem_trial.mp hw).2.1
  by_cases h : prev w v
  · by_cases h' : distinct w.2 w.1
    · rcases Nat.eq_or_lt_of_le hw' with eq|lt
      · rw [eq] at h'; simp [h,h',eq]
      · simp [h,h',show w.1 ≤ n by omega, show w.1 ≠ n+1 by omega]
    · simp [h,h']
  · simp [h]

end
end Trails31
#print axioms Trails31.recurrence
