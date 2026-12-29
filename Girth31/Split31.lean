import Return31

/-!
# Girth31 — each first repetition splits into a simple prefix and a simple cycle

The two neighbors in the cycle differ from the preceding vertex of the
prefix. This follows from distinctness before the terminal step, once we
know the cycle has length at least three. The map to pairs of canonical
words is injective even when the relevant prefix has length zero.
-/

namespace Trails31
noncomputable section
open Classical Finset Matrix31 Terminal31 StageZero StageZero.Survival
variable {V : Type} {E : V → V → Prop} {u : V} {n k i j : ℕ}
  {x : ℕ → V} {w : Word V} {xs : List V} {C : Path.Catalog E}

/-- Split the tagged word at j. The first component of the suffix is
one less than its length, as in the radius budget. -/
def front (w : Word V) (j : ℕ) : Word V := (j, canon j w.2)
def tailAt (w : Word V) (j i : ℕ) : LoopWord V := ⟨i, canon (i+1) (fun a => w.2 (j+a))⟩

theorem charge_eq (F : Frame E) (len : j+(i+1) = w.1) (at_u : w.2 j = u) :
    weight F w = charge F u (front w j) (tailAt w j i) := by
  have he := paid_congr F (x := canon j w.2) (y := w.2) (k := j) (fun _ h => canon_eval _ h)
  have hw := wt_congr F.w (x := canon (i+1) (fun a => w.2 (j+a))) (y := fun a => w.2 (j+a))
    (k := i+1) (fun _ h => canon_eval _ h)
  have hp := paid_concat F w.2 j (Nat.succ_pos i)
  rw [len,at_u] at hp
  simp only [charge,weight,front,tailAt,he,hw,hp,canon_eval _ (Nat.zero_le j),t_scale,
    Nat.cast_mul]
  rw [← len,pow_add,pow_succ]
  ring

theorem recover {w' : Word V} {i' j' : ℕ}
    (a : Valid E u w) (b : Valid E u w')
    (l : j+(i+1) = w.1) (l' : j'+(i'+1) = w'.1)
    (f : front w j = front w' j') (g : tailAt w j i = tailAt w' j' i') : w = w' := by
  have ej : j = j' := congrArg Prod.fst f
  have ei : i = i' := congrArg Sigma.fst g
  subst j' i'
  have f' : canon j w.2 = canon j w'.2 := congrArg Prod.snd f
  have g' : canon (i+1) (fun a => w.2 (j+a)) = canon (i+1) (fun a => w'.2 (j+a)) :=
    congrArg (fun z : LoopWord V => z.2) g
  have eq := l.symm.trans l'
  refine Prod.ext eq ?_
  rw [← a.canonical,← b.canonical,← eq]
  funext r
  let m := min r w.1
  have hm : m ≤ w.1 := min_le_right _ _
  change w.2 m = w'.2 m
  by_cases h : m ≤ j
  · exact canon_agree f' m h
  · have e : w.2 (j+(m-j)) = w'.2 (j+(m-j)) := canon_agree g' (m-j) (by omega)
    rwa [show j+(m-j)=m by omega] at e

theorem cycle_cut (F : Frame E) (K : Catalog E) (h : Valid E u w)
    (hd : distinct w.2 (w.1-1)) (len : j+(i+1) = w.1) (at_u : w.2 j = u) :
    (tailAt w j i).2 ∈ returns K u (front w j) (i+1) := by
  have gh : High E 2 := fun d h h' => by have := h'.1; omega
  have gap := gap_of_girth F.ir gh h.walk h.nb j w.1 (by omega) le_rfl
    (at_u.trans h.sink.symm)
  have hp : 3 ≤ i+1 := by omega
  have valid : StageZero.Valid E u (i+1) (fun r => w.2 (j+r)) := by
    refine ⟨sliceWalk h.walk len.le, sliceNB h.nb len.le, at_u, ?_⟩
    change w.2 (j+(i+1)) = u
    rw [len,h.sink]
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr (canon_mem K valid),⟨⟨hp,?_⟩,?_,?_⟩⟩
  · intro a b hab hb
    change canon (i+1) (fun r => w.2 (j+r)) a ≠ canon (i+1) (fun r => w.2 (j+r)) b
    rw [canon_eval _ (by omega : a ≤ i+1), canon_eval _ hb.le]
    exact hd _ _ (by omega) (by omega)
  · rintro ⟨pos,eq⟩
    change 0 < j at pos
    change canon j w.2 (j-1) = canon (i+1) (fun r => w.2 (j+r)) 1 at eq
    rw [canon_eval _ (by omega : j-1 ≤ j), canon_eval _ (by omega : 1 ≤ i+1)] at eq
    exact hd (j-1) (j+1) (by omega) (by omega) eq
  · rintro ⟨pos,eq⟩
    change 0 < j at pos
    change canon j w.2 (j-1) = canon (i+1) (fun r => w.2 (j+r)) i at eq
    rw [canon_eval _ (by omega : j-1 ≤ j), canon_eval _ (by omega : i ≤ i+1)] at eq
    exact hd (j-1) (j+i) (by omega) (by omega) eq

variable [Fintype V]

theorem front_kept (hw : w ∈ trialSet C n u) (hj : j < w.1) (at_u : w.2 j = u) :
    front w j ∈ kept C n u := by
  obtain ⟨_,len,h,hd⟩ := mem_trial.mp hw
  refine mem_kept.mpr ⟨show j ≤ n by omega,
    ⟨?_,?_,canon_idem _ _, (canon_eval _ le_rfl).trans at_u⟩,?_⟩
  · change Walk E (canon j w.2) j
    intro a ha
    rw [canon_eval _ ha.le, canon_eval _ ha]
    exact h.walk a (by omega)
  · change NB (canon j w.2) j
    intro a ha
    rw [canon_eval _ (by omega : a ≤ j), canon_eval _ ha]
    exact h.nb a (by omega)
  · change distinct (canon j w.2) j
    intro a b hab hb
    rw [canon_eval _ (by omega : a ≤ j), canon_eval _ hb]
    exact hd _ _ hab (by omega)

/-- A witnessing internal occurrence of the terminal vertex. -/
def splitIndex (w : Word V) : ℕ :=
  if h : ∃ i, i < w.1 ∧ w.2 i = w.2 w.1 then h.choose else 0

theorem split_spec (hw : w ∈ broken C n u) : splitIndex w < w.1 ∧ w.2 (splitIndex w) = u := by
  obtain ⟨ht,hn⟩ := mem_filter.mp hw
  obtain ⟨_,_,h,hd⟩ := mem_trial.mp ht
  have hex : ∃ i, i < w.1 ∧ w.2 i = w.2 w.1 := by
    by_contra he
    apply hn
    intro a b ab hb eq
    by_cases hi : b = w.1
    · subst b; exact he ⟨a,ab,eq⟩
    · exact hd _ _ ab (by omega) eq
  rw [splitIndex, dif_pos hex]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.trans h.sink⟩

def pairTail (w : Word V) : LoopWord V := tailAt w (splitIndex w) (w.1-1-splitIndex w)

theorem split_loss (F : Frame E) (K : Catalog E) (C : Path.Catalog E)
    (hn : 1 ≤ n) (u : V) :
    ∑ w ∈ broken C n u, weight F w ≤
      ∑ z ∈ kept C n u, ∑ y ∈ suffixes K u z (2*n), charge F u z y := by
  refine transfer _ _ _ _ _ (fun w => front w (splitIndex w)) pairTail
    (fun _ _ _ _ => charge_nonneg ..) ?_ ?_
  · intro w hw
    obtain ⟨hj,at_u⟩ := split_spec hw
    have ht := (mem_filter.mp hw).1
    obtain ⟨_,hl,h,hd⟩ := mem_trial.mp ht
    have len : splitIndex w + (w.1-1-splitIndex w+1) = w.1 := by omega
    exact ⟨front_kept ht hj at_u,mem_sigma.mpr
      ⟨mem_range.mpr (show w.1-1-splitIndex w < 2*n by omega), cycle_cut F K h hd len at_u⟩,
      (charge_eq F len at_u).le⟩
  · intro w hw w' hw' ha hb
    have h := (split_spec hw).1
    have h' := (split_spec hw').1
    unfold pairTail at hb
    exact recover (mem_trial.mp (mem_filter.mp hw).1).2.2.1
      (mem_trial.mp (mem_filter.mp hw').1).2.2.1 (by omega) (by omega) ha hb

theorem repetition_bound (F : Frame E) (C : Path.Catalog E) (all : ∀ v, v ∈ xs)
    (hn : 1 ≤ n) (loss : Girth31.FinalLoss (Path.simpleRadius F xs all) (2*n)) (u : V) :
    ∑ v ∈ nbr F u, via F (broken C n u) v ≤
      t (F.nbr u).length * eps * (((F.nbr u).length:ℝ) * source F u +
        (((F.nbr u).length-1 : ℕ):ℝ) * (massAt F C n u - source F u)) := by
  rw [via_trial F (broken C n u) (filter_subset _ (trialSet C n u)),
    ← price_sum F C n u, mul_sum]
  apply le_trans (split_loss F (catalog E xs all) C hn u)
  exact sum_le_sum fun w hw => charge_bound F all (mem_kept.mp hw).2.1 loss

end
end Trails31
#print axioms Trails31.repetition_bound
