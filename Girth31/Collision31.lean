import Paths31

/-! # One root charge and q − 1 internal charges

Use the upstream legal-return lemmas with exclusion parameter zero, so
the book includes every nonbacktracking return. At a repeated root we
charge the split by the actual cut time, regardless of which complementary
segment was selected as a longest repetition. This counts one possible
root charge for each ordered pair of lengths.
-/

namespace Girth31.Collision
open StageZero StageZero.LegalRec Classical
noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V} {x : Nat → V}
    {k p q L : Nat} {v : V}

private theorem trivialLoose (x : Nat → V) (k : Nat) : Loose x k 0 := by
  intro i j h
  have := h.1
  omega

private theorem full (B : Book E 0) (w : V → Nat) (v : V) (k : Nat) :
    LegalRec.ret B w v k = StageZero.ret B.base w v k := by
  have e : B.words v k = B.base.words v k :=
    List.filter_eq_self.mpr (fun y _ => decide_eq_true (trivialLoose y k))
  unfold LegalRec.ret StageZero.ret
  rw [e]

private def rootCharge (w : V → Nat) (v a b : V) (k q : Nat) (x : Nat → V) :=
  if x (k-q) = v then entry w k a b x else 0

private theorem chargeRoot (F : Frame E) (B : Book E 0) (v a b : V)
    (hp : 0 < p) (hq : 0 < q) :
    sumN (B.words v (p+q)) (rootCharge F.w v a b (p+q) q) ≤ link F B v p q a b := by
  unfold link
  rw [← ends F B v a b hp hq]
  apply charge (B.nd v (p+q)) (B.words v p) (fun _ => B.words v q)
    _ _ (canon p) (fun y => canon q (fun i => y (p+i)))
  · intro y hy h
    obtain ⟨w,n,a0,al⟩ := ((B.mem _ _ _).mp hy).1.1
    unfold rootCharge at h ⊢
    rw [Nat.add_sub_cancel] at h ⊢
    have cut : y p = v := Classical.byContradiction (fun bad => h (if_neg bad))
    rw [if_pos cut,entry] at h ⊢
    have out : y 1 = a ∧ y (p+q-1) = b := Classical.byContradiction (fun bad => h (if_neg bad))
    refine ⟨LegalRec.canon_mem B ⟨fun i hi => w i (by omega),fun i hi => n i (by omega),a0,cut⟩
        (trivialLoose _ _),
      LegalRec.canon_mem B ⟨sliceWalk w (by omega),sliceNB n (by omega),
        by simpa only [Nat.add_zero] using cut,al⟩ (trivialLoose _ _),?_⟩
    have turn : y (p-1) ≠ y (p+1) := by
      simpa only [show p-1+2 = p+1 by omega] using n (p-1) (by omega)
    rw [canon_eval y (by omega : 1 ≤ p),canon_eval y (by omega : p-1 ≤ p),
        canon_eval _ (by omega : 1 ≤ q),canon_eval _ (by omega : q-1 ≤ q),
        if_pos out,if_pos ⟨out.1,turn,(show y (p+(q-1)) = b by rw [show p+(q-1)=p+q-1 by omega]; exact out.2)⟩,
        wt_can,wt_can,wt_concat _ _ hp hq,cut]
    exact Nat.le_refl _
  · intro y hy z hz left right
    apply word_ext B.base (B.sub hy) (B.sub hz)
    intro i hi
    by_cases e : i ≤ p
    · exact canon_agree left i e
    · have a := canon_agree right (i-p) (by omega)
      simpa only [show p+(i-p)=i by omega] using a

private def cell (W : Window E 2 k) (w : V → Nat) (v a b : V)
    (x : Nat → V) (q : Nat) :=
  rootCharge w v a b k q x +
    sumN (inside q) (fun i => portion W w v q i a b x)

private theorem cover (W : Window E 2 k) (g : High E 28) (w : V → Nat)
    (a b : V) (hx : Valid E v k x) :
    entry w k a b x ≤ portion W w v 2 1 a b x +
      sumN (lengths 16 k) (cell W w v a b x) := by
  let c := pickCut W.ir W.g W.ht W.hk W.absent hx
  have rt : route W v x = (c.q,c.i) := by simp only [route,dif_pos hx]; rfl
  rcases c.alt with h2|hq
  · have ee : portion W w v 2 1 a b x = entry w k a b x := if_pos (by rw [rt,h2.1,h2.2])
    rw [ee]; exact Nat.le_add_right _ _
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  have hp := c.hp
  have p28 := gap_of_girth W.ir g c.bw c.bn 0 c.p (by omega) (Nat.le_refl _) c.eq
  have q28 := gap_of_girth W.ir g c.rwk hq.2 0 c.q (by omega) (Nat.le_refl _) c.rc
  have len := c.len
  have hi := c.hi
  have qm : c.q ∈ lengths 16 k := len_mem.mpr (by omega)
  have pm : c.p ∈ lengths 16 k := len_mem.mpr (by omega)
  have root {d : Nat} (hd : d ∈ lengths 16 k) (atRoot : x (k-d) = v) :
      entry w k a b x ≤ sumN (lengths 16 k) (cell W w v a b x) := by
    refine Nat.le_trans ?_ (sn_one hd (cell W w v a b x))
    unfold cell rootCharge
    rw [if_pos atRoot]
    exact Nat.le_add_right _ _
  have e := c.eq
  by_cases z : c.i = 0
  · apply root qm
    rw [show k-c.q = c.i+c.p by omega,← e,z,hx.2.2.1]
  by_cases last : c.i = c.q
  · apply root pm
    rw [show k-c.p = c.i by omega,e,show c.i+c.p = k by omega,hx.2.2.2]
  refine Nat.le_trans ?_ (sn_one qm (cell W w v a b x))
  unfold cell
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  have im : c.i ∈ inside c.q := mem_inside.mpr (by omega)
  refine Nat.le_trans ?_ (sn_one im (fun i => portion W w v c.q i a b x))
  unfold portion
  rw [if_pos rt]
  exact Nat.le_refl _

private def block (F : Frame E) (B : Book E 0) (W : Window E 2 k)
    (v : V) (q : Nat) : mat V := fun a b =>
      link F B v (k-q) q a b +
        sumN (inside q) (fun i => part W B F.w v q i a b)

private theorem dominate (F : Frame E) (B : Book E 0) (W : Window E 2 k)
    (g : High E 28) (v a b : V) :
    LegalRec.ret B F.w v k a b ≤ part W B F.w v 2 1 a b +
      sumN (lengths 16 k) (fun q => block F B W v q a b) := by
  have h := sn_le (xs := B.words v k) (fun y hy =>
    cover W g F.w a b ((B.mem _ _ _).mp hy).1.1)
  rw [sn_add,sn_swap (B.words v k) (lengths 16 k)] at h
  refine Nat.le_trans h (Nat.add_le_add_left (sn_le ?_) _)
  intro q hq
  have := len_mem.mp hq
  unfold cell block
  rw [sn_add,sn_swap (B.words v k) (inside q)]
  apply Nat.add_le_add_right
  have rt := chargeRoot F B v a b (by omega : 0 < k-q) (by omega : 0 < q)
  rw [Nat.sub_add_cancel (by omega : q ≤ k)] at rt
  exact rt

private theorem blockBound (F : Frame E) (B : Book E 0) (W : Window E 2 k)
    (v : V) (r : Nat → Nat) (hq : q ∈ lengths 16 k)
    (hc : ∀ j, 0 < j → j < k → Control F B L r j) :
    Bound (F.nbr v) (block F B W v q) (2*L*L) (2*(q*r (k-q)*r q)*F.D^(k-1)) := by
  have := len_mem.mp hq
  have s := hc (k-q) (by omega) (by omega)
  have t := hc q (by omega) (by omega)
  have inner := scaled F B v W r (by omega : 2 < q) (by omega) (inside q)
    (fun _ hi => Nat.le_of_lt (mem_inside.mp hi).2) s t
  have outer := (link_bound F B v (s v) (t v)).rescale 2
  rw [← Nat.mul_assoc 2 L L] at outer
  have e : F.D^(k-q-1) * F.D * F.D^(q-1) = F.D^(k-1) := by
    rw [← Nat.pow_succ,← Nat.pow_add,show k-q-1+1+(q-1)=k-1 by omega]
  have e' : 2 * (r (k-q) * F.D^(k-q-1) * F.D * (r q * F.D^(q-1))) =
      2 * (r (k-q)*r q) * F.D^(k-1) := by rw [← e]; ac_rfl
  rw [e'] at outer
  have combined := outer.add inner
  have t' : (inside q).length = q-1 := by simp [inside]
  have qr : q * r (k-q) = r (k-q) + (inside q).length * r (k-q) := by
    rw [t',Nat.add_comm,← Nat.succ_mul,show (q-1).succ=q by omega]
  rw [qr,Nat.add_mul,Nat.mul_add,Nat.add_mul]
  exact combined

/-- Collision inequality with q possible placements, after multiplication
by the common denominator 2L². The input controls need not be attained. -/
theorem grid (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 28) (large : 64 ≤ k) (absent : ¬ Cycle E k) (r : Nat → Nat)
    (h : ∀ j, 0 < j → j < k → (powerRadius F xs all j).upper L (r j)) :
    (powerRadius F xs all k).upper (2*L*L)
      (L*r (k-2) + 2*sumN (lengths 16 k) (fun q => q*r (k-q)*r q)) := by
  let W : Window E 2 k := ⟨F.ir,fun j hj => g j (by omega),by decide,by omega,absent⟩
  let B : Book E 0 := ⟨catalog E xs all⟩
  have hc (j : Nat) (hj : 0 < j) (hu : j < k) : Control F B L r j := by
    intro v
    rw [full]
    exact (power_control F B.base xs nd all j hj _ _).mp (h j hj hu) v
  apply (power_control F B.base xs nd all k (by omega) _ _).mpr
  intro v
  simp only [← full B]
  have diagonal := scaled_short F B v W r (hc _ (by omega) (by omega))
  have long := Bound.sum (lengths 16 k) (block F B W v)
    (fun q => 2*(q*r (k-q)*r q)*F.D^(k-1)) (fun q hq => blockBound F B W v r hq hc)
  rw [sn_mul,mul_sn] at long
  rw [Nat.add_mul]
  exact Bound.of_le (fun a _ b _ => dominate F B W g v a b) (diagonal.add long)

end
end Girth31.Collision
