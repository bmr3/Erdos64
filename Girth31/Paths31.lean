import Small31

/-! # Short even returns and the row estimate

The no-30, no-32 hypotheses, with girth at least 29, rule out all
nonbacktracking even returns through length 32. Consequently a prescribed
endpoint has at most one nonbacktracking continuation of length 16. -/

namespace Girth31
open StageZero Classical
variable {V : Type} {E : V → V → Prop} {xs : List V} {k l : Nat}

def EvenFree (E : V → V → Prop) : Prop :=
  ∀ {k : Nat} {x : Nat → V}, 0 < k → k ≤ 32 → k % 2 = 0 →
    Walk E x k → NB x k → x 0 ≠ x k

theorem evenFree (ir : ∀ v, ¬ E v v) (g : High E 28)
    (n30 : ¬ Cycle E 30) (n32 : ¬ Cycle E 32) : EvenFree E := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x pos small even w n c
    have gap := gap_of_girth ir g w n
    have h := gap 0 k pos (Nat.le_refl _) c
    have ne : ¬ Cycle E k := by
      rcases (by omega : k = 30 ∨ k = 32) with rfl|rfl
      · exact n30
      · exact n32
    have weak : High E 14 := fun i hi => g i (by omega)
    obtain ⟨i,p,q,len,hp,_,_,w',n',e,_,_,a⟩ :=
      split_return ir weak (by decide) (by omega) ne w n c
    have t := gap_of_girth ir g w' n' 0 p (by omega) (Nat.le_refl _) e
    rcases a with ⟨hq,_⟩|⟨hq,_⟩
    · exact ih p (by omega) (by omega) (by omega) (by omega) w' n' e
    · omega

theorem evenZero (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 28) (n30 : ¬ Cycle E 30) (n32 : ¬ Cycle E 32)
    (pos : 0 < k) (small : k ≤ 32) (even : k % 2 = 0) :
    (powerRadius F xs all k).upper 1 0 := by
  let C := catalog E xs all
  apply (power_control F C xs nd all k pos 1 0).mpr
  intro v u
  have h : C.words v k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨w,n,a,b⟩ := ((C.mem _ _ _).mp hx).1
    exact evenFree F.ir g n30 n32 pos small even w n (a.trans b.symm)
  simp [ret,h,act,energy]

theorem initialZero (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 28) (n30 : ¬ Cycle E 30) (n32 : ¬ Cycle E 32)
    (pos : 0 < k) (small : k ≤ 28 ∨ k = 30 ∨ k = 32) :
    (powerRadius F xs all k).upper 1 0 := by
  by_cases h : k ≤ 28
  · exact short_radius F xs nd all g pos h
  · exact evenZero F nd all g n30 n32 pos (by omega) (by omega)

/-- Cancel the common terminal segment. If both walks still have a last
edge, traversing the second walk backwards gives a forbidden even return. -/
theorem sameWalk (sym : ∀ {u v}, E u v → E v u) (free : EvenFree E)
    {x y : Nat → V} (small : k+l ≤ 32) (even : (k+l)%2 = 0)
    (wx : Walk E x k) (nx : NB x k) (wy : Walk E y l) (ny : NB y l)
    (start : x 0 = y 0) (finish : x k = y l) :
    k = l ∧ ∀ i, i ≤ k → x i = y i := by
  induction k generalizing l with
  | zero =>
    by_cases p : 0 < l
    · exact False.elim (free p (by omega) (by omega) wy ny (start.symm.trans finish))
    · have h : l = 0 := by omega
      exact ⟨h.symm,fun i hi => by rw [show i=0 by omega,start]⟩
  | succ k ih =>
    by_cases p : l = 0
    · subst l
      exact False.elim (free (by omega) (by omega) (by omega) wx nx (start.trans finish.symm))
    by_cases eq : x k = y (l-1)
    · obtain ⟨h,agr⟩ := ih (l := l-1) (by omega) (by omega)
        (fun i hi => wx i (by omega)) (fun i hi => nx i (by omega))
        (fun i hi => wy i (by omega)) (fun i hi => ny i (by omega)) eq
      refine ⟨by omega,?_⟩
      intro i hi
      by_cases t : i ≤ k
      · exact agr i t
      · simpa only [show i=k+1 by omega,show l=k+1 by omega] using finish
    let b := k+1
    let f (i : Nat) := if i ≤ b then x i else y (b+l-i)
    have left (i) (hi : i ≤ b) : f i = x i := if_pos hi
    have right (i) (hi : b ≤ i) : f i = y (b+l-i) := by
      by_cases ha : i ≤ b
      · rw [left i ha,show i=b by omega,show b+l-b=l by omega]
        exact finish
      · exact if_neg ha
    have w : Walk E f (b+l) := by
      intro i hi
      by_cases h : i < b
      · rw [left i (by omega),left _ (by omega)]
        exact wx i h
      · rw [right i (by omega),right _ (by omega)]
        apply sym
        rw [show b+l-i = b+l-(i+1)+1 by omega]
        exact wy _ (by omega)
    have nb : NB f (b+l) := by
      intro i hi
      by_cases h : i+2 ≤ b
      · rw [left i (by omega),left _ h]
        exact nx i h
      by_cases h' : b ≤ i
      · rw [right i h',right _ (by omega)]
        apply Ne.symm
        rw [show b+l-i = b+l-(i+2)+2 by omega]
        exact ny _ (by omega)
      · rw [left i (by omega),right _ (by omega),
            show b+l-(i+2) = l-1 by unfold b at *; omega,show i=k by unfold b at *; omega]
        exact eq
    have close : f 0 = f (b+l) := by
      rw [left 0 (by omega),right _ (by omega),Nat.sub_self,start]
    exact False.elim (free (by omega) small even w nb close)

private theorem term {f : V → Nat} (h : sumN xs f ≠ 0) :
    ∃ i, i ∈ xs ∧ f i ≠ 0 := by
  apply Classical.byContradiction
  intro no
  apply h
  exact (sn_congr (g := fun _ => 0) (fun v hv =>
    Classical.byContradiction (fun n => no ⟨v,hv,n⟩))).trans (sn_zero xs)

theorem powerWalk (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {a u b v : V} {w : V → Nat} (au : E a u)
    (h : matPow xs (stepP E w) k (a,u) (b,v) ≠ 0) :
    ∃ x : Nat → V, Walk E x (k+1) ∧ NB x (k+1) ∧
      x 0 = a ∧ x 1 = u ∧ x k = b ∧ x (k+1) = v := by
  induction k generalizing a u with
  | zero =>
    have paired : (a,u) = (b,v) := by
      rw [matPow] at h
      exact Classical.byContradiction (fun n => h (if_neg n))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj paired
    let x : Nat → V | 0 => a | _+1 => u
    refine ⟨x,?_,fun _ hi => by omega,rfl,rfl,rfl,rfl⟩
    intro i hi
    rw [show i=0 by omega]
    exact au
  | succ k ih =>
    rw [step_power nd all w au] at h
    obtain ⟨z,_,hz⟩ := term h
    have ok : E u z ∧ a ≠ z := Classical.byContradiction (fun bad => hz (if_neg bad))
    rw [if_pos ok] at hz
    obtain ⟨y,wy,ny,ey,fy,by',vy⟩ := ih ok.1 (Nat.mul_ne_zero_iff.mp hz).2
    let x : Nat → V | 0 => a | i+1 => y i
    refine ⟨x,?_,?_,rfl,ey,by',vy⟩
    · intro i hi
      cases i with
      | zero => exact (show E a (y 0) by rw [ey]; exact au)
      | succ i => exact wy i (by omega)
    · intro i hi
      cases i with
      | zero => exact (show a ≠ y 1 by rw [fy]; exact ok.2)
      | succ i => exact ny i (by omega)

/-- No common support at the same terminal arc for different even times. -/
theorem disjointSupport (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (sym : ∀ {u v}, E u v → E v u) (free : EvenFree E)
    {u a c b v : V} {w : V → Nat} (ua : E u a) (uc : E u c)
    (hk : k ≤ 16) (hl : l ≤ 16) (ek : k%2=0) (el : l%2=0)
    (h : matPow xs (stepP E w) k (u,a) (b,v) ≠ 0)
    (h' : matPow xs (stepP E w) l (u,c) (b,v) ≠ 0) :
    k = l := by
  obtain ⟨x,wx,nx,xu,_,xb,_⟩ := powerWalk nd all ua h
  obtain ⟨y,wy,ny,yu,_,yb,_⟩ := powerWalk nd all uc h'
  exact (sameWalk (E := E) (k := k) (l := l) (fun {_ _} => sym) free (by omega) (by omega)
    (fun i hi => wx i (by omega)) (fun i hi => nx i (by omega))
    (fun i hi => wy i (by omega)) (fun i hi => ny i (by omega))
    (xu.trans yu.symm) (xb.trans yb.symm)).1

private noncomputable def mass (F : Frame E) (xs : List V) (v : V) (k : Nat)
    (a u : V) := sumN (F.nbr v) (fun b => matPow xs (stepP E F.w) k (a,u) (b,v))

private theorem mass_next (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (v : V) (k : Nat) {a u : V} (hu : E a u) :
    mass F xs v (k+1) a u =
      sumN xs (fun z => if E u z ∧ a ≠ z then F.w u * mass F xs v k u z else 0) := by
  unfold mass
  simp only [step_power nd all F.w hu]
  rw [sn_swap]
  apply sn_congr
  intro z _
  by_cases possible : E u z ∧ a ≠ z
  · simp only [if_pos possible,mul_sn]
  · simp only [if_neg possible,sn_zero]

private theorem mass_path (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {v a u : V} (hu : E a u) (h : mass F xs v k a u ≠ 0) :
    ∃ x : Nat → V, Walk E x (k+1) ∧ NB x (k+1) ∧
      x 0 = a ∧ x 1 = u ∧ x (k+1) = v := by
  obtain ⟨_,_,ht⟩ := term h
  obtain ⟨x,w,n,sa,su,_,tv⟩ := powerWalk nd all hu ht
  exact ⟨x,w,n,sa,su,tv⟩

private theorem mass_short (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (free : EvenFree E) (v : V) (small : k ≤ 16) {a u : V} (hu : E a u) :
    2^k * mass F xs v k a u ≤ F.D^k := by
  induction k generalizing a u with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,Nat.pow_zero]
    unfold mass
    apply sn_single (F.nd v)
    · intro b _
      simp only [matPow]
      split <;> decide
    · intro b _ hb c _ hc
      rw [matPow] at hb hc
      have eb : (a,u) = (b,v) := Classical.byContradiction (fun n => hb (if_neg n))
      have ec : (a,u) = (c,v) := Classical.byContradiction (fun n => hc (if_neg n))
      exact (Prod.mk.inj (eb.symm.trans ec)).1
  | succ k ih =>
    rw [mass_next F nd all v k hu,← mul_sn]
    apply sn_single nd
    · intro z _
      by_cases ok : E u z ∧ a ≠ z
      · rw [if_pos ok,Nat.pow_succ,Nat.pow_succ]
        calc
          _ = (2^k * mass F xs v k u z) * (2*F.w u) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul (ih (by omega) ok.1) (F.two_le u)
      · rw [if_neg ok,Nat.mul_zero]; exact Nat.zero_le _
    · intro b _ hb c _ hc
      rw [Nat.mul_ne_zero_iff] at hb hc
      have eb : E u b ∧ a ≠ b := Classical.byContradiction (fun n => hb.2 (if_neg n))
      have ec : E u c ∧ a ≠ c := Classical.byContradiction (fun n => hc.2 (if_neg n))
      rw [if_pos eb] at hb
      rw [if_pos ec] at hc
      obtain ⟨x,wx,nx,xu,xb,xv⟩ := mass_path F nd all eb.1 (Nat.mul_ne_zero_iff.mp hb.2).2
      obtain ⟨y,wy,ny,yu,yc,yv⟩ := mass_path F nd all ec.1 (Nat.mul_ne_zero_iff.mp hc.2).2
      have eq := sameWalk (E := E) (fun {_ _} => F.symm) free (by omega) (by omega)
        wx nx wy ny (xu.trans yu.symm) (xv.trans yv.symm)
      exact xb.symm.trans ((eq.2 1 (by omega)).trans yc)

private theorem row_total (F : Frame E) (nd : xs.Nodup) {a u : V} (hu : E a u) :
    sumN xs (fun z => if E u z ∧ a ≠ z then F.w u else 0) ≤ F.D := by
  have h := charge nd (F.nbr u) (fun _ => [()])
    (fun z => if E u z ∧ a ≠ z then F.w u else 0)
    (fun z _ => turn (F.w u) a z) id (fun _ => ())
    (by
      intro z _ hz
      have e : E u z ∧ a ≠ z := Classical.byContradiction (fun n => hz (if_neg n))
      refine ⟨(F.mem _ _).mpr e.1,by simp,?_⟩
      simp [turn,e.1,e.2])
    (fun _ _ _ _ eq _ => eq)
  simp only [sn_cons,sn_nil,Nat.add_zero,
    turn_sum _ (F.nd u) ((F.mem _ _).mpr (F.symm hu))] at h
  exact Nat.le_trans h (F.degree_le u)

private theorem mass_long (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (free : EvenFree E) (v : V) (long : 16 ≤ k) {a u : V} (hu : E a u) :
    2^16 * mass F xs v k a u ≤ F.D^k := by
  induction k generalizing a u with
  | zero => omega
  | succ k ih =>
    by_cases s : k+1 = 16
    · rw [s]
      exact mass_short F nd all free v (by decide) hu
    rw [mass_next F nd all v k hu,← mul_sn,show F.D^(k+1) = F.D * F.D^k by rw [Nat.pow_succ,Nat.mul_comm]]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (F.D^k) (row_total F nd hu))
    rw [← sn_mul]
    apply sn_le
    intro z _
    by_cases ok : E u z ∧ a ≠ z
    · rw [if_pos ok,if_pos ok,Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (ih (by omega) ok.1)
    · simp only [if_neg ok,Nat.mul_zero,Nat.zero_mul]
      exact Nat.le_refl _

theorem uniformReturn (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 28) (n30 : ¬ Cycle E 30) (n32 : ¬ Cycle E 32)
    (ge : 17 ≤ k) : (powerRadius F xs all k).upper (2^16) 1 := by
  intro v
  let A : mat V := fun a b => matPow xs (stepP E F.w) (k-1) (v,a) (b,v)
  have row (a) (ha : a ∈ F.nbr v) :
      sumN (F.nbr v) (fun b => 2^16 * A a b) ≤ F.D^(k-1) := by
    rw [mul_sn]
    exact mass_long F nd all (evenFree F.ir g n30 n32) v (by omega) ((F.mem _ _).mp ha)
  have col (a) (ha : a ∈ F.nbr v) :
      sumN (F.nbr v) (fun b => 2^16 * A b a) ≤ F.D^(k-1) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (row a ha)
    apply sn_congr
    intro b _
    exact congrArg (fun t => 2^16 * t) (root_power_symm (E := E) nd all
      (fun {_ _} => F.symm) F.w (k-1) v b a)
  have h := Bound.pull (A := A) (c := 2^16)
    (row_col_bound (A := fun i j => 2^16 * A i j) row col)
  rw [Nat.mul_one] at h
  rw [Nat.one_mul]
  exact h

end Girth31
