import Packing31

/-! # Small orders

The binary branching argument counts endpoints at a single depth. Only
the case of depth six is needed to start the logarithmic window.
-/

namespace Girth31
open StageZero
variable {V : Type} {xs : List V} {E : V → V → Prop} {k t : Nat}

/-- Two nonbacktracking walks of the same positive length, at most half
the forbidden girth cutoff, have the same first step if both ends agree. -/
theorem firstStep (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (high : High E t) {x y : Nat → V} (pos : 0 < k) (short : 2*k ≤ t)
    (wx : Walk E x k) (nx : NB x k) (wy : Walk E y k) (ny : NB y k)
    (start : x 0 = y 0) (finish : x k = y k) : x 1 = y 1 := by
  induction k with
  | zero => omega
  | succ l ih =>
    by_cases z : l = 0
    · subst l; exact finish
    by_cases same : x l = y l
    · exact ih (by omega) (by omega)
        (fun i hi => wx i (by omega)) (fun i hi => nx i (by omega))
        (fun i hi => wy i (by omega)) (fun i hi => ny i (by omega)) same
    let k := l+1
    let f (i : Nat) := if i ≤ k then x i else y (2*k-i)
    have left (i) (hi : i ≤ k) : f i = x i := if_pos hi
    have right (i) (hi : k ≤ i) : f i = y (2*k-i) := by
      by_cases ha : i ≤ k
      · rw [left i ha,show i=k by omega,show 2*k-k=k by omega]
        exact finish
      · exact if_neg ha
    have w : Walk E f (2*k) := by
      intro i hi
      by_cases h : i < k
      · rw [left i (by omega),left _ (by omega)]
        exact wx i h
      · rw [right i (by omega),right _ (by omega)]
        apply sym
        rw [show 2*k-i = 2*k-(i+1)+1 by omega]
        exact wy _ (by unfold k at *; omega)
    have nb : NB f (2*k) := by
      intro i hi
      by_cases h : i+2 ≤ k
      · rw [left i (by omega),left _ h]
        exact nx i h
      by_cases h' : k ≤ i
      · rw [right i h',right _ (by omega)]
        apply Ne.symm
        rw [show 2*k-i = 2*k-(i+2)+2 by omega]
        exact ny _ (by unfold k at *; omega)
      · rw [left i (by omega),right _ (by omega),
            show 2*k-(i+2) = l by unfold k at *; omega,show i=l by unfold k at *; omega]
        exact same
    have close : f 0 = f (2*k) := by
      rw [left 0 (by omega),right _ (by omega),Nat.sub_self,start]
    have bad := gap_of_girth ir high w nb 0 (2*k) (by unfold k; omega) (by omega) close
    unfold k at bad
    omega

private theorem chooseTwo (ys : List V) (nd : ys.Nodup) (len : 3 ≤ ys.length) (p : V) :
    ∃ a b, a ∈ ys ∧ b ∈ ys ∧ a ≠ p ∧ b ≠ p ∧ a ≠ b := by
  match ys with
  | [] | [_] | [_,_] => simp at len
  | a::b::c::zs =>
    have ab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have ac : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have bc : b ≠ c := fun e =>
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
    by_cases ha : a = p
    · subst p
      exact ⟨b,c,by simp,by simp,ab.symm,ac.symm,bc⟩
    by_cases hb : b = p
    · subst p
      exact ⟨a,c,by simp,by simp,ab,bc.symm,ac⟩
    · exact ⟨a,b,by simp,by simp,ha,hb,ab⟩

private def Reaches (E : V → V → Prop) (k : Nat) (p u v : V) : Prop :=
  ∃ x : Nat → V, Walk E x k ∧ NB x k ∧ x 0 = u ∧ x k = v ∧ (0 < k → x 1 ≠ p)

private theorem extend {u a v : V} (ua : E u a) (h : Reaches E k u a v) :
    ∃ x : Nat → V, Walk E x (k+1) ∧ NB x (k+1) ∧ x 0 = u ∧ x (k+1) = v ∧ x 1 = a := by
  obtain ⟨y,w,n,rfl,rfl,h⟩ := h
  let x : Nat → V | 0 => u | i+1 => y i
  refine ⟨x,?_,?_,rfl,rfl,rfl⟩
  · intro i hi
    cases i with
    | zero => exact ua
    | succ i => exact w i (by omega)
  · intro i hi
    cases i with
    | zero => exact (h (by omega)).symm
    | succ i => exact n i (by omega)

private theorem branch (F : Frame E) (deg : ∀ v, 3 ≤ (F.nbr v).length)
    (g : High E t) (short : 2*k ≤ t) (p u : V) :
    ∃ ys : List V, ys.Nodup ∧ ys.length = 2^k ∧ ∀ v, v ∈ ys → Reaches E k p u v := by
  induction k generalizing p u with
  | zero =>
    refine ⟨[u],by simp,rfl,?_⟩
    intro v hv
    have e := List.mem_singleton.mp hv
    exact ⟨fun _ => u,fun i hi => by omega,fun i hi => by omega,rfl,e.symm,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb,ap,bp,ab⟩ := chooseTwo (F.nbr u) (F.nd u) (deg u) p
    have ua := (F.mem _ _).mp ha
    have ub := (F.mem _ _).mp hb
    obtain ⟨as,na,la,pa⟩ := ih (by omega) u a
    obtain ⟨bs,nb,lb,pb⟩ := ih (by omega) u b
    refine ⟨as ++ bs,List.nodup_append.mpr ⟨na,nb,?_⟩,?_,?_⟩
    · intro v hv w hw e
      obtain ⟨x,wx,nx,fx,lx,sx⟩ := extend ua (pa v hv)
      obtain ⟨y,wy,ny,fy,ly,sy⟩ := extend ub (pb w hw)
      have eq := firstStep (E := E) (fun {_ _} => F.symm) F.ir g
        (by omega) short wx nx wy ny (fx.trans fy.symm) (lx.trans (e.trans ly.symm))
      exact ab (sx.symm.trans (eq.trans sy))
    · rw [List.length_append,la,lb,Nat.pow_succ,Nat.mul_two]
    · intro v hv
      rcases List.mem_append.mp hv with h|h
      · obtain ⟨x,wx,nx,fx,lx,sx⟩ := extend ua (pa v h)
        exact ⟨x,wx,nx,fx,lx,fun _ e => ap (sx.symm.trans e)⟩
      · obtain ⟨x,wx,nx,fx,lx,sx⟩ := extend ub (pb v h)
        exact ⟨x,wx,nx,fx,lx,fun _ e => bp (sx.symm.trans e)⟩

/-- The endpoints of a binary tree of nonbacktracking walks are distinct. -/
theorem order_bound (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (deg : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (g : High E t) (short : 2*k ≤ t) : 2^k ≤ xs.length := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  have m (v : V) : 3 ≤ (F.nbr v).length := by
    change 3 ≤ degree F v
    rw [Prune.degree_eq F nd all v]
    exact deg v
  let u := xs[0]'hn
  obtain ⟨ys,ny,len,_⟩ := branch F m g short u u
  have h := charge ny xs (fun _ => [()]) (fun _ => 1)
    (fun _ _ => 1) id (fun _ => ()) (fun v _ _ => ⟨all _,by simp,Nat.le_refl _⟩)
    (fun _ _ _ _ eq _ => eq)
  simpa only [sn_cons,sn_nil,Nat.add_zero,sn_const,Nat.mul_one,List.length_singleton,len] using h

theorem minBits (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (high : High E 28) (d : 3000 * deficit E xs ≤ xs.length) :
    7 ≤ xs.length.log2 + 1 := by
  have enough : 2^6 ≤ xs.length := by
    by_cases big : 3000 ≤ xs.length
    · exact Nat.le_trans (by decide : 2^6 ≤ 3000) big
    have m (v : V) : 3 ≤ Prune.localDegree E xs v := by
      have h : 3 - Prune.localDegree E xs v ≤ deficit E xs :=
        sn_one (all v) (fun w => 3 - Prune.localDegree E xs w)
      omega
    exact order_bound (E := E) nd all hn (fun {_ _} => sym) ir m high (by decide)
  have := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr enough
  omega

end Girth31
