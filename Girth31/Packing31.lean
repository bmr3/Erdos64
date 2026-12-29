import Base

/-! # Deletion and packing for the logarithmic window

All results in this file that use the existence theorem take it as the
explicit proposition `Robust xs q`. The deletion argument keeps the vertex
list fixed. A packing is a list of genuine cycles, with undirected edge
disjointness checked at every pair of distinct list positions.
-/

namespace Girth31
open StageZero
variable {V : Type} {xs : List V} {E H : V → V → Prop} {q k : Nat}

/-- Total shortfall in degree below three, including isolated vertices. -/
noncomputable def deficit (E : V → V → Prop) (xs : List V) : Nat :=
  sumN xs (fun v => 3 - Prune.localDegree E xs v)

/-- The existence statement, parametrized by the fixed vertex list and cutoff. -/
def Robust (xs : List V) (q : Nat) : Prop :=
  ∀ E : V → V → Prop, (∀ {u v}, E u v → E v u) → (∀ v, ¬ E v v) →
    High E 28 → (¬ Cycle E 30) → 3000 * deficit E xs ≤ xs.length →
      ∃ e : Nat, 2 ≤ e ∧ 2^e ≤ q ∧ Cycle E (2^e)

/-- The cycle encoding in StageZero.Cycle with the witness exposed. -/
def Simple (E : V → V → Prop) (k : Nat) (x : Nat → V) : Prop :=
  3 ≤ k ∧ Walk E x k ∧ x 0 = x k ∧ ∀ a b, a < b → b < k → x a ≠ x b

def Uses (k : Nat) (x : Nat → V) (u v : V) : Prop :=
  ∃ i, i < k ∧ ((x i = u ∧ x (i+1) = v) ∨ (x i = v ∧ x (i+1) = u))

def Separate (k : Nat) (x y : Nat → V) : Prop :=
  ∀ u v, Uses k x u v → ¬ Uses k y u v

def Packing (E : V → V → Prop) (k : Nat) (p : List (Nat → V)) : Prop :=
  (∀ x, x ∈ p → Simple E k x) ∧ p.Pairwise (Separate k)

def VertexSeparate (k : Nat) (x y : Nat → V) : Prop :=
  ∀ i j, i < k → j < k → x i ≠ y j

def Short (k : Nat) : Prop := 3 ≤ k ∧ (k ≤ 28 ∨ k = 30) ∧ ∀ e : Nat, k ≠ 2^e

private def Sub (H E : V → V → Prop) : Prop :=
  ∀ ⦃u v⦄, H u v → E u v

private def Sym (E : V → V → Prop) : Prop :=
  ∀ ⦃u v⦄, E u v → E v u

private theorem Sub.cycle (s : Sub H E) : Cycle H k → Cycle E k := by
  rintro ⟨hk,x,w,c,d⟩
  exact ⟨hk,x,fun i hi => s (w i hi),c,d⟩

private theorem Sub.pack {p : List (Nat → V)} (s : Sub H E)
    (pp : Packing H k p) : Packing E k p := by
  refine ⟨?_,pp.2⟩
  intro x hx
  obtain ⟨h,w,c,d⟩ := pp.1 x hx
  exact ⟨h,fun i hi => s (w i hi),c,d⟩

private theorem Uses.flip {x : Nat → V} {u v : V} (h : Uses k x u v) :
    Uses k x v u := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi,h.symm⟩

private def cut (E : V → V → Prop) (k : Nat) (x : Nat → V) (u v : V) : Prop :=
  E u v ∧ ¬ Uses k x u v

private theorem apart {x y : Nat → V} (w : Walk (cut E k x) y k) :
    Separate k x y := by
  rintro u v hu ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (w i hi).2 hu
  · exact (w i hi).2 hu.flip

private noncomputable def bit (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

private theorem degree_bits (E : V → V → Prop) (xs : List V) (u : V) :
    Prune.localDegree E xs u = sumN xs (fun v => bit (E u v)) := rfl

private theorem delta (nd : xs.Nodup) (a : V) :
    sumN xs (fun u => bit (a = u)) ≤ 1 := by
  apply sn_single nd
  · intro u _; unfold bit; split <;> decide
  · intro u _ hu v _ hv
    simp [bit] at hu hv
    exact hu.symm.trans hv

private theorem point (nd : xs.Nodup) (a b : V) :
    sumN xs (fun u => sumN xs (fun v => bit (a = u ∧ b = v))) ≤ 1 := by
  apply Nat.le_trans _ (delta nd a)
  apply sn_le
  intro u _
  by_cases h : a = u
  · have t : bit (a = u) = 1 := by simp [bit,h]
    rw [t]
    refine Nat.le_trans (sn_le ?_) (delta nd b)
    intro v _; simp [h]
  · simp [h,bit]

private noncomputable def incidence (x : Nat → V) (i : Nat) (u v : V) : Nat :=
  bit (x i = u ∧ x (i+1) = v) + bit (x (i+1) = u ∧ x i = v)

private theorem incidence_sum (nd : xs.Nodup) (x : Nat → V) (i : Nat) :
    sumN xs (fun u => sumN xs (incidence x i u)) ≤ 2 := by
  unfold incidence
  simp only [sn_add]
  exact Nat.add_le_add (point nd _ _) (point nd _ _)

private theorem degree_cut (E : V → V → Prop) (xs : List V) (k : Nat)
    (x : Nat → V) (u : V) :
    Prune.localDegree E xs u ≤ Prune.localDegree (cut E k x) xs u +
      sumN (List.range k) (fun i => sumN xs (incidence x i u)) := by
  rw [degree_bits,degree_bits,sn_swap (List.range k) xs,← sn_add]
  apply sn_le
  intro v _
  by_cases h : Uses k x u v
  · obtain ⟨i,hi,h⟩ := h
    have one := sn_one (List.mem_range.mpr hi) (fun j => incidence x j u v)
    have hv : 1 ≤ incidence x i u v := by
      rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [incidence,bit,ha,hb]
    have hv' : bit (E u v) ≤ 1 := by unfold bit; split <;> decide
    exact Nat.le_trans (Nat.le_trans hv' (Nat.le_trans hv one)) (Nat.le_add_left _ _)
  · simp [cut,h]

private theorem cost (nd : xs.Nodup) (E : V → V → Prop) (k : Nat) (x : Nat → V) :
    deficit (cut E k x) xs ≤ deficit E xs + 2*k := by
  let g (u : V) (i : Nat) := sumN xs (incidence x i u)
  calc
    _ ≤ deficit E xs + sumN xs (fun u => sumN (List.range k) (g u)) := by
      unfold deficit
      rw [← sn_add]
      apply sn_le
      intro u _
      have h := degree_cut E xs k x u
      unfold g
      omega
    _ ≤ deficit E xs + 2*k := by
      rw [sn_swap xs (List.range k)]
      apply Nat.add_le_add_left
      apply Nat.le_trans (m := sumN (List.range k) (fun _ => 2))
      · exact sn_le fun i _ => incidence_sum nd x i
      · rw [sn_const,List.length_range,Nat.mul_comm]
        exact Nat.le_refl _

private theorem zero (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) :
    deficit E xs = 0 := by
  unfold deficit
  exact (sn_congr (g := fun _ => 0) (fun v _ => Nat.sub_eq_zero_of_le (minimum v))).trans
    (sn_zero xs)

/- Greedy deletion. We only need an upper bound on all packings, so
   we never have to construct a finite space of all possible cycles. -/
private theorem eraseLength (nd : xs.Nodup) (k b : Nat) (s : Sym E)
    (lim : ∀ p, Packing E k p → p.length ≤ b) :
    ∃ H : V → V → Prop, Sub H E ∧ Sym H ∧ ¬ Cycle H k ∧
      deficit H xs ≤ deficit E xs + 2*k*b := by
  induction b generalizing E with
  | zero =>
    refine ⟨E,fun _ _ e => e,s,?_,by simp⟩
    rintro ⟨hk,x,w,c,d⟩
    have h := lim [x] ⟨by simpa using (show Simple E k x from ⟨hk,w,c,d⟩),by simp⟩
    simp at h
  | succ b ih =>
    by_cases h : Cycle E k
    · obtain ⟨hk,x,w,c,d⟩ := h
      have sym : Sym (cut E k x) :=
        fun _ _ e => ⟨s e.1,fun h => e.2 h.flip⟩
      have sub : Sub (cut E k x) E := fun _ _ e => e.1
      have lim' (p) (pp : Packing (cut E k x) k p) : p.length ≤ b := by
        have h := lim (x :: p) (by
          refine ⟨?_,List.pairwise_cons.mpr ⟨?_,pp.2⟩⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl|hy
            · exact ⟨hk,w,c,d⟩
            · exact (sub.pack pp).1 _ hy
          · intro y hy
            exact apart (pp.1 _ hy).2.1)
        exact Nat.le_of_succ_le_succ h
      obtain ⟨H,ss,sh,absent,hc⟩ := ih sym lim'
      refine ⟨H,fun _ _ e => sub (ss e),sh,absent,?_⟩
      have := cost nd E k x
      rw [Nat.mul_succ]
      omega
    · exact ⟨E,fun _ _ e => e,s,h,Nat.le_add_right _ _⟩

private theorem eraseLengths (nd : xs.Nodup) (ks : List Nat) (b : Nat) (s : Sym E)
    (lim : ∀ k, k ∈ ks → ∀ p, Packing E k p → p.length ≤ b) :
    ∃ H : V → V → Prop, Sub H E ∧ Sym H ∧ (∀ k, k ∈ ks → ¬ Cycle H k) ∧
      deficit H xs ≤ deficit E xs + 2*ks.sum*b := by
  induction ks generalizing E with
  | nil => exact ⟨E,fun _ _ e => e,s,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨F,sf,fs,nk,c1⟩ := eraseLength nd k b s (lim k (by simp))
    obtain ⟨H,sh,hs,nks,c2⟩ := ih fs
      (fun i hi p pp => lim i (List.mem_cons_of_mem _ hi) p (sf.pack pp))
    refine ⟨H,fun _ _ e => sf (sh e),hs,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact fun c => nk (sh.cycle c)
      · exact nks i h
    · rw [List.sum_cons,Nat.mul_add,Nat.add_mul]
      omega

/-- A family of forbidden lengths which is unavoidable in every low-deficit
    spanning subgraph forces many edge-disjoint cycles of one length. -/
private theorem common (nd : xs.Nodup) (s : Sym E)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (ks : List Nat) (t : Nat) (tp : 0 < t) (costBound : ks.sum ≤ t)
    (force : ∀ H, Sub H E → Sym H → 3000 * deficit H xs ≤ xs.length →
      ∃ k, k ∈ ks ∧ Cycle H k) :
    ∃ k, k ∈ ks ∧ ∃ p, Packing E k p ∧ xs.length < 6000*t*p.length := by
  apply Classical.byContradiction
  intro nope
  let b := xs.length / (6000*t)
  have lim (k) (hk : k ∈ ks) (p) (pp : Packing E k p) : p.length ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 6000) tp)).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_not_lt (fun h => nope ⟨k,hk,p,pp,h⟩)
  obtain ⟨H,sh,hs,kill,c⟩ := eraseLengths nd ks b s lim
  have z := zero minimum
  rw [z,Nat.zero_add] at c
  have c' : 3000 * deficit H xs ≤ xs.length := by
    calc
      _ ≤ 3000 * (2*t*b) := Nat.mul_le_mul_left 3000 (Nat.le_trans c
        (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 costBound)))
      _ = b*(6000*t) := by rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm _ b]
      _ ≤ xs.length := Nat.div_mul_le_self _ _
  obtain ⟨k,hk,cy⟩ := force H sh hs c'
  exact kill k hk cy

private def powers : Nat → List Nat
  | 0 => []
  | j+1 => if 2 ≤ j+1 then 2^(j+1) :: powers j else powers j

private theorem powers_mem (k j : Nat) :
    k ∈ powers j ↔ ∃ e : Nat, 2 ≤ e ∧ e ≤ j ∧ k = 2^e := by
  induction j with
  | zero =>
    constructor
    · simp [powers]
    · rintro ⟨e,h,l,_⟩; omega
  | succ j ih =>
    rw [powers]
    split
    · rename_i hj
      rw [List.mem_cons,ih]
      constructor
      · rintro (h|⟨e,he,le,h⟩)
        · exact ⟨_,hj,Nat.le_refl _,h⟩
        · exact ⟨e,he,by omega,h⟩
      · rintro ⟨e,he,le,h⟩
        by_cases et : e = j+1
        · exact Or.inl (et ▸ h)
        · exact Or.inr ⟨e,he,by omega,h⟩
    · rw [ih]
      constructor <;> rintro ⟨e,he,le,h⟩ <;> omega

private theorem powers_sum (j : Nat) : (powers j).sum ≤ 2*2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [powers]
    split
    · rw [List.sum_cons,Nat.pow_succ]
      omega
    · rw [Nat.pow_succ]
      omega

/-- Corollary 2. The exponent is chosen before the entire packing. -/
theorem dyadicPacking (nd : xs.Nodup) (sym : ∀ {u v}, E u v → E v u)
    (ir : ∀ v, ¬ E v v) (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (high : High E 28) (nc : ¬ Cycle E 30) (qp : 0 < q)
    (r : Robust xs q) :
    ∃ e : Nat, 2 ≤ e ∧ 2^e ≤ q ∧
      ∃ p, Packing E (2^e) p ∧ xs.length < 12000*q*p.length := by
  have b := Nat.le_trans (powers_sum q.log2)
    (Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt qp)))
  have force (H : V → V → Prop) (s : Sub H E) (hs : Sym H)
      (d : 3000 * deficit H xs ≤ xs.length) :
      ∃ k, k ∈ powers q.log2 ∧ Cycle H k := by
    obtain ⟨e,he,le,cy⟩ := r H (fun {_ _} h => hs h) (fun v a => ir v (s a))
      (fun i hi c => high i hi (s.cycle c)) (fun c => nc (s.cycle c)) d
    exact ⟨_,(powers_mem _ _).mpr ⟨e,he,(Nat.le_log2 (by omega)).mpr le,rfl⟩,cy⟩
  obtain ⟨k,hk,p,pp,pl⟩ := common nd (fun _ _ => sym) minimum (powers q.log2)
    (2*q) (by omega) b force
  obtain ⟨e,he,le,rfl⟩ := (powers_mem _ _).mp hk
  rw [← Nat.mul_assoc] at pl
  exact ⟨e,he,(Nat.le_log2 (by omega)).mp le,p,pp,pl⟩

private def smallLengths : List Nat :=
  (List.range 31).filter (fun k => decide (3 ≤ k ∧ k ≠ 4 ∧ k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 29))

private theorem small_mem (k : Nat) :
    k ∈ smallLengths ↔ k ≤ 30 ∧ 3 ≤ k ∧ k ≠ 4 ∧ k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 29 := by
  simp only [smallLengths,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

private theorem small_short {k : Nat} (h : k ∈ smallLengths) : Short k := by
  have hb := (small_mem k).mp h
  refine ⟨by omega,by omega,?_⟩
  intro e he
  have hlt : e < 5 := by
    apply Classical.byContradiction
    intro large
    have t : 32 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ e)
    omega
  have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp at he <;> omega

/-- Corollary 3. No girth condition. The common length cannot be 29. -/
theorem shortPacking (nd : xs.Nodup) (sym : ∀ {u v}, E u v → E v u)
    (ir : ∀ v, ¬ E v v) (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (large : 16 ≤ q) (r : Robust xs q)
    (missing : ∀ e : Nat, 2 ≤ e → 2^e ≤ q → ¬ Cycle E (2^e)) :
    ∃ k, Short k ∧ ∃ p, Packing E k p ∧ xs.length < 2430000*p.length := by
  have force (H : V → V → Prop) (s : Sub H E) (hs : Sym H)
      (d : 3000 * deficit H xs ≤ xs.length) :
      ∃ k, k ∈ smallLengths ∧ Cycle H k := by
    apply Classical.byContradiction
    intro no
    have n (k : Nat) (h : k ∈ smallLengths) : ¬ Cycle H k := fun c => no ⟨k,h,c⟩
    have a4 : ¬ Cycle H 4 := fun c => missing 2 (by decide) (by simp; omega) (s.cycle c)
    have a8 : ¬ Cycle H 8 := fun c => missing 3 (by decide) (by simp; omega) (s.cycle c)
    have a16 : ¬ Cycle H 16 := fun c => missing 4 (by decide) large (s.cycle c)
    have g : High H 28 := by
      intro i hi c
      have hi' := c.1
      have ne4 : i ≠ 4 := fun eq => a4 (eq ▸ c)
      have ne8 : i ≠ 8 := fun eq => a8 (eq ▸ c)
      have ne16 : i ≠ 16 := fun eq => a16 (eq ▸ c)
      exact n i ((small_mem i).mpr (by omega)) c
    obtain ⟨e,he,le,cy⟩ := r H (fun {_ _} h => hs h) (fun v a => ir v (s a))
      g (n 30 (by decide)) d
    exact missing e he le (s.cycle cy)
  obtain ⟨k,hk,p,pp,pl⟩ := common nd (fun _ _ => sym) minimum smallLengths
    405 (by decide) (by decide) force
  exact ⟨k,small_short hk,p,pp,pl⟩

/-- The sharper specialization at girth at least 29. -/
theorem thirtyPacking (nd : xs.Nodup) (sym : ∀ {u v}, E u v → E v u)
    (ir : ∀ v, ¬ E v v) (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (high : High E 28) (r : Robust xs q)
    (missing : ∀ e : Nat, 2 ≤ e → 2^e ≤ q → ¬ Cycle E (2^e)) :
    ∃ p, Packing E 30 p ∧ xs.length < 180000*p.length := by
  have force (H : V → V → Prop) (s : Sub H E) (hs : Sym H)
      (d : 3000 * deficit H xs ≤ xs.length) :
      ∃ k, k ∈ [30] ∧ Cycle H k := by
    refine ⟨30,by simp,?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨e,he,le,cy⟩ := r H (fun {_ _} h => hs h) (fun v a => ir v (s a))
      (fun i hi c => high i hi (s.cycle c)) no d
    exact missing e he le (s.cycle cy)
  obtain ⟨k,hk,p,pp,pl⟩ := common nd (fun _ _ => sym) minimum [30]
    30 (by decide) (by decide) force
  have eq := List.mem_singleton.mp hk
  subst k
  exact ⟨p,pp,pl⟩

/-- Least positive power of two at least 20480 times the binary digit count. -/
def cap (n : Nat) := 2 ^ ((20480 * (n.log2 + 1) - 1).log2 + 1)

theorem cap_ge (n : Nat) : 20480 * (n.log2 + 1) ≤ cap n := by
  let m := 20480 * (n.log2 + 1) - 1
  have p : m ≠ 0 := by unfold m; omega
  have h : m < cap n := (Nat.log2_lt p).mp (Nat.lt_succ_self m.log2)
  unfold m at h
  omega

theorem cap_lt (n : Nat) : cap n < 40960 * (n.log2 + 1) := by
  unfold cap
  rw [Nat.pow_succ]
  have h := Nat.log2_self_le (n := 20480 * (n.log2 + 1) - 1) (by omega)
  omega

theorem cap_least (n e : Nat) (p : 20480 * (n.log2 + 1) ≤ 2^e) :
    cap n ≤ 2^e := by
  unfold cap
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.log2_lt (by omega)).mpr (by omega)

theorem cap_power (n : Nat) : ∃ e : Nat, 2 ≤ e ∧ cap n = 2^e := by
  refine ⟨(20480 * (n.log2 + 1) - 1).log2 + 1,?_,rfl⟩
  have t := (Nat.le_log2 (n := 20480 * (n.log2 + 1) - 1) (by omega) (k := 1)).mpr
    (by change 2 ≤ _; omega)
  omega

/-- The minimum-degree, girth-31 form with the public logarithmic bound. -/
theorem girth31 (sym : ∀ {u v}, E u v → E v u)
    (ir : ∀ v, ¬ E v v) (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (high : High E 30) (r : Robust xs (cap xs.length)) :
    ∃ e : Nat, 2 ≤ e ∧ 2^e < 40960 * (xs.length.log2 + 1) ∧ Cycle E (2^e) := by
  obtain ⟨e,he,le,cy⟩ := r E (fun {_ _} => sym) ir
    (fun k hk => high k (by omega)) (high 30 (by decide)) (by rw [zero minimum]; simp)
  exact ⟨e,he,Nat.lt_of_le_of_lt le (cap_lt _),cy⟩

theorem logarithmicPacking (nd : xs.Nodup) (sym : ∀ {u v}, E u v → E v u)
    (ir : ∀ v, ¬ E v v) (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (high : High E 28) (nc : ¬ Cycle E 30) (r : Robust xs (cap xs.length)) :
    ∃ e : Nat, 2 ≤ e ∧ 2^e < 40960 * (xs.length.log2 + 1) ∧
      ∃ p, Packing E (2^e) p ∧ xs.length < 491520000*(xs.length.log2 + 1)*p.length := by
  have qp : 0 < cap xs.length := by have := cap_ge xs.length; omega
  obtain ⟨e,he,le,p,pp,pl⟩ := dyadicPacking (E := E) nd (fun {_ _} => sym) ir minimum high nc qp r
  refine ⟨e,he,Nat.lt_of_le_of_lt le (cap_lt _),p,pp,Nat.lt_of_lt_of_le pl ?_⟩
  apply Nat.mul_le_mul_right
  have := cap_lt xs.length
  omega

private theorem Simple.around {x : Nat → V} (hx : Simple E k x) (i : Nat) (hi : i < k) :
    ∃ a b, a ≠ b ∧ Uses k x (x i) a ∧ Uses k x (x i) b := by
  obtain ⟨hk,_,cl,inj⟩ := hx
  by_cases z : i = 0
  · subst i
    refine ⟨x 1,x (k-1),inj 1 (k-1) (by omega) (by omega),?_,?_⟩
    · exact ⟨0,hi,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨k-1,by omega,Or.inr ⟨rfl,by rw [show k-1+1 = k by omega,cl]⟩⟩
  refine ⟨x (i-1),x (i+1),?_,?_,?_⟩
  · by_cases h : i+1 < k
    · exact inj _ _ (by omega) h
    · rw [show i+1 = k by omega,← cl]
      exact (inj _ _ (by omega) (by omega)).symm
  · exact ⟨i-1,by omega,Or.inr ⟨rfl,by rw [show i-1+1 = i by omega]⟩⟩
  · exact ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩

private theorem Simple.edge {x : Nat → V} {u v : V}
    (hx : Simple E k x) (s : Sym E) (h : Uses k x u v) : E u v := by
  obtain ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact hx.2.1 i hi
  · exact s (hx.2.1 i hi)

private theorem four (all : ∀ v, v ∈ xs) (u a b c d : V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ea : E u a) (eb : E u b) (ec : E u c) (ed : E u d) :
    4 ≤ Prune.localDegree E xs u := by
  have nd : [a,b,c,d].Nodup := by simp [ab,ac,ad,bc,bd,cd]
  have h := charge nd xs (fun _ => [()]) (fun _ => 1)
    (fun v _ => bit (E u v)) id (fun _ => ())
    (by
      intro x hx _
      refine ⟨all _,by simp,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> simp [bit,ea,eb,ec,ed])
    (fun _ _ _ _ eq _ => eq)
  rw [degree_bits]
  simpa only [sn_cons,sn_nil,Nat.add_zero] using h

/-- At maximum degree three the same families are vertex-disjoint. -/
theorem Packing.vertexDisjoint {p : List (Nat → V)}
    (h : Packing E k p) (all : ∀ v, v ∈ xs) (sym : ∀ {u v}, E u v → E v u)
    (cubic : ∀ v, Prune.localDegree E xs v ≤ 3) :
    p.Pairwise (VertexSeparate k) := by
  induction p with
  | nil => exact List.Pairwise.nil
  | cons x p ih =>
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp h.2
    refine List.pairwise_cons.mpr ⟨?_,ih ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy),rest⟩⟩
    intro y hy i j hi hj same
    have hx := h.1 x (by simp)
    have hy' := h.1 y (List.mem_cons_of_mem _ hy)
    obtain ⟨a,b,ab,ha,hb⟩ := hx.around i hi
    obtain ⟨c,d,cd,hc,hd⟩ := hy'.around j hj
    rw [← same] at hc hd
    have ne {a b : V} (ha : Uses k x (x i) a) (hb : Uses k y (x i) b) : a ≠ b := by
      rintro rfl
      exact apart y hy _ _ ha hb
    have s : Sym E := fun _ _ => sym
    have t := four all (x i) a b c d ab (ne ha hc) (ne ha hd) (ne hb hc) (ne hb hd) cd
      (hx.edge s ha) (hx.edge s hb) (hy'.edge s hc) (hy'.edge s hd)
    have := cubic (x i)
    omega

end Girth31
