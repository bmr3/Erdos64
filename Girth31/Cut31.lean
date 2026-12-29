import Trails31

/-! # Girth31 — embedding simple terminal extensions in the legal column -/

namespace Trails31
noncomputable section
open Classical Finset Matrix31 Terminal31 StageZero StageZero.Survival

/-- Charge each term in a finite sum injectively to a two-stage enumerator. -/
theorem transfer {X Y Z : Type} (S : Finset X) (T : Finset Y) (U : Y → Finset Z)
    (f : X → ℝ) (g : Y → Z → ℝ) (a : X → Y) (b : X → Z)
    (hg : ∀ y ∈ T, ∀ z ∈ U y, 0 ≤ g y z)
    (hmem : ∀ x ∈ S, a x ∈ T ∧ b x ∈ U (a x) ∧ f x ≤ g (a x) (b x))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, a x = a y → b x = b y → x = y) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, ∑ z ∈ U y, g y z := by
  let q : X → Σ _ : Y, Z := fun x => ⟨a x,b x⟩
  let p : (Σ _ : Y, Z) → ℝ := fun x => g x.1 x.2
  have hq : Set.InjOn q ↑S := by
    intro x hx y hy he
    exact hinj _ hx _ hy (congrArg (fun z => z.1) he) (congrArg (fun z => z.2) he)
  have hs : S.image q ⊆ T.sigma (α := fun _ => Z) U := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_sigma.mpr ⟨(hmem x hx).1,(hmem x hx).2.1⟩
  calc
    _ ≤ ∑ x ∈ S, p (q x) := sum_le_sum fun x hx => (hmem x hx).2.2
    _ = ∑ x ∈ S.image q, p x := (sum_image hq).symm
    _ ≤ ∑ x ∈ T.sigma (α := fun _ => Z) U, p x := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro x hx _
      exact hg _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hx).2
    _ = _ := sum_sigma _ _ _

variable {V : Type} {E : V → V → Prop} {n T : ℕ} {u v : V}

def accept (F : Frame E) (T n : ℕ) (u a b : V) (x : ℕ → V) : ℝ :=
  if Path.ends (n+1) a (b,u) x ∧ Gap x (n+1) T then (wt F.w x (n+1) : ℝ) else 0

def columnTerm (F : Frame E) (T n : ℕ) (u v : V) (x : ℕ → V) : ℝ :=
  coeff F v * (∑ a ∈ nbr F v, ∑ b ∈ nbr F u, accept F T n u a b x) /
    ((F.D:ℝ)*rho)^n

theorem accept_nonneg (F : Frame E) (T n : ℕ) (u a b : V) (x : ℕ → V) :
    0 ≤ accept F T n u a b x := by
  unfold accept
  split <;> positivity

theorem column_nonneg (F : Frame E) (T n : ℕ) (u v : V) (x : ℕ → V) :
    0 ≤ columnTerm F T n u v x :=
  div_nonneg (mul_nonneg (coeff_pos _ _).le
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => accept_nonneg ..))))
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) rho_pos.le) _)

theorem weight_le_column (F : Frame E) (T : ℕ) (x : ℕ → V)
    (hw : Walk E x (n+1)) (hu : x (n+1) = u) (hd : distinct x (n+1)) :
    weight F (n+1,x) ≤ columnTerm F T n u (x 0) x := by
  have h1 : x 1 ∈ nbr F (x 0) := (nbr_mem _ _ _).mpr (hw 0 (Nat.succ_pos _))
  have h2 : x n ∈ nbr F u := (nbr_mem _ _ _).mpr (hu ▸ F.symm (hw n (Nat.lt_succ_self _)))
  have he : Path.ends (n+1) (x 1) (x n,u) x := ⟨rfl,Prod.ext rfl hu⟩
  have hg : Gap x (n+1) T := fun i j hij hj eq => False.elim (hd _ _ hij hj eq)
  have hl : (wt F.w x (n+1) : ℝ) ≤
      ∑ a ∈ nbr F (x 0), ∑ b ∈ nbr F u, accept F T n u a b x := by
    apply le_trans _ (single_le_sum (f := fun a => ∑ b ∈ nbr F u, accept F T n u a b x)
      (fun _ _ => sum_nonneg (fun _ _ => accept_nonneg ..)) h1)
    apply le_trans _ (single_le_sum (f := fun b => accept F T n u (x 1) b x)
      (fun _ _ => accept_nonneg ..) h2)
    simp [accept,he,hg]
  have heq : weight F (n+1,x) =
      coeff F (x 0) * (wt F.w x (n+1) : ℝ) / ((F.D:ℝ)*rho)^n := by
    simp only [weight,paid,Nat.succ_ne_zero,if_false,Nat.cast_mul,coeff,t_scale,pow_succ]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (coeff_pos _ _).le)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) rho_pos.le) _)

variable [Fintype V]

theorem terminal_sum (F : Frame E) (C : Path.Catalog E) (n T : ℕ) (u : V) :
    terminal F (Path.legal C F T (n+1)) n u =
      ∑ v, ∑ x ∈ (C.words v (n+1)).toFinset, columnTerm F T n u v x := by
  rw [terminal, raw, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  unfold columnTerm
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum, ← mul_sum, sum_comm (s := (C.words v (n+1)).toFinset)]
  congr 2
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, Path.run, cast_sumN _ (F.nd u)]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_one,Path.legal,cast_sumN _ (C.nd v (n+1)),accept,Nat.cast_ite,Nat.cast_zero]

theorem cut_le_terminal (F : Frame E) (C : Path.Catalog E) (n T : ℕ) (u : V) :
    ∑ v ∈ nbr F u, via F (cut C n u) v ≤ terminal F (Path.legal C F T (n+1)) n u := by
  rw [via_trial F (cut C n u) (filter_subset _ (trialSet C n u)), terminal_sum]
  refine transfer _ _ _ _ _ (fun w => w.2 0) (fun w => w.2)
    (fun _ _ _ _ => column_nonneg ..) ?_ ?_
  · rintro ⟨k,x⟩ hw
    obtain ⟨ht,hd,hk⟩ := mem_filter.mp hw
    change k = n+1 at hk
    subst k
    obtain ⟨_,_,h,_⟩ := mem_trial.mp ht
    exact ⟨mem_univ _, List.mem_toFinset.mpr ((C.mem _ _ _).mpr
      ⟨⟨h.walk,h.nb,rfl⟩,h.canonical⟩), weight_le_column F T x h.walk h.sink hd⟩
  · intro w hw w' hw' _ he
    exact Prod.ext ((mem_filter.mp hw).2.2.trans (mem_filter.mp hw').2.2.symm) he

end
end Trails31
#print axioms Trails31.cut_le_terminal
