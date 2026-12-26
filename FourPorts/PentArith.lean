import Defs

namespace EG

/-- A power of two in the first doubling interval of any starting length at least four. -/
theorem dyadic_interval (a : Nat) (ha : 4 ≤ a) :
    ∃ n, a ≤ n ∧ n < 2*a ∧ Dyadic n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction m with
  | zero => exact ⟨4, by decide, by decide, 2, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨n, hlo, hhi, k, hk, rfl⟩ := ih
    by_cases h : 2^k = 4+m
    · refine ⟨2^(k+1), ?_, ?_, k+1, by omega, rfl⟩ <;> rw [Nat.pow_succ] <;> omega
    · exact ⟨2^k, by omega, by omega, k, hk, rfl⟩

/-- Use the long arc at exactly i turns of distance one and j turns of distance two. -/
theorem pent_sums (ds : List Nat) (h : ∀ d ∈ ds, d = 1 ∨ d = 2)
    (i j : Nat) (hi : i + ds.count 2 ≤ ds.length) (hj : j ≤ ds.count 2) :
    Sums 5 ds (2 * ds.length + ds.count 2 + 3*i + j) := by
  induction ds generalizing i j with
  | nil => simp [Sums] at hi hj ⊢; omega
  | cons d ds ih =>
    have hh := h d (by simp)
    have ht : ∀ e ∈ ds, e = 1 ∨ e = 2 := fun e he => h e (List.mem_cons_of_mem d he)
    have hk : ds.count 2 ≤ ds.length := List.count_le_length
    rcases hh with rfl | rfl
    · simp only [List.count_cons_of_ne (by decide : 1 ≠ (2:Nat)), List.length_cons, Sums] at hi hj ⊢
      cases i with
      | zero => exact ⟨_, ih ht 0 j (by omega) hj, Or.inl (by omega)⟩
      | succ i => exact ⟨_, ih ht i j (by omega) hj, Or.inr (by omega)⟩
    · simp only [List.count_cons_self, List.length_cons, Sums] at hi hj ⊢
      cases j with
      | zero => exact ⟨_, ih ht i 0 (by omega) (by omega), Or.inl (by omega)⟩
      | succ j => exact ⟨_, ih ht i j (by omega) (by omega), Or.inr (by omega)⟩

theorem pent_target (ds : List Nat) (h : ∀ d ∈ ds, d = 1 ∨ d = 2)
    (n : Nat) (hn : Dyadic n)
    (hlo : 2 * ds.length + ds.count 2 ≤ n) (hhi : n + ds.count 2 ≤ 5 * ds.length)
    (hrem : (n - (2 * ds.length + ds.count 2)) % 3 ≤ ds.count 2) :
    Good 5 ds := by
  let delta := n - (2 * ds.length + ds.count 2)
  let i := min (delta / 3) (ds.length - ds.count 2)
  let j := delta - 3*i
  have hk : ds.count 2 ≤ ds.length := List.count_le_length
  have hi : i + ds.count 2 ≤ ds.length := by unfold i; omega
  have hj : j ≤ ds.count 2 := by unfold j i delta; omega
  have he : n = 2 * ds.length + ds.count 2 + 3*i + j := by unfold j i delta; omega
  exact ⟨n, he.symm ▸ pent_sums ds h i j hi hj, hn⟩

theorem pent_interval (ds : List Nat) (h : ∀ d ∈ ds, d = 1 ∨ d = 2)
    (hk : 2 ≤ ds.count 2) (hupper : 3 * ds.count 2 ≤ ds.length + 1) :
    Good 5 ds := by
  obtain ⟨n, hlo, hhi, hn⟩ := dyadic_interval (2 * ds.length + ds.count 2) (by omega)
  exact pent_target ds h n hn hlo (by omega) (by omega)

theorem pent_good (ds : List Nat) (h : ∀ d ∈ ds, d = 1 ∨ d = 2)
    (hcase : ds.length = 2 ∨ ds.length = 4 ∨
      (6 ≤ ds.length ∧ (ds.length-1)/4 ≤ ds.count 2 ∧ ds.count 2 ≤ (ds.length+2)/4+1)) :
    Good 5 ds := by
  have hk : ds.count 2 ≤ ds.length := List.count_le_length
  by_cases h1 : 2 ≤ ds.count 2 ∧ 3 * ds.count 2 ≤ ds.length + 1
  · exact pent_interval ds h h1.1 h1.2
  by_cases h2 : ds.length = 2 ∧ ds.count 2 = 0
  · exact pent_target ds h 4 ⟨2, by decide, by decide⟩ (by omega) (by omega) (by omega)
  by_cases h3 : ds.length = 2 ∨ ds.length = 4 ∧ ds.count 2 = 0
  · exact pent_target ds h 8 ⟨3, by decide, by decide⟩ (by omega) (by omega) (by omega)
  by_cases h4 : 2 * ds.length + ds.count 2 ≤ 16
  · apply pent_target ds h 16 ⟨4, by decide, by decide⟩ h4 (by omega)
    by_cases hu : 2 ≤ ds.count 2
    · omega
    have ho : ds.length = 4 ∨ ds.length = 6 ∨ ds.length = 7 := by omega
    rcases ho with e | e | e <;> omega
  exact pent_target ds h 32 ⟨5, by decide, by decide⟩ (by omega) (by omega) (by omega)

#print axioms pent_good
end EG
