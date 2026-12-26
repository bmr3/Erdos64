import PentArith
namespace EG.Third

/-- The only residues of powers of two modulo seven. -/
theorem pow_mod_seven (k : Nat) :
    2^k % 7 = 1 ∨ 2^k % 7 = 2 ∨ 2^k % 7 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h | h <;> omega

/-- At the density one third, a gap could only occur for a power
congruent to 0 or 3 modulo 7. -/
theorem third_bound (q k n : Nat) (hk : 3*k ≤ q+4)
    (hn : Dyadic n) (h : n < 2*(2*q+k)) : n+k ≤ 5*q := by
  obtain ⟨j,hj,rfl⟩ := hn
  have hev : 2^j % 2 = 0 := by
    cases j with
    | zero => omega
    | succ j => rw [Nat.pow_succ]; omega
  have hm := pow_mod_seven j
  apply Classical.byContradiction
  intro he
  have hc : 3*k = q+3 ∨ 3*k = q+4 := by omega
  rcases hc with hq | hq <;> rcases hm with hr | hr | hr <;> omega

theorem pent_good (ds : List Nat) (h : ∀ d ∈ ds, d = 1 ∨ d = 2)
    (hcase : ds.length = 2 ∨ ds.length = 4 ∨
      (ds.length = 3 ∧ 1 ≤ ds.count 2 ∧ ds.count 2 ≤ 2) ∨
      (ds.length = 5 ∧ 2 ≤ ds.count 2 ∧ ds.count 2 ≤ 3) ∨
      (6 ≤ ds.length ∧ (ds.length-1)/3 ≤ ds.count 2 ∧ ds.count 2 ≤ (ds.length+1)/3+1)) :
    Good 5 ds := by
  by_cases hsmall : ds.length = 2 ∨ ds.length = 4
  · exact EG.pent_good ds h (by omega)
  by_cases h3 : ds.length = 3
  · apply pent_target ds h 8 ⟨3, by decide, by decide⟩ <;> omega
  by_cases h1 : ds.count 2 < 2
  · apply pent_target ds h 16 ⟨4, by decide, by decide⟩ <;> omega
  obtain ⟨n,hlo,hhi,hn⟩ := dyadic_interval (2 * ds.length + ds.count 2) (by omega)
  exact pent_target ds h n hn hlo (third_bound _ _ _ (by omega) hn hhi) (by omega)

end EG.Third
