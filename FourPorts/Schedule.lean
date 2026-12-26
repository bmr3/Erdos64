import Third

/-!
# Flexible schedules on pentagons

We prepend turns to the current word. The phase records how many near
turns have been taken since the last far turn. Consecutive far turns
are separated by two, three, or four near turns.
-/

namespace EG.Q

def Sched (r : Nat) (ds : List Nat) : Prop :=
  r ≤ 4 ∧ ∀ u v, ds = u ++ v →
    (u.length + (4-r))/5 ≤ u.count 2 ∧ u.count 2 ≤ (u.length + (2-r))/3

theorem sched_nil : Sched 2 [] := by
  refine ⟨by decide, ?_⟩
  intro u v e
  cases u <;> simp_all

variable {r : Nat} {ds : List Nat}

theorem add_far (h : Sched r ds) (hr : 2 ≤ r) : Sched 0 (2::ds) := by
  refine ⟨by decide, ?_⟩
  intro u v e
  cases u with
  | nil => simp
  | cons d u =>
    obtain ⟨rfl, he⟩ := List.cons.inj e
    have hu := h.2 u v he
    simp only [List.length_cons, List.count_cons_self]
    omega

theorem add_near (h : Sched r ds) (hr : r < 4) : Sched (r+1) (1::ds) := by
  refine ⟨by omega, ?_⟩
  intro u v e
  cases u with
  | nil =>
    simp only [List.length_nil, List.count_nil]
    omega
  | cons d u =>
    obtain ⟨rfl, he⟩ := List.cons.inj e
    have hu := h.2 u v he
    simp only [List.length_cons, List.count_cons_of_ne (by decide : 1 ≠ (2 : Nat))]
    omega

theorem Sched.prefix {u v : List Nat} (h : Sched r ds) (e : ds = u ++ v) :
    Sched r u := by
  refine ⟨h.1, ?_⟩
  intro a b he
  apply h.2 a (b ++ v)
  rw [e, he, List.append_assoc]

theorem sum_count (letters : ∀ d ∈ ds, d = 1 ∨ d = 2) :
    ds.sum = ds.length + ds.count 2 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have ht := ih fun x hx => letters x (List.mem_cons_of_mem _ hx)
    rcases letters d (by simp) with rfl | rfl <;> simp [ht] <;> omega

theorem phase0 (h : Sched 0 ds) (letters : ∀ d ∈ ds, d = 1 ∨ d = 2)
    (hh : 4 ≤ ds.length) : (ds.take 3).sum = 4 := by
  have hc := h.2 (ds.take 3) (ds.drop 3) (List.take_append_drop _ _).symm
  have he := sum_count (ds := ds.take 3) (fun d hd => letters d (List.mem_of_mem_take hd))
  rw [List.length_take] at hc he
  omega

/-- If the first nine prescribed turns contain at least two far turns,
the only small obstructions are a near triangle or a pentagon with one
far turn. The phase restriction guarantees this lower bound at length nine. -/
theorem allowed (h : Sched r ds) (letters : ∀ d ∈ ds, d = 1 ∨ d = 2)
    {z : Nat} (hz : z = 1 ∨ z = 2) (hr : r ≤ 3) (hn : 0 < ds.length)
    (ng : ¬ Good 5 (ds ++ [z])) :
    (ds.length = 2 ∧ r ≥ 2 ∧ ds.sum + z = 3) ∨
    (ds.length = 4 ∧ ds.sum + z = 6) := by
  have s := h.2 ds [] (List.append_nil _).symm
  have he := sum_count letters
  have hl : ∀ d ∈ ds ++ [z], d = 1 ∨ d = 2 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact letters d hd
    · exact (List.mem_singleton.mp hd).symm ▸ hz
  have hk : (ds ++ [z]).count 2 = ds.count 2 + (z-1) := by
    rcases hz with rfl | rfl <;> simp
  have hlen : (ds ++ [z]).length = ds.length + 1 := by simp
  apply Classical.byContradiction
  intro ha
  apply ng
  by_cases small : ds.length ≤ 4
  · apply Third.pent_good _ hl
    omega
  by_cases low : (ds ++ [z]).count 2 < 2
  · have hq : (ds ++ [z]).length = 6 ∨ (ds ++ [z]).length = 7 ∨
        (ds ++ [z]).length = 8 ∨ (ds ++ [z]).length = 9 := by omega
    have hk1 : (ds ++ [z]).count 2 = 1 := by omega
    rcases hq with hq | hq | hq | hq
    · apply pent_target _ hl 16 ⟨4, by decide, by decide⟩ <;> omega
    · apply pent_target _ hl 16 ⟨4, by decide, by decide⟩ <;> omega
    · apply pent_target _ hl 32 ⟨5, by decide, by decide⟩ <;> omega
    · apply pent_target _ hl 32 ⟨5, by decide, by decide⟩ <;> omega
  obtain ⟨n,hlo,hhi,hpow⟩ :=
    dyadic_interval (2 * (ds ++ [z]).length + (ds ++ [z]).count 2) (by omega)
  exact pent_target _ hl n hpow hlo (Third.third_bound _ _ _ (by omega) hpow hhi) (by omega)

end EG.Q
