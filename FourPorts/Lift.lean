import Defs

namespace EG

/-!
An arc inside a pentagon is recorded by its starting port and the
subsequent ports, including the exit port. The final step out of the
pentagon uses the external edge. The finite checks below concern only
the 20 ordered choices of distinct ports in one pentagon.
-/

private def arcOK (i : Port) : List Port → Port → Bool
  | [], j => decide (i = j)
  | a::as, j => decide (Near i a) && arcOK a as j

private def arcTail (i : Port) (n : Nat) (forward : Bool) : List Port :=
  (List.range n).map (fun k =>
    Fin.ofNat 5 (i.val + (if forward then k+1 else 5-(k+1))))

private def arc (i j : Port) (n : Nat) : List Port :=
  arcTail i n (decide ((i.val + n) % 5 = j.val))

private theorem arc_specs : ∀ i j : Port, i ≠ j →
    (arcOK i (arc i j (dist i j)) j = true ∧
      (i :: arc i j (dist i j)).Nodup) ∧
    (arcOK i (arc i j (5-dist i j)) j = true ∧
      (i :: arc i j (5-dist i j)).Nodup) := by
  decide +kernel

variable {B : Type} {f : Site B → Site B}

private theorem step_arc {x : B} {i j : Port} {ps : List Port}
    {ws : List (Site B)} {y : Site B}
    (h : arcOK i ps j = true)
    (hrest : Steps (Adj f) (f (x,j)) ws y) :
    Steps (Adj f) (x,i) (((i::ps).map (Prod.mk x)) ++ ws) y := by
  induction ps generalizing i with
  | nil =>
    simp [arcOK] at h
    subst i
    exact ⟨rfl, f (x,j), Or.inr rfl, hrest⟩
  | cons a as ih =>
    simp [arcOK] at h
    exact ⟨rfl, (x,a), Or.inl ⟨rfl, h.1⟩, ih h.2⟩

/-- A simple route in the quotient lifts to a path with the selected
length. The membership invariant keeps all intermediate vertices inside
their respective blocks. As in `Steps`, the final site is not counted. -/
theorem lift_route {x y : Site B} {ts : List (Turn B)} {n : Nat}
    (hr : Route f x ts y) (hn : (ts.map Turn.block).Nodup)
    (hs : Sums 5 (ts.map Turn.d) n) :
    ∃ vs : List (Site B), Steps (Adj f) x vs y ∧ vs.Nodup ∧ vs.length = n ∧
      ∀ v ∈ vs, v.1 ∈ ts.map Turn.block := by
  induction ts generalizing x n with
  | nil =>
    exact ⟨[], hr, List.nodup_nil, Eq.symm hs, by simp⟩
  | cons t ts ih =>
    rw [Route] at hr
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, Sums] at hs
    obtain ⟨m, hs, heq⟩ := hs
    obtain ⟨ws, hp, hw, hl, hm⟩ := ih hr.2 hn.2 hs
    have choose : ∃ d : Nat, n = (1+d)+m ∧
        arcOK t.i (arc t.i t.j d) t.j = true ∧ (t.i :: arc t.i t.j d).Nodup := by
      rcases heq with h | h
      · exact ⟨t.d, h, (arc_specs t.i t.j t.ne).1⟩
      · exact ⟨5-t.d, h, (arc_specs t.i t.j t.ne).2⟩
    obtain ⟨d, hd, hOK, hNo⟩ := choose
    let part := (t.i :: arc t.i t.j d).map (Prod.mk t.block)
    have hpart : ∀ v ∈ part, v.1 = t.block := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      rfl
    refine ⟨part ++ ws, ?_, ?_, ?_, ?_⟩
    · rw [hr.1]
      exact step_arc hOK hp
    · refine List.nodup_append.mpr ⟨?_, hw, ?_⟩
      · exact List.Pairwise.map (Prod.mk t.block)
          (fun _ _ hne he => hne (congrArg Prod.snd he)) hNo
      · intro a ha b hb hab
        apply hn.1
        rw [← hpart a ha, hab]
        exact hm b hb
    · simp [part, arc, arcTail, hl, hd, Nat.add_assoc, Nat.add_comm]
    · intro v hv
      rw [List.map_cons, List.mem_cons]
      rcases List.mem_append.mp hv with h | h
      · exact Or.inl (hpart v h)
      · exact Or.inr (hm v h)

/-- The lifted path of a closed route visits distinct vertices, except for
the final return to its starting site. -/
theorem lift_cycle {B : Type} {f : Site B → Site B} {x : Site B} {ts : List (Turn B)}
    {n : Nat} (hr : Route f x ts x) (hn : (ts.map Turn.block).Nodup)
    (hs : Sums 5 (ts.map Turn.d) n) (h3 : 3 ≤ n) : HasCycle (Adj f) n := by
  obtain ⟨vs, hp, hv, hlen, _⟩ := lift_route hr hn hs
  exact ⟨h3, x, vs, hp, hv, hlen⟩

/-- A loop of the contracted graph is a chord of a pentagon and
closes a four-cycle using the longer internal arc. -/
theorem loop_cycle {b : B} {i j : Port}
    (h : f (b,i) = (b,j)) (hne : i ≠ j) (hnr : ¬ Near i j) :
    HasCycle (Adj f) 4 := by
  let t : Turn B := ⟨b, j, i, Ne.symm hne⟩
  have hji : ¬ Near j i := fun hij => hnr (Or.symm hij)
  have hd : t.d = 2 := by simp [t, Turn.d, dist, hji]
  refine lift_cycle (ts := [t]) (x := (b,j)) ?_ ?_ ?_ (by decide)
  · exact ⟨rfl, h⟩
  · simp
  · exact ⟨0, rfl, Or.inr (by rw [hd])⟩

end EG
