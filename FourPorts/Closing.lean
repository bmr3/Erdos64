import Line

/-!
# Lifting a simple polygon of the quotient

The port labels on consecutive links specify each turn of a route.
The final turn at the last block exits to the initial block.
-/

namespace EG.Q.Net
variable {B : Type} (g : Net B)

private theorem open_route {a b y x : B} {us : List B}
    (ab : g.E a b) (yx : g.E y x)
    (hc : g.chain b (us ++ [y])) (hn : (a :: b :: (us ++ [y])).Nodup)
    (hx : x ∉ b :: us) :
    ∃ ts : List (Turn B), Route g.f (b,g.l b a) ts (x,g.l x y) ∧
      ts.map Turn.block = b :: (us ++ [y]) ∧
      ts.map Turn.d = g.bends a b (us ++ [y]) ++
        [g.d ((b :: us).getLast (by simp)) y x] := by
  induction us generalizing a b with
  | nil =>
    have by' : g.E b y := hc.1
    have ay : a ≠ y := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    have bx : b ≠ x := fun h => hx (by simp [h])
    let t : Turn B := ⟨b,g.l b a,g.l b y,g.inj (g.flip ab) by' ay⟩
    let u : Turn B := ⟨y,g.l y b,g.l y x,g.inj (g.flip by') yx bx⟩
    exact ⟨[t,u], ⟨rfl, g.lab b y by', g.lab y x yx⟩, rfl, rfl⟩
  | cons c cs ih =>
    have bc : g.E b c := hc.1
    have ac : a ≠ c := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    let t : Turn B := ⟨b,g.l b a,g.l b c,g.inj (g.flip ab) bc ac⟩
    obtain ⟨ts,hr,hb,hd⟩ := ih bc hc.2 (List.nodup_cons.mp hn).2
      (fun hm => hx (List.mem_cons_of_mem b hm))
    refine ⟨t :: ts, ⟨rfl, ?_⟩, ?_, ?_⟩
    · change Route g.f (g.f (b,g.l b c)) ts (x,g.l x y)
      rwa [g.lab b c bc]
    · rw [List.map_cons, hb]
      rfl
    · rw [List.map_cons, hd, List.getLast_cons_cons]
      rfl

/-- Closing a simple chain with at least one interior vertex cannot
give a turn word that would lift to a dyadic cycle. -/
theorem closed_bad {x y : B} {us : List B}
    (xy : g.E x y) (hc : g.chain x (us ++ [y]))
    (hn : (x :: (us ++ [y])).Nodup) (hne : us ≠ []) :
    ¬ Good 5 (g.bends y x (us ++ [y]) ++ [g.d ((x::us).getLast (by simp)) y x]) := by
  cases us with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    have xb : g.E x b := hc.1
    have yb : y ≠ b := by
      have hh : b ∉ bs ++ [y] := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
      exact fun e => hh (by simp [e])
    have hx : x ∉ b :: bs := by
      intro h
      exact (List.nodup_cons.mp hn).1 (List.mem_append_left [y] h)
    let t : Turn B := ⟨x,g.l x y,g.l x b,g.inj xy xb yb⟩
    obtain ⟨ts,hr,hb,hd⟩ := g.open_route xb (g.flip xy) hc.2 hn hx
    have loop : Route g.f (x,g.l x y) (t::ts) (x,g.l x y) := by
      refine ⟨rfl, ?_⟩
      change Route g.f (g.f (x,g.l x b)) ts (x,g.l x y)
      rwa [g.lab x b xb]
    have nd : ((t :: ts).map Turn.block).Nodup := by
      rw [List.map_cons, hb]
      exact hn
    rintro ⟨n,hs,hpow⟩
    apply g.bad
    refine ⟨n, lift_cycle loop nd ?_ ?_, hpow⟩
    · rw [List.map_cons, hd]
      rw [List.getLast_cons_cons] at hs
      exact hs
    · obtain ⟨k, hk, rfl⟩ := hpow
      exact Nat.le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_right (by decide) hk)

end EG.Q.Net
