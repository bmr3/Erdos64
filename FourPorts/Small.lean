import Lift
import PentArith

namespace EG

variable {B : Type} {f : Site B → Site B}

/-- Adjacency after contracting each pentagon to a block. -/
def Edge (f : Site B → Site B) (a b : B) : Prop :=
  ∃ i j : Port, f (a,i) = (b,j)

/-- A route satisfying the turn-count criterion gives an actual dyadic
cycle in the original graph. -/
theorem cycle_of_good_route {x : Site B} {ts : List (Turn B)}
    (hr : Route f x ts x) (hn : (ts.map Turn.block).Nodup)
    (hcase : ts.length = 2 ∨ ts.length = 4 ∨
      (6 ≤ ts.length ∧ (ts.length-1)/4 ≤ (ts.map Turn.d).count 2 ∧
        (ts.map Turn.d).count 2 ≤ (ts.length+2)/4+1)) :
    ∃ n, HasCycle (Adj f) n ∧ Dyadic n := by
  have hd : ∀ d ∈ ts.map Turn.d, d = 1 ∨ d = 2 := by
    intro d h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    unfold Turn.d dist
    split <;> simp
  obtain ⟨n, hsum, hpow⟩ := pent_good (ts.map Turn.d) hd (by simpa only [List.length_map] using hcase)
  refine ⟨n, lift_cycle hr hn hsum ?_, hpow⟩
  obtain ⟨k, hk, rfl⟩ := hpow
  exact Nat.le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_right (by decide) hk)

private theorem ports_ne (inv : ∀ x, f (f x) = x) {a b c : B}
    {i j k l : Port} (h : f (a,i) = (b,j)) (h' : f (b,k) = (c,l))
    (hne : a ≠ c) : j ≠ k := by
  intro he
  subst k
  have rev := inv (a,i)
  rw [h, h'] at rev
  exact hne (Prod.mk.inj rev.symm).1

/-- A quotient square uses two distinct ports at each of its four blocks. -/
theorem exclude_four (inv : ∀ x, f (f x) = x)
    (bad : ¬ ∃ n, HasCycle (Adj f) n ∧ Dyadic n)
    {a b c d : B} (hn : [a,b,c,d].Nodup)
    (e₁ : Edge f a b) (e₂ : Edge f b c) (e₃ : Edge f c d) (e₄ : Edge f d a) :
    False := by
  obtain ⟨a₂, b₁, h₁⟩ := e₁
  obtain ⟨b₂, c₁, h₂⟩ := e₂
  obtain ⟨c₂, d₁, h₃⟩ := e₃
  obtain ⟨d₂, a₁, h₄⟩ := e₄
  have ac : a ≠ c := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
  have bd : b ≠ d := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h])
  let ta : Turn B := ⟨a, a₁, a₂, ports_ne inv h₄ h₁ bd.symm⟩
  let tb : Turn B := ⟨b, b₁, b₂, ports_ne inv h₁ h₂ ac⟩
  let tc : Turn B := ⟨c, c₁, c₂, ports_ne inv h₂ h₃ bd⟩
  let td : Turn B := ⟨d, d₁, d₂, ports_ne inv h₃ h₄ ac.symm⟩
  apply bad
  exact cycle_of_good_route (x := (a,a₁)) (ts := [ta,tb,tc,td])
    ⟨rfl, h₁, h₂, h₃, h₄⟩ hn (Or.inr (Or.inl rfl))

/-- Distinct outgoing ports of the same block cannot lead to the same
other block in a counterexample. -/
theorem exclude_parallel (inv : ∀ x, f (f x) = x)
    (bad : ¬ ∃ n, HasCycle (Adj f) n ∧ Dyadic n) {b : B}
    {i j : Port} (ne : i ≠ j) (nl : b ≠ (f (b,i)).1) :
    (f (b,i)).1 ≠ (f (b,j)).1 := by
  intro he
  let c := (f (b,i)).1
  let p := (f (b,i)).2
  let q := (f (b,j)).2
  have hpq : p ≠ q := by
    intro hh
    have eq : f (b,i) = f (b,j) := Prod.ext he hh
    have same := congrArg f eq
    rw [inv, inv] at same
    exact ne (Prod.mk.inj same).2
  have rev : f (c,q) = (b,j) := by
    have hq : (c,q) = f (b,j) := Prod.ext he rfl
    rw [hq, inv]
  let tb : Turn B := ⟨b, j, i, ne.symm⟩
  let tc : Turn B := ⟨c, p, q, hpq⟩
  apply bad
  refine cycle_of_good_route (x := (b,j)) (ts := [tb,tc]) ⟨rfl, rfl, rev⟩ ?_ (Or.inl rfl)
  change [b,c].Nodup
  simpa using nl

end EG
