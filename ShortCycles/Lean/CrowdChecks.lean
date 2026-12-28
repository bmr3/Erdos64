import Std

/-! One-pass, integer-only checks of the finite inequalities.
The analytic interpretation is given separately in Congestion/Proof.md. -/
namespace Crowd64
abbrev Table := Nat → Nat
def D : Nat := 2^192
def ceiling (n d : Nat) := (n + d - 1) / d

def total (f : Table) : Nat → Nat
  | 0 => 0
  | i+1 => f i + total f i

def allTest (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => f i && allTest f i

theorem readTest {n : Nat} {f : Nat → Bool} (h : allTest f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allTest,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.1
    · exact ih h.2 _ lt

def collision (r : Table) (k : Nat) : Nat :=
  total (fun q => if 17 ≤ q ∧ q+17 ≤ k then q*r q*r (k-q) else 0) k

def correction (c : Table) (v : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 2*correction c v j + 2*v*c (29-2*j)

def interpolation (c r : Table) (k j : Nat) : Bool :=
  let m := k / 2
  let y := m-j
  let e := if j ≤ 6 then ceiling (D*(m+j-15)) (2^(y-2))
           else ceiling (D*(6*y)) (2^(y-2))
  let g := if j ≤ 6 then ceiling e (2^(2*j)) + ceiling (3*e) (2^19) else ceiling (e*c (2*j)^2) (D*D)
  let b := (if j == 1 then ceiling e 4 else 0) +
    (if j ≤ 6 then ceiling D (2^(19+y+2*j-15)) else 0)
  decide (k=2*m ∧ 17 ≤ m ∧ 1 ≤ j ∧ j+2 ≤ m ∧ m+j ≤ 2048 ∧
    b ≤ r k ∧ (r (2*y)+e)*(r (2*(m+j))+g) ≤ (r k-b)^2)

def returnTest (c r tag root : Table) (k : Nat) : Bool :=
  let b := tag k
  if b == 0 then
    if k ≤ 16 then decide (r k = 0)
    else if k ≤ 31 then decide (D ≤ 2^19*r k)
    else decide (k = 32 ∧ D ≤ 2^20*r k)
  else if b == 1 then false
  else if b == 2 then
    decide (64 ≤ k ∧ k ≤ 2048 ∧ k = 2^k.log2 ∧
      D*r (k-2)+2*collision r k ≤ 2*D*r k)
  else if b == 3009 then
    decide (k=62 ∧ 2*D^2 + 2^31*collision r 64 ≤ 2^32*(root 32)^2 ∧
      correction c (root 32) 9 + D*r 44 ≤ 2^9*D*r 62)
  else if 4096 ≤ b then
    let p := b-4096
    let q := k-1-p
    decide (p ≤ 2048 ∧ q ≤ 2048 ∧ p+q+1=k ∧ c p*c q ≤ D*r k)
  else interpolation c r k (b-1000)

def columnTest (c r cut : Table) (i : Nat) : Bool :=
  let l := cut i
  if i == 0 then decide (c 0=D)
  else if l == 0 then decide (0 < c i ∧ c (i-1)^2 + D*r (2*i) ≤ 2*c i^2)
  else
    let delta := if l == 1 then 13 else if l == 2 then 20 else 32
    let x := 2*c i^2*2^l
    let y := c (i-l-1)^2
    decide (0 < c i ∧ 1 ≤ l ∧ l ≤ 8 ∧ l < i ∧ 17 ≤ 2*i ∧ 2*i-17 ≤ 2048 ∧
      y ≤ x ∧ ((l+1)*32+delta)*(D*c (2*i-17)*2^l)^2 ≤ (x-y)^2*2^21)

structure Certificate (c r tag root cut a b : Table) : Prop where
  columns : ∀ i, i < 2049 → columnTest c r cut i = true
  returns : ∀ k, k < 4097 → returnTest c r tag root k = true
  early : ∀ i, i < 4096 → 2500^i*r (i+1) ≤ a i*2481^i
  late : ∀ i, i < 4096 → 20000^i*r (i+1) ≤ b i*19979^i
  first : 80*total (fun i => (i+1)*a i) 4096 ≤ D
  second : 800*total (fun i => (i+1)*b i) 4096 ≤ 7*D
  last : 2000000*total b 4096 ≤ 418*D
end Crowd64
