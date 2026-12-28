import Base
/-! Scalar identities after clearing a common denominator on any finite range.
E i denotes squared norm of the filtered vector. F i is the moment at 2*i.
The inequality relating these quantities is an explicit premise. -/
namespace Shift64

def gap (E F : Nat → Int) (i : Nat) : Int := 4 * E i - 2 * F i + F (i-1)

theorem localStep (E F : Nat → Int) (i : Nat)
    (p : 8 * E (i+1) ≤ 4 * E i + 4 * F (i+1) - 4 * F i + F (i-1)) :
    2 * gap E F (i+1) ≤ gap E F i := by
  simp only [gap, Nat.add_sub_cancel]
  omega

theorem telescope (E F : Nat → Int) (n : Nat) (hn : 2 ≤ n)
    (p : ∀ i : Nat, 2 ≤ i → i < n →
      8 * E (i+1) ≤ 4 * E i + 4 * F (i+1) - 4 * F i + F (i-1)) :
    (2:Int)^(n-2) * gap E F n ≤ gap E F 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have t := Int.mul_le_mul_of_nonneg_left (localStep E F n (p n h (by omega)))
        (show (0:Int) ≤ 2^(n-2) from Int.pow_nonneg (by decide))
      rw [←Int.mul_assoc,←Int.pow_succ,show (n-2).succ=n+1-2 by omega] at t
      exact Int.le_trans t (ih h (fun i a b => p i a (by omega)))
    · rw [show n+1=2 by omega]
      simp

theorem moments (E F : Nat → Int) (m n : Nat) (hm : 2 ≤ m) (hn : m ≤ n)
    (nonneg : ∀ i, m < i → i ≤ n → 0 ≤ E i)
    (p : ∀ i : Nat, 2 ≤ i → i < n →
      8 * E (i+1) ≤ 4 * E i + 4 * F (i+1) - 4 * F i + F (i-1)) :
    2^m * F m ≤ 2^n * F n + ((n-m:Nat) : Int) * (2 * gap E F 2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m ≤ n
    · have old := ih h (fun i a b => nonneg i a (by omega)) (fun i a b => p i a (by omega))
      have e := nonneg (n+1) (by omega) (by omega)
      have v : F n - 2 * F (n+1) ≤ gap E F (n+1) := by
        simp only [gap, Nat.add_sub_cancel]
        omega
      have t := telescope E F (n+1) (by omega) p
      have u := Int.le_trans (Int.mul_le_mul_of_nonneg_left v
        (show (0:Int) ≤ 2^(n+1-2) from Int.pow_nonneg (by decide))) t
      have w := Int.mul_le_mul_of_nonneg_left u (by decide : (0:Int) ≤ 2)
      rw [←Int.mul_assoc, ←Int.pow_succ',show n+1-2+1=n by omega,Int.mul_sub,
        ←Int.mul_assoc,←Int.pow_succ, Nat.succ_eq_add_one] at w
      rw [show n+1-m=(n-m)+1 by omega,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
    · rw [show n+1=m by omega]
      simp
end Shift64

namespace Walk64
open StageZero StageZero.Path StageZero.Low
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {xs : List V}

/-- A single arbitrary jump. Adapted from Van Outryve and Evin's
Micro.advance. No inherited reserve or tariff is required here. -/
theorem jump (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {t q A B U W m : Nat}
    (short : Short (simpleRadius F xs all) t A B)
    (hc : 0 < m) (hA : 0 < A) (hB : 0 < B) (hab : A ≤ B)
    (hU : 0 < U) (hW : 0 < W)
    (step : A*W ≤ U*B)
    (large : 981*B ≤ 1000*A) (big : 986*W ≤ 1000*U)
    (gain : 4*m*(A*W)^t ≤ (U*B)^t)
    (hp : 0 < t) (ev : t%2=0) (lower : 2*t < q)
    (size : 16*q*q ≤ m) (even : q%2=0) (absent : ¬ Cycle E q) :
    ∀ j, t ≤ j → j < q → (simpleRadius F xs all (j+1)).upper (m*W^j) (U^j) := by
  obtain ⟨N,rfl⟩ : ∃ N, q = 2*N := ⟨q/2,by omega⟩
  obtain ⟨u,rfl⟩ : ∃ u, t = 2*u := ⟨t/2,by omega⟩
  let C := Path.catalog E xs all
  have start := Micro.early C nd all hA hB hab large short
  have cols := Low.propagate C nd all (by omega) (by omega : 2*u < N)
    hA hB hab big hU hW step
    (fun _ _ _ _ rate => placement rfl hW gain size
      (by rw [Nat.mul_comm W]; exact rate)) start short absent
  intro j lo hi
  exact next_band nd all rfl hB hU hW hc gain cols j lo hi

theorem terminalColumns (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {r N A B U W m : Nat}
    (short : Short (simpleRadius F xs all) (2*r) A B)
    (hA : 0 < A) (hB : 0 < B) (hab : A ≤ B)
    (hU : 0 < U) (hW : 0 < W)
    (step : A*W ≤ U*B)
    (large : 981*B ≤ 1000*A) (big : 986*W ≤ 1000*U)
    (gain : 4*m*(A*W)^(2*r) ≤ (U*B)^(2*r))
    (hp : 1 ≤ r) (lower : 2*r < N)
    (size : 16*(2*N)*(2*N) ≤ m) (absent : ¬ Cycle E (2*N)) :
    ColumnBound F xs (legal (Path.catalog E xs all) F (2*r) (N+1)) N
      (B^r*U^r*W^N) (2*A^r*W^r*U^N) := by
  let C := Path.catalog E xs all
  have start := Micro.early C nd all hA hB hab large short
  have cols := Low.propagate C nd all hp lower
    hA hB hab big hU hW step
    (fun _ _ _ _ rate => placement rfl hW gain size
      (by rw [Nat.mul_comm W]; exact rate)) start short absent
  exact cols N (by omega) (by omega)

theorem firstJump (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (short : Short (simpleRadius F xs all) 4096 99240 100000)
    (absent : ¬ Cycle E 65536) :
    ∀ j, 4096 ≤ j → j < 65536 →
      (simpleRadius F xs all (j+1)).upper (2^36*100000^j) (99881^j) :=
  jump F nd all short (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) absent
end Walk64
#print axioms Shift64.moments
#print axioms Walk64.firstJump
