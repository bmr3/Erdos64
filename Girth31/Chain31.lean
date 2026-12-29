import Radius31
import CollisionReal31
import Endgame31
import OrbitBounds31

/-! Assemble the graph argument. In the absence of nonzero root probes
the original universal quadratic test is vacuous. -/
namespace Girth31
open StageZero Comparison31 Classical
set_option maxHeartbeats 1200000
variable {V : Type} {xs : List V} {E : V → V → Prop}

theorem graph_seed (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 28) (n30 : ¬ Cycle E 30)
    (absent : ∀ e : ℕ, 2 ≤ e → 2^e ≤ 2048 → ¬ Cycle E (2^e)) :
    Seed (Path.simpleRadius F xs all) := by
  letI : Fintype V := ⟨xs.toFinset, fun v => List.mem_toFinset.mpr (all v)⟩
  intro k lo hi
  have dp : 0 < Check64.D := by decide
  apply Path.simpleRadius_le F nd all lo dp
  by_cases h : Nonempty (Scalar.Test F)
  · letI := h
    have n32 : ¬ Cycle E 32 := absent 5 (by decide) (by decide)
    have bound := roots F nd all g n30 n32 (by
      intro j hj hu hjp
      have he : 2 ≤ j.log2 := by
        by_contra! q
        have := (Nat.log2_lt (show j ≠ 0 by omega)).mp q
        omega
      have miss : ¬ Cycle E j := by
        have q := absent _ he (hjp.ge.trans hu)
        rwa [← hjp] at q
      exact Collision.realBound F nd all g hj miss (fun i _ => radius_iff F nd all i)
        (rad_nonneg F nd all))
    rw [radius_iff F nd all k _ _ dp, mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast dp : (0:ℝ) < Check64.D)).mp
      ((of_rootBounds bound).2 k lo hi)
  · rw [Scalar.quotient_test F nd all]
    exact fun s => False.elim (h ⟨s⟩)

theorem robust (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) : Robust xs (cap xs.length) := by
  intro E sym ir high n30 small
  have bits := minBits (E:=E) nd all hn (fun {_ _} => sym) ir high small
  have lo := cap_ge xs.length
  let F := Frame.ofList (E:=E) xs all (fun {_ _} => sym) ir
  by_contra no
  have missing : ∀ e : ℕ, 2 ≤ e → 2^e ≤ cap xs.length → ¬ Cycle E (2^e) :=
    fun e he hq cy => no ⟨e,he,hq,cy⟩
  have seed := graph_seed F nd all high n30 (fun e he hu => missing e he (by omega))
  obtain ⟨e,he,hq⟩ := cap_power xs.length
  obtain ⟨n,hnq⟩ : ∃ n, cap xs.length = 2*n := by
    cases e with
    | zero => omega
    | succ e => exact ⟨2^e, by rw [hq,pow_succ']⟩
  have endpt := reach F nd all (n:=n)
    (fun j hj le => missing j hj (by omega))
    (by rw [←hnq,hq]; exact missing _ he hq.ge) (by omega) seed
  exact Nat.not_lt_of_le small (endpoint_deficit F nd all hn (by omega) endpt)

end Girth31
#print axioms Girth31.robust
