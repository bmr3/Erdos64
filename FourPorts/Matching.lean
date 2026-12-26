import Small
namespace EG
variable {B : Type}
/-- Finiteness without assuming a specific data structure for blocks. -/
theorem length_bound {as bs : List B}
    (hn : as.Nodup) (hs : ∀ a ∈ as, a ∈ bs) : as.length ≤ bs.length := by
  classical
  induction as generalizing bs with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hn
    have hmem := hs a (by simp)
    have htail : ∀ b ∈ as, b ∈ bs.erase a := by
      intro b hb
      have hne : b ≠ a := fun he => hna (he ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hs b (by simp [hb]))
    have le := ih hnd htail
    rw [List.length_erase_of_mem hmem] at le
    have pos := List.length_pos_of_mem hmem
    simp only [List.length_cons]; omega

end EG
namespace EG.Pack
variable {B : Type} {f : Site B → Site B} {a b c : B}
def Link (f : Site B → Site B) (a b : B) : Prop := a ≠ b ∧ Edge f a b
abbrev Avoids (f : Site B → Site B) := ¬ ∃ n, HasCycle (Adj f) n ∧ Dyadic n
abbrev Fresh (f : Site B → Site B) := ∀ x, ¬ (x.1 = (f x).1 ∧ Near x.2 (f x).2)
theorem link_flip (inv : ∀ x, f (f x) = x) (h : Link f a b) : Link f b a := by
  obtain ⟨hne,i,j,he⟩ := h
  exact ⟨hne.symm,j,i,by rw [←he,inv]⟩

theorem live (fresh : ∀ x, ¬ (x.1 = (f x).1 ∧ Near x.2 (f x).2))
    (bad : ¬ ∃ n, HasCycle (Adj f) n ∧ Dyadic n) {x : Site B} (fix : f x ≠ x) : x.1 ≠ (f x).1 := by
  rintro h
  have he : f (x.1,x.2) = (x.1,(f x).2) := Prod.ext h.symm rfl
  have hn : x.2 ≠ (f x).2 := fun eq => fix (Prod.ext h.symm eq.symm)
  have hd : ¬ Near x.2 (f x).2 := fun hw => fresh x ⟨h,hw⟩
  exact bad ⟨4,loop_cycle he hn hd,2,by decide,rfl⟩

theorem linked {i : Port} (ne : a ≠ (f (a,i)).1) :
    Link f a (f (a,i)).1 := ⟨ne,i,(f (a,i)).2,rfl⟩

end EG.Pack

namespace EG
namespace Pack

variable {B : Type} (f : Site B → Site B)

/-- Each block has at most one unmatched port. -/
def Thin : Prop :=
  ∀ a i j, f (a,i) = (a,i) → f (a,j) = (a,j) → i = j

end Pack
end EG
