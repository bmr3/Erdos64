import PackingBridge
namespace EG

namespace Host

variable {V B : Type} {G : SimpleGraph V}
    (base : B → V) (p : ∀ b : B, G.Walk (base b) (base b))

/-- A vertex on the indicated walk has a neighbor outside all the walks. -/
def Escapes (a : B) (v : V) : Prop :=
  v ∈ (p a).support ∧ ∃ w, G.Adj v w ∧ ∀ b, w ∉ (p b).support

/-- At most one vertex of each walk has a neighbor outside the packing. -/
def Thin : Prop :=
  ∀ a v w, Escapes base p a v → Escapes base p a w → v = w

/-- Adjacency in the quotient on the walks, ignoring uncovered vertices. -/
def Link (a b : B) : Prop :=
  a ≠ b ∧ ∃ v ∈ (p a).support, ∃ w ∈ (p b).support, G.Adj v w

end Host
end EG
