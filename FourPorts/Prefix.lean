import Line
namespace EG.Q.Net
variable {B : Type} (g : Net B) {a b c d' e : B}

theorem tri_rot (h : g.Tri a b c) : g.Tri b c a :=
  ⟨by have := h.nd; simp at *; grind,h.bc,h.ca,h.ab,h.db,h.dc,h.da⟩

theorem tri_rev (h : g.Tri a b c) : g.Tri a c b :=
  ⟨by have := h.nd; simp at *; grind,g.flip h.ca,g.flip h.bc,g.flip h.ab,
    (g.sym _ _ _).trans h.da,(g.sym _ _ _).trans h.dc,(g.sym _ _ _).trans h.db⟩

theorem five_rot (h : g.Five a b c d' e) : g.Five b c d' e a :=
  ⟨by have := h.nd; simp at *; grind,h.bc,h.cd,h.de,h.ea,h.ab,by have := h.total; omega⟩

theorem five_rev (h : g.Five a b c d' e) : g.Five a e d' c b := by
  refine ⟨by have := h.nd; simp at *; grind,g.flip h.ea,g.flip h.de,g.flip h.cd,
    g.flip h.bc,g.flip h.ab,?_⟩
  rw [g.sym b a e, g.sym a e d', g.sym e d' c, g.sym d' c b, g.sym c b a]
  have := h.total
  omega

theorem five_near (h : g.Five a b c d' e) (far : g.d e a b = 2) :
    g.d a b c = 1 ∧ g.d b c d' = 1 ∧ g.d c d' e = 1 ∧ g.d d' e a = 1 := by
  have := h.total
  have := g.range a b c
  have := g.range b c d'
  have := g.range c d' e
  have := g.range d' e a
  omega

theorem bend_letters (a b : B) (ts : List B) :
    ∀ i ∈ g.bends a b ts, i = 1 ∨ i = 2 := by
  induction ts generalizing a b with
  | nil => simp [bends]
  | cons c cs ih =>
    intro i hi
    rw [bends,List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact g.range _ _ _
    · exact ih _ _ _ hi

theorem bend_length (a b : B) (ts : List B) : (g.bends a b ts).length = ts.length := by
  induction ts generalizing a b with
  | nil => rfl
  | cons c cs ih => simp [bends,ih]

theorem bend_prefix (a b : B) (xs ys : List B) :
    ∃ ds, g.bends a b (xs ++ ys) = g.bends a b xs ++ ds := by
  induction xs generalizing a b with
  | nil => exact ⟨_,rfl⟩
  | cons c cs ih =>
    obtain ⟨ds,h⟩ := ih b c
    exact ⟨ds,by simp only [List.cons_append,bends,h]⟩

theorem chain_prefix {a : B} {xs ys : List B} (h : g.chain a (xs ++ ys)) :
    g.chain a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    rw [List.cons_append,chain] at h
    exact ⟨h.1,ih h.2⟩

theorem line_first {x p : B} {r : Nat} {ts : List B} (h : g.Line r x p ts) : g.E x p := by
  have h' := h.links
  rw [chain] at h'
  exact h'.1

theorem root_near {x p u v : B} {ts : List B} (h : g.Line 2 x p (u::v::ts)) :
    g.d p u v = 1 := by
  have h1 := h.sched.2 [g.d x p u,g.d p u v] (g.bends u v ts) rfl
  have hi := g.range p u v
  rcases hi with hi|hi
  · exact hi
  simp only [hi,List.count_cons,List.length_cons,List.length_nil,List.count_nil,
    BEq.rfl,↓reduceIte] at h1
  omega

end EG.Q.Net
