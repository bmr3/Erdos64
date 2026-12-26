import Net

namespace EG.Q.Net
variable {B : Type} (g : Net B)

/-- Choose labels on directed edges. The absence of parallel edges forces
the two labels chosen for opposite orientations to correspond under f. -/
theorem exists_net {f : Site B → Site B} (inv : ∀ x, f (f x) = x)
    (bad : Pack.Avoids f) (fresh : Pack.Fresh f) (thin : Pack.Thin f) :
    ∃ g : Net B, g.f = f := by
  have choices : ∀ a b : B, ∃ i : Port, Pack.Link f a b → (f (a,i)).1 = b := by
    intro a b
    by_cases e : Pack.Link f a b
    · obtain ⟨_,i,j,h⟩ := e
      exact ⟨i,fun _ => congrArg Prod.fst h⟩
    · exact ⟨0,fun he => False.elim (e he)⟩
  let l (a b : B) := Classical.choose (choices a b)
  have label (a b : B) : Pack.Link f a b → (f (a,l a b)).1 = b :=
    Classical.choose_spec (choices a b)
  refine ⟨⟨f,inv,bad,fresh,thin,l,?_⟩,rfl⟩
  intro a b ab
  have hab := label a b ab
  have hba := label b a (Pack.link_flip inv ab)
  have rev : (f (b,(f (a,l a b)).2)).1 = a := by
    have eq : (b,(f (a,l a b)).2) = f (a,l a b) := Prod.ext hab.symm rfl
    rw [eq,inv]
  refine Prod.ext hab ?_
  change (f (a,l a b)).2 = l b a
  apply Classical.byContradiction
  intro ne
  have nloop : b ≠ (f (b,(f (a,l a b)).2)).1 := rev.symm ▸ ab.1.symm
  exact exclude_parallel inv bad ne nloop (rev.trans hba.symm)

private theorem matched (x : B) {i : Port} (hi : g.f (x,i) ≠ (x,i)) :
    ∃ a, g.E x a ∧ g.l x a = i := by
  have ne := Pack.live g.fresh g.bad hi
  have e := Pack.linked ne
  refine ⟨_,e,?_⟩
  apply Classical.byContradiction
  intro h
  exact exclude_parallel g.inv g.bad (Ne.symm h) ne (congrArg Prod.fst (g.lab _ _ e)).symm

private theorem one_live (x : B) {i j : Port} (h : i ≠ j) :
    g.f (x,i) ≠ (x,i) ∨ g.f (x,j) ≠ (x,j) := by
  by_cases hi : g.f (x,i) = (x,i)
  · exact .inr fun hj => h (g.thin x i j hi hj)
  · exact .inl hi

theorem first (x : B) : ∃ p, g.E x p := by
  rcases g.one_live x (by decide : (0 : Port) ≠ 1) with h|h <;>
    obtain ⟨p,e,_⟩ := g.matched x h <;> exact ⟨p,e⟩

structure Pick (p x a : B) (d : Nat) : Prop where
  edge : g.E x a
  back : a ≠ p
  turn : g.d p x a = d

private theorem available : ∀ p : Port, ∀ d : Nat, d = 1 ∨ d = 2 →
    ∃ i j : Port, i ≠ j ∧ i ≠ p ∧ j ≠ p ∧ dist p i = d ∧ dist p j = d := by
  intro p d hd
  rcases hd with rfl | rfl <;> revert p <;> decide +kernel

private theorem pick_port {p x : B} {i : Port} {d : Nat} (hi : g.f (x,i) ≠ (x,i))
    (ip : i ≠ g.l x p) (hd : dist (g.l x p) i = d) :
    ∃ a, g.Pick p x a d ∧ g.l x a = i := by
  obtain ⟨a,e,eq⟩ := g.matched x hi
  refine ⟨a,⟨e,fun h => ip (eq.symm.trans (congrArg (g.l x) h)),?_⟩,eq⟩
  rwa [Net.d,eq]

theorem choose_step {p x : B} (xp : g.E x p) (d : Nat) (hd : d=1 ∨ d=2) :
    ∃ a, g.Pick p x a d := by
  have choices := available (g.f (p,g.l p x)).2 d hd
  rw [g.lab p x (g.flip xp)] at choices
  obtain ⟨i,j,ij,ip,jp,di,dj⟩ := choices
  rcases g.one_live x ij with h|h
  · obtain ⟨a,pick,_⟩ := g.pick_port h ip di
    exact ⟨a,pick⟩
  · obtain ⟨a,pick,_⟩ := g.pick_port h jp dj
    exact ⟨a,pick⟩

private theorem outer_ports : ∀ p q : Port, dist p q = 1 →
    ∃ i j : Port, i ≠ j ∧ i ≠ p ∧ i ≠ q ∧ j ≠ q ∧ j ≠ p ∧
      dist p i = 1 ∧ dist q j = 1 := by decide +kernel

/-- At least one end of the triangle edge inside the block has a
matched neighbor outside that edge. -/
theorem other_side {a b c : B} (t : g.Tri a b c) :
    (∃ w, g.Pick b c w 1 ∧ w ≠ a) ∨ (∃ w, g.Pick a c w 1 ∧ w ≠ b) := by
  obtain ⟨i,j,ij,ib,ia,ja,jb,di,dj⟩ := outer_ports (g.l c b) (g.l c a) t.dc
  rcases g.one_live c ij with h|h
  · obtain ⟨w,pick,eq⟩ := g.pick_port h ib di
    exact .inl ⟨w,pick,fun hw => ia (eq.symm.trans (congrArg (g.l c) hw))⟩
  · obtain ⟨w,pick,eq⟩ := g.pick_port h ja dj
    exact .inr ⟨w,pick,fun hw => jb (eq.symm.trans (congrArg (g.l c) hw))⟩

end EG.Q.Net
