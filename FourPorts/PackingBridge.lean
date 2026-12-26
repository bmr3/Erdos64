import Bridge

/-!
# A partial pentagon packing and its external matching

A fixed point denotes a port whose third edge leaves the packing. Removal
of the corresponding artificial loops preserves all simple cycles.
-/

namespace EG

private theorem remove_loops_steps {U : Type} {r : U → U → Prop} {x y : U} {vs : List U}
    (hs : Steps r x vs y) (hn : vs.Nodup)
    (hend : y ∉ vs ∨ (x = y ∧ 2 ≤ vs.length)) :
    Steps (fun a b => r a b ∧ a ≠ b) x vs y := by
  induction vs generalizing x with
  | nil =>
    simpa only [Steps] using hs
  | cons v vs ih =>
    simp only [Steps] at hs
    obtain ⟨rfl,z,hvz,hzy⟩ := hs
    obtain ⟨hout,ht⟩ := List.nodup_cons.mp hn
    have hy : y ∉ vs := by
      rcases hend with h | ⟨rfl,_⟩
      · exact fun h' => h (List.mem_cons_of_mem _ h')
      · exact hout
    have hne : x ≠ z := by
      intro h
      subst z
      cases vs with
      | nil =>
        simp only [Steps] at hzy
        rcases hend with hn' | ⟨_, hlen⟩
        · exact hn' (by simp [hzy])
        · simp at hlen
      | cons a as =>
        simp only [Steps] at hzy
        exact hout (List.mem_cons.mpr (.inl hzy.1))
    simp only [Steps]
    exact ⟨trivial, z, ⟨hvz,hne⟩, ih hzy ht (.inl hy)⟩

/-- A simple cycle of length at least three does not use any self-loop. -/
theorem HasCycle.remove_loops {U : Type} {r : U → U → Prop} {n : Nat} (h : HasCycle r n) :
    HasCycle (fun a b => r a b ∧ a ≠ b) n := by
  obtain ⟨h3,x,vs,hs,hn,hlen⟩ := h
  exact ⟨h3,x,vs,remove_loops_steps hs hn (.inr ⟨rfl, by omega⟩),hn,hlen⟩

/-- Transport even when the source relation has artificial loops. -/
theorem toSimpleCycle' {U V : Type} {r : U → U → Prop} {G : SimpleGraph V} {n : Nat}
    (e : U → V) (hinj : Function.Injective e)
    (hadj : ∀ x y, r x y → x ≠ y → G.Adj (e x) (e y))
    (hc : HasCycle r n) : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n :=
  toSimpleCycle e hinj (fun x y h => hadj x y h.1 h.2) hc.remove_loops

namespace PartialFive

private theorem third_neighbor {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (v a b : V)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃! w, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  classical
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]
  have hlt : ({a,b} : Finset V).card < (G.neighborFinset v).card := by
    rw [hcard]
    simp [hab]
  obtain ⟨w, hw, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
  have heq : G.neighborFinset v = {w,a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro u h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hw
      · exact (G.mem_neighborFinset v _).mpr ha
      · exact (G.mem_neighborFinset v _).mpr hb
    · rw [hcard]
      simp [hout.1, hout.2, hab]
  refine ⟨w, ⟨(G.mem_neighborFinset v w).mp hw, hout⟩, ?_⟩
  rintro y ⟨hy, hya, hyb⟩
  have hm := (G.mem_neighborFinset v y).mpr hy
  simpa [heq, hya, hyb] using hm

private theorem near_pair :
    ∀ i : Port, ∃ j k : Port, j ≠ k ∧ ∀ t : Port, Near i t ↔ t = j ∨ t = k := by
  decide

private theorem succ_on_pentagon {V : Type} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hl : p.length = 5) (i j : Port) (hs : (i.val + 1) % 5 = j.val) :
    G.Adj (p.getVert i.val) (p.getVert j.val) := by
  have h := p.adj_getVert_succ (i := i.val) (by omega)
  have step : p.getVert j.val = p.getVert (i.val + 1) := by
    by_cases hd : i.val + 1 < 5
    · rw [← hs, Nat.mod_eq_of_lt hd]
    · have hi : i.val + 1 = p.length := by omega
      have hj : j.val = 0 := by omega
      rw [hj, hi, p.getVert_length, p.getVert_zero]
  rwa [step]

variable {B V : Type} {G : SimpleGraph V}

private def Other (G : SimpleGraph V) (e : Site B → V) (x : Site B) (w : V) : Prop :=
  G.Adj (e x) w ∧ ∀ y, x.1 = y.1 → Near x.2 y.2 → e y ≠ w

private theorem other_unique [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (e : Site B → V) (hinj : Function.Injective e)
    (hp : ∀ (a : B) (i j : Port), Near i j → G.Adj (e (a,i)) (e (a,j)))
    (x : Site B) : ∃! w, Other G e x w := by
  obtain ⟨a,i⟩ := x
  obtain ⟨j,k,hjk,hnear⟩ := near_pair i
  obtain ⟨w,hw,huni⟩ := third_neighbor hreg (e (a,i)) (e (a,j)) (e (a,k))
    (hp a i j ((hnear j).mpr (.inl rfl)))
    (hp a i k ((hnear k).mpr (.inr rfl)))
    (by intro h; exact hjk (congrArg Prod.snd (hinj h)))
  refine ⟨w,⟨hw.1,?_⟩,?_⟩
  · rintro ⟨b,t⟩ he ht
    change a = b at he
    subst b
    rcases (hnear t).mp ht with rfl|rfl
    · exact hw.2.1.symm
    · exact hw.2.2.symm
  · rintro y ⟨hy,hne⟩
    exact huni y ⟨hy,(hne (a,j) rfl ((hnear j).mpr (.inl rfl))).symm,
      (hne (a,k) rfl ((hnear k).mpr (.inr rfl))).symm⟩

private theorem involution [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (e : Site B → V) (hinj : Function.Injective e)
    (hp : ∀ (a : B) (i j : Port), Near i j → G.Adj (e (a,i)) (e (a,j))) :
    ∃ f : Site B → Site B, (∀ x, f (f x) = x) ∧
      (∀ x, ¬ (x.1 = (f x).1 ∧ Near x.2 (f x).2)) ∧
      (∀ x y, Adj f x y → x ≠ y → G.Adj (e x) (e y)) ∧
      (∀ x, f x = x → ∃ w, G.Adj (e x) w ∧ ∀ y, e y ≠ w) := by
  classical
  have hu := other_unique hreg e hinj hp
  let f : Site B → Site B := fun x =>
    if h : ∃ y, Other G e x (e y) then Classical.choose h else x
  have hf : ∀ x y, Other G e x (e y) → f x = y := by
    intro x y h
    have hex : ∃ y, Other G e x (e y) := ⟨y,h⟩
    dsimp only [f]
    rw [dif_pos hex]
    exact hinj ((hu x).unique (Classical.choose_spec hex) h)
  have hg : ∀ x, f x ≠ x → Other G e x (e (f x)) := by
    intro x h
    by_cases hex : ∃ y, Other G e x (e y)
    · dsimp only [f]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    · exact (h (dif_neg hex)).elim
  have fresh : ∀ x, ¬ (x.1 = (f x).1 ∧ Near x.2 (f x).2) := by
    intro x
    by_cases h : f x = x
    · rw [h]
      have hno : ∀ i : Port, ¬ Near i i := by decide
      exact fun ha => hno _ ha.2
    · exact fun ha => (hg x h).2 (f x) ha.1 ha.2 rfl
  refine ⟨f,?_,fresh,?_,?_⟩
  · intro x
    by_cases h : f x = x
    · rw [h,h]
    · apply hf
      refine ⟨(hg x h).1.symm,?_⟩
      intro y he hn hy
      have hxy := hinj hy
      subst y
      exact fresh x ⟨he.symm,Or.symm hn⟩
  · intro x y h hn
    rcases h with ⟨he,hnear⟩|he
    · obtain ⟨a,i⟩ := x
      obtain ⟨b,j⟩ := y
      change a = b at he
      subst b
      exact hp a i j hnear
    · subst y
      exact (hg x hn.symm).1
  · intro x hx
    obtain ⟨w,hw,_⟩ := hu x
    refine ⟨w, hw.1, ?_⟩
    intro y hy
    have hy' : f x = y := hf x y (hy.symm ▸ hw)
    apply hw.1.ne
    rw [← hy,← hy',hx]

end PartialFive

/-- Every disjoint packing of simple pentagons in a cubic graph carries a
partial matching. Its unmatched ports have neighbors outside the packing. -/
theorem matching_of_packing {V B : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3)
    (base : B → V) (p : ∀ b : B, G.Walk (base b) (base b))
    (hc : ∀ b, (p b).IsCycle) (hl : ∀ b, (p b).length = 5)
    (hdisj : ∀ (a b : B) (v : V), v ∈ (p a).support → v ∈ (p b).support → a = b) :
    ∃ e : Site B → V, Function.Injective e ∧
      (∀ (a : B) (i : Port), e (a,i) = (p a).getVert i.val) ∧
      ∃ f : Site B → Site B, (∀ x, f (f x) = x) ∧
        (∀ x, ¬ (x.1 = (f x).1 ∧ Near x.2 (f x).2)) ∧
        (∀ x y, Adj f x y → x ≠ y → G.Adj (e x) (e y)) ∧
        (∀ x, f x = x → ∃ w, G.Adj (e x) w ∧ ∀ b, w ∉ (p b).support) := by
  let E : Site B → V := fun x => (p x.1).getVert x.2.val
  have hi : Function.Injective E := by
    rintro ⟨a,i⟩ ⟨b,j⟩ heq
    change (p a).getVert i.val = (p b).getVert j.val at heq
    have hb : a = b := hdisj a b ((p a).getVert i.val)
      ((p a).getVert_mem_support _) (heq.symm ▸ (p b).getVert_mem_support j.val)
    subst b
    have hh : i.val = j.val := by
      apply (hc a).getVert_injOn' _ _ heq
      · change i.val ≤ (p a).length - 1
        rw [hl a]
        omega
      · change j.val ≤ (p a).length - 1
        rw [hl a]
        omega
    rw [Fin.ext hh]
  have hp : ∀ (a : B) (i j : Port), Near i j → G.Adj (E (a,i)) (E (a,j)) := by
    rintro a i j (h|h)
    · exact PartialFive.succ_on_pentagon (p a) (hl a) i j h
    · exact (PartialFive.succ_on_pentagon (p a) (hl a) j i h).symm
  obtain ⟨f,hf,hfresh,hadj,hout⟩ := PartialFive.involution hreg E hi hp
  refine ⟨E,hi,fun _ _ => rfl,f,hf,hfresh,hadj,?_⟩
  intro x hx
  obtain ⟨w,hw,hne⟩ := hout x hx
  refine ⟨w,hw,?_⟩
  intro a ha
  obtain ⟨k, heq, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
  rcases Nat.eq_or_lt_of_le hk with h | h
  · apply hne (a,0)
    change (p a).getVert 0 = w
    rw [h, (p a).getVert_length] at heq
    rwa [(p a).getVert_zero]
  · exact hne (a, ⟨k,by rwa [hl a] at h⟩) heq

end EG
