import Net

namespace EG.Q.Net
variable {B : Type} (g : Net B)

private def turn {a b c : B} (ab : g.E a b) (bc : g.E b c) (ac : a ≠ c) : Turn B :=
  ⟨b,g.l b a,g.l b c,g.inj (g.flip ab) bc ac⟩

private theorem count_twos (ds : List Nat) (h : ∀ d ∈ ds, d = 1 ∨ d = 2) :
    ds.sum = ds.length + ds.count 2 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have ht := ih (fun e he => h e (List.mem_cons_of_mem d he))
    rcases h d (List.mem_cons_self ..) with rfl | rfl <;>
      simp [ht] <;> omega

private theorem good_route {us : List (Turn B)} {x : Site B}
    (hr : Route g.f x us x) (hn : (us.map Turn.block).Nodup)
    (h : (us.length = 6 ∧ 7 ≤ (us.map Turn.d).sum ∧ (us.map Turn.d).sum ≤ 10) ∨
      us.length = 8) : False := by
  have hd : ∀ d ∈ us.map Turn.d, d = 1 ∨ d = 2 := by
    intro d he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    unfold Turn.d dist
    split <;> simp
  have hs := count_twos _ hd
  have hk : (us.map Turn.d).count 2 ≤ (us.map Turn.d).length := List.count_le_length
  have hm : (us.map Turn.d).length = us.length := List.length_map _
  have hp : Good 5 (us.map Turn.d) := by
    rcases h with h | h
    · apply pent_target _ hd 16 ⟨4,by decide,rfl⟩ <;> omega
    by_cases hz : (us.map Turn.d).count 2 = 0
    · apply pent_target _ hd 16 ⟨4,by decide,rfl⟩ <;> omega
    apply pent_target _ hd 32 ⟨5,by decide,rfl⟩ <;> omega
  obtain ⟨z,hz,hpow⟩ := hp
  apply g.bad
  refine ⟨z,lift_cycle hr hn hz ?_,hpow⟩
  obtain ⟨v,hv,rfl⟩ := hpow
  exact Nat.le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_right (by decide) hv)

private theorem guard6 {a b c d e f : B} (nn : [a,b,c,d,e,f].Nodup)
    (ab : g.E a b) (bc : g.E b c) (cd : g.E c d)
    (de : g.E d e) (ef : g.E e f) (fa : g.E f a)
    (h : 7 ≤ g.d f a b + g.d a b c + g.d b c d + g.d c d e + g.d d e f + g.d e f a ∧
      g.d f a b + g.d a b c + g.d b c d + g.d c d e + g.d d e f + g.d e f a ≤ 10) : False := by
  have ht := nn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
             List.nodup_nil,not_false_eq_true,and_true] at ht
  have na : f ≠ b := by grind
  have nb : a ≠ c := by grind
  have nc : b ≠ d := by grind
  have nd : c ≠ e := by grind
  have ne : d ≠ f := by grind
  have nf : e ≠ a := by grind
  let us := [
    g.turn fa ab na, g.turn ab bc nb, g.turn bc cd nc,
    g.turn cd de nd, g.turn de ef ne, g.turn ef fa nf]
  have hr : Route g.f (a,g.l a f) us (a,g.l a f) :=
    ⟨rfl,g.lab _ _ ab, g.lab _ _ bc, g.lab _ _ cd, g.lab _ _ de,
    g.lab _ _ ef, g.lab _ _ fa⟩
  have hn : (us.map Turn.block).Nodup := nn
  refine g.good_route hr hn (.inl ⟨rfl,?_⟩)
  simpa only [us, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Nat.add_assoc,turn,Turn.d,Net.d] using h

private theorem guard8 {a b c d e f z h : B} (nn : [a,b,c,d,e,f,z,h].Nodup)
    (ab : g.E a b) (bc : g.E b c) (cd : g.E c d)
    (de : g.E d e) (ef : g.E e f) (fg : g.E f z)
    (gh : g.E z h) (ha : g.E h a) : False := by
  have ht := nn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
             List.nodup_nil,not_false_eq_true,and_true] at ht
  have na : h ≠ b := by grind
  have nb : a ≠ c := by grind
  have nc : b ≠ d := by grind
  have nd : c ≠ e := by grind
  have ne : d ≠ f := by grind
  have nf : e ≠ z := by grind
  have ng : f ≠ h := by grind
  have nh : z ≠ a := by grind
  let us := [
    g.turn ha ab na, g.turn ab bc nb, g.turn bc cd nc,
    g.turn cd de nd, g.turn de ef ne, g.turn ef fg nf,
    g.turn fg gh ng, g.turn gh ha nh]
  have hr : Route g.f (a,g.l a h) us (a,g.l a h) :=
    ⟨rfl,g.lab _ _ ab, g.lab _ _ bc, g.lab _ _ cd, g.lab _ _ de,
    g.lab _ _ ef, g.lab _ _ fg, g.lab _ _ gh, g.lab _ _ ha⟩
  have hn : (us.map Turn.block).Nodup := nn
  exact g.good_route hr hn (.inr rfl)

private theorem near_pair {a b c p : B} (ab : g.E a b) (ac : g.E a c) (bc : b ≠ c)
    (db : g.d b a p = 1) (dc : g.d c a p = 1) : g.d b a c = 2 := by
  have hh : ∀ i j k : Port, i ≠ j → dist i k = 1 → dist j k = 1 → dist i j = 2 := by
    decide +kernel
  exact hh _ _ _ (g.inj ab ac bc) db dc

/-- All pentagons have no chords, since each chord creates a square. -/
private theorem induced {a b c d e : B} (s : g.Five a b c d e) :
    (¬ g.E a c) ∧ (¬ g.E a d) ∧ (¬ g.E b d) ∧ (¬ g.E b e) ∧ (¬ g.E c e) := by
  have hn := s.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
             List.nodup_nil,not_false_eq_true,and_true] at hn
  refine ⟨fun h => g.square ?_ h s.cd s.de s.ea,
    fun h => g.square ?_ s.ab s.bc s.cd (g.flip h),
    fun h => g.square ?_ s.ab h s.de s.ea,
    fun h => g.square ?_ s.bc s.cd s.de (g.flip h),
    fun h => g.square ?_ s.ab s.bc h s.ea⟩ <;>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
               List.nodup_nil,not_false_eq_true,and_true] <;> grind

private theorem dbounds (x y z : B) : 1 ≤ g.d x y z ∧ g.d x y z ≤ 2 := by
  have := g.range x y z
  omega

/-- A near triangle cannot share an edge with a pentagon.
Their complementary hexagon has at least one far and at least two near turns. -/
theorem no_shared {a b c d e w : B} (t : g.Tri a b w) (s : g.Five a b c d e) : False := by
  have hn := s.nd
  have hw := t.nd
  have hi := g.induced s
  have nwc : w ≠ c := by intro he; subst w; exact hi.1 (g.flip t.ca)
  have nwd : w ≠ d := by intro he; subst w; exact hi.2.1 (g.flip t.ca)
  have nwe : w ≠ e := by intro he; subst w; exact hi.2.2.2.1 t.bc
  have nd : [a,w,b,c,d,e].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
               List.nodup_nil,not_false_eq_true,and_true] at hn hw ⊢
    grind
  apply g.guard6 nd (g.flip t.ca) (g.flip t.bc) s.bc s.cd s.de s.ea
  have hf := s.total
  have hh := t.dc
  rw [g.sym a w b]
  have h1 := g.dbounds e a b
  have h2 := g.dbounds a b c
  have h3 := g.dbounds b c d
  have h4 := g.dbounds c d e
  have h5 := g.dbounds d e a
  have h6 := g.dbounds e a w
  have h7 := g.dbounds w b c
  have ho : g.d e a b = 1 ∨ g.d a b c = 1 := by omega
  rcases ho with h | h
  · have := g.near_pair (g.flip s.ea) (g.flip t.ca) nwe.symm h t.da
    omega
  · have := g.near_pair t.bc s.bc nwc ((g.sym w b a).trans t.db) ((g.sym c b a).trans h)
    omega

/-- Two pentagons through the same incoming edge cannot split at the root
if the turn just before that edge on each pentagon is near. -/
theorem overlap {x p a b c u v w : B} (t : g.Five x a b c p) (s : g.Five x u v w p)
    (ne : a ≠ u) (h : g.d b c p = 1) (k : g.d v w p = 1) : False := by
  have ht := t.nd
  have hs := s.nd
  have it := g.induced t
  have is' := g.induced s
  have nav : a ≠ v := by intro he; subst v; exact is'.1 t.ab
  have naw : a ≠ w := by intro he; subst w; exact is'.2.1 t.ab
  have nbu : b ≠ u := by intro he; subst u; exact it.1 s.ab
  have ncu : c ≠ u := by intro he; subst u; exact it.2.1 s.ab
  have nbw : b ≠ w := by intro he; subst w; exact it.2.2.2.2 s.de
  have ncv : c ≠ v := by intro he; subst v; exact is'.2.2.2.2 t.de
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
             List.nodup_nil,not_false_eq_true,and_true] at ht hs
  have nbv : b ≠ v := by
    intro he
    subst v
    apply g.square _ t.ab t.bc (g.flip s.bc) (g.flip s.ab)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
               List.nodup_nil,not_false_eq_true,and_true]
    grind
  by_cases eq : c = w
  · subst w
    have nd : [x,a,b,c,v,u].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
                 List.nodup_nil,not_false_eq_true,and_true]
      grind
    apply g.guard6 nd t.ab t.bc t.cd (g.flip s.cd) (g.flip s.bc) (g.flip s.ab)
    rw [g.sym c v u, g.sym v u x]
    have hf := g.near_pair (g.flip t.cd) (g.flip s.cd) nbv h k
    have tt := t.total
    have ss := s.total
    have h1 := g.dbounds p x a
    have h2 := g.dbounds x a b
    have h3 := g.dbounds a b c
    have h4 := g.dbounds c p x
    have h5 := g.dbounds p x u
    have h6 := g.dbounds x u v
    have h7 := g.dbounds u v c
    have h8 := g.dbounds u x a
    omega
  · have nd : [x,a,b,c,p,w,v,u].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
                 List.nodup_nil,not_false_eq_true,and_true]
      grind
    exact g.guard8 nd t.ab t.bc t.cd t.de (g.flip s.de) (g.flip s.cd) (g.flip s.bc) (g.flip s.ab)

#print axioms overlap
#print axioms no_shared
end EG.Q.Net
