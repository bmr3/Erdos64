import Net

namespace EG.Q
variable {B : Type} (g : Net B) {a b c u v : B}

private abbrev Crossing (i j k l : Port) : Prop :=
  ∃ h : Port, [i,k,l,h,j].Nodup ∧ Near i k ∧ Near l h ∧ Near h j

/-- Two disjoint edges on a pentagon leave a single vertex. After
orienting the edges, the remaining arcs have lengths one and two. -/
private theorem orient_pairs : ∀ i j k l : Port,
    dist j i = 1 → dist l k = 1 → [i,j,k,l].Nodup →
      Crossing i j k l ∨ Crossing i j l k ∨ Crossing j i k l ∨ Crossing j i l k := by
  decide +kernel

private theorem steps_cat {r : Site B → Site B → Prop} {x y z : Site B}
    {xs ys : List (Site B)} (hx : Steps r x xs y) (hy : Steps r y ys z) :
    Steps r x (xs ++ ys) z := by
  induction xs generalizing x with
  | nil =>
    change x = y at hx
    exact hx.symm ▸ hy
  | cons u us ih =>
    obtain ⟨he,w,hw,hs⟩ := hx
    exact ⟨he,w,hw,ih hs⟩

private theorem four_parts {i j k l h : Port} {us bs : List (Site B)}
    (hd : [a,b,c,u,v].Nodup) (hp : [i,k,l,h,j].Nodup)
    (hu : us.Nodup) (hb : bs.Nodup)
    (su : ∀ z ∈ us, z.1 ∈ [u,v]) (sb : ∀ z ∈ bs, z.1 ∈ [c,b]) :
    ([(a,i),(a,k)] ++ (us ++ ([(a,l),(a,h),(a,j)] ++ bs))).Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at hd hp
  have na (p : Port) : (a,p) ∉ us := by
    intro hx
    have := su _ hx
    simp at this
    grind
  have nb (p : Port) : (a,p) ∉ bs := by
    intro hx
    have := sb _ hx
    simp at this
    grind
  have nd : (us ++ [(a,l),(a,h),(a,j)] ++ bs).Nodup := by
    rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨hu,?_,?_⟩
    · simp [hb,nb,hp.2.2.1.1,hp.2.2.1.2,hp.2.2.2]
    · intro z hz w hw he
      subst w
      have hz' := su z hz
      simp at hz' hw
      rcases hw with rfl|rfl|rfl|hw
      · exact na l hz
      · exact na h hz
      · exact na j hz
      · have hx := sb z hw
        simp at hx
        grind
  rw [List.append_assoc] at nd
  simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
    List.mem_append,Prod.mk.injEq,not_or] at nd ⊢
  grind

private theorem reverse_tri (t : g.Tri a b c) : g.Tri a c b := by
  refine ⟨?_,g.flip t.ca,g.flip t.bc,g.flip t.ab,
    (g.sym _ _ _).trans t.da,(g.sym _ _ _).trans t.dc,(g.sym _ _ _).trans t.db⟩
  have hn := t.nd
  simp at hn ⊢
  grind

private theorem arm (t : g.Tri a b c) (n : Nat) (hn : n = 4 ∨ n = 7) :
    ∃ vs, Steps (Adj g.f) (g.f (a,g.l a b)) vs (a,g.l a c) ∧ vs.Nodup ∧
      vs.length = n ∧ ∀ z ∈ vs, z.1 ∈ [b,c] := by
  let tb : Turn B := ⟨b,g.l b a,g.l b c,g.inj (g.flip t.ab) t.bc t.ca.1.symm⟩
  let tc : Turn B := ⟨c,g.l c b,g.l c a,g.inj (g.flip t.bc) t.ca t.ab.1.symm⟩
  refine lift_route (ts := [tb,tc]) ?_ ?_ ?_
  · exact ⟨g.lab _ _ t.ab,g.lab _ _ t.bc,g.lab _ _ t.ca⟩
  · change [b,c].Nodup
    simpa using t.bc.1
  · change Sums 5 [g.d a b c,g.d b c a] n
    rw [t.db,t.dc]
    exact ⟨2,⟨0,rfl,.inl rfl⟩,hn⟩

/-- Two disjoint pairs of neighbors in near triangles give a sixteen-cycle.
The two noncentral arms contribute seven and four sites, and the
pentagon at their common block contributes all five of its sites. -/
private theorem double_tri (t : g.Tri a b c) (s : g.Tri a u v)
    (nd : [a,b,c,u,v].Nodup)
    (cross : Crossing (g.l a b) (g.l a c) (g.l a u) (g.l a v)) : False := by
  obtain ⟨h,hp,hik,hlh,hhj⟩ := cross
  obtain ⟨us,hu,nu,lu,su⟩ := arm g s 7 (.inr rfl)
  obtain ⟨bs,hb,nb,lb,sb⟩ := arm g (reverse_tri g t) 4 (.inl rfl)
  have p : Steps (Adj g.f) (a,g.l a b) [(a,g.l a b),(a,g.l a u)] (g.f (a,g.l a u)) :=
    ⟨rfl,(a,g.l a u),.inl ⟨rfl,hik⟩,rfl,_,.inr rfl,rfl⟩
  have q : Steps (Adj g.f) (a,g.l a v) [(a,g.l a v),(a,h),(a,g.l a c)] (g.f (a,g.l a c)) :=
    ⟨rfl,(a,h),.inl ⟨rfl,hlh⟩,rfl,(a,g.l a c),.inl ⟨rfl,hhj⟩,rfl,_,.inr rfl,rfl⟩
  have hr := steps_cat p (steps_cat hu (steps_cat q hb))
  have hn := four_parts nd hp nu nb su sb
  exact g.bad ⟨16,⟨by decide,_,_,hr,hn,by simp [lu,lb]⟩,4,by decide,rfl⟩

/-- All near triangles incident to a block use the same two neighbors. -/
theorem tri_unique (t : g.Tri a b c) (s : g.Tri a u v) : u = b ∨ u = c := by
  by_cases ub : u = b
  · exact .inl ub
  by_cases uc : u = c
  · exact .inr uc
  exfalso
  have ht := t.nd
  have hs := s.nd
  simp at ht hs
  by_cases vb : v = b
  · subst v
    exact g.square (by simp; grind) s.ab s.bc t.bc t.ca
  by_cases vc : v = c
  · subst v
    exact g.square (by simp; grind) s.ab s.bc (g.flip t.bc) (g.flip t.ab)
  have nd : [g.l a b,g.l a c,g.l a u,g.l a v].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      List.nodup_nil,not_false_eq_true,and_true]
    exact ⟨⟨g.inj t.ab (g.flip t.ca) t.bc.1,g.inj t.ab s.ab (Ne.symm ub),
      g.inj t.ab (g.flip s.ca) (Ne.symm vb)⟩,
      ⟨g.inj (g.flip t.ca) s.ab (Ne.symm uc),g.inj (g.flip t.ca) (g.flip s.ca) (Ne.symm vc)⟩,
      g.inj s.ab (g.flip s.ca) s.bc.1⟩
  rcases orient_pairs _ _ _ _ t.da s.da nd with h|h|h|h
  · exact double_tri g t s (by simp; grind) h
  · exact double_tri g t (reverse_tri g s) (by simp; grind) h
  · exact double_tri g (reverse_tri g t) s (by simp; grind) h
  · exact double_tri g (reverse_tri g t) (reverse_tri g s) (by simp; grind) h

end EG.Q
