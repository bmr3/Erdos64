import Matching
namespace EG.Q
open Pack

structure Net (B : Type) where
  f : Site B → Site B
  inv : ∀ w, f (f w) = w
  bad : Avoids f
  fresh : Fresh f
  thin : Thin f
  l : B → B → Port
  lab : ∀ a b, Link f a b → f (a,l a b) = (b,l b a)

namespace Net
variable {B : Type} (g : Net B) {a b c d' : B}
abbrev E (a b : B) := Link g.f a b
def d (a b c : B) := dist (g.l b a) (g.l b c)

theorem flip (h : g.E a b) : g.E b a := link_flip g.inv h

theorem inj (ab : g.E a b) (ac : g.E a c) (hne : b ≠ c) : g.l a b ≠ g.l a c := by
  intro eq
  have h := g.lab a b ab
  rw [eq, g.lab a c ac] at h
  exact hne (congrArg Prod.fst h.symm)

theorem sym (a b c : B) : g.d a b c = g.d c b a := by
  exact (show ∀ i j : Port, dist i j = dist j i by decide) _ _
theorem range (a b c : B) : g.d a b c = 1 ∨ g.d a b c = 2 := by
  unfold d dist; split <;> simp
theorem square (nd : [a,b,c,d'].Nodup) (ab : g.E a b) (bc : g.E b c)
    (cd : g.E c d') (da : g.E d' a) : False :=
  exclude_four g.inv g.bad nd ab.2 bc.2 cd.2 da.2

structure Tri (a b c : B) : Prop where
  nd : [a,b,c].Nodup
  ab : g.E a b
  bc : g.E b c
  ca : g.E c a
  da : g.d c a b = 1
  db : g.d a b c = 1
  dc : g.d b c a = 1

structure Five (a b c d' e : B) : Prop where
  nd : [a,b,c,d',e].Nodup
  ab : g.E a b
  bc : g.E b c
  cd : g.E c d'
  de : g.E d' e
  ea : g.E e a
  total : g.d e a b + g.d a b c + g.d b c d' + g.d c d' e + g.d d' e a = 6

end Net
end EG.Q
