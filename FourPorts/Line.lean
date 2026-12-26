import Net
import Schedule
namespace EG.Q.Net
variable {B : Type} (g : Net B)

def chain (a : B) : List B → Prop
  | [] => True
  | b::bs => g.E a b ∧ chain b bs

def bends (a b : B) : List B → List Nat
  | [] => []
  | c::cs => g.d a b c :: bends b c cs

structure Line (r : Nat) (x p : B) (ts : List B) : Prop where
  nd : (x :: p :: ts).Nodup
  links : g.chain x (p :: ts)
  sched : Sched r (g.bends x p ts)
end EG.Q.Net
