import Std
namespace EG
abbrev Port := Fin 5
abbrev Site (B : Type) := B × Port

def Near (i j : Port) : Prop := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
instance (i j : Port) : Decidable (Near i j) := by unfold Near; infer_instance
def dist (i j : Port) : Nat := if Near i j then 1 else 2

variable {B : Type}

structure Turn (B : Type) where
  block : B
  i : Port
  j : Port
  ne : i ≠ j

def Turn.entry (t : Turn B) : Site B := (t.block,t.i)
def Turn.exit (t : Turn B) : Site B := (t.block,t.j)
def Turn.d (t : Turn B) : Nat := dist t.i t.j

def Route (f : Site B → Site B) : Site B → List (Turn B) → Site B → Prop
  | x, [], y => x = y
  | x, t::ts, y => x = t.entry ∧ Route f (f t.exit) ts y

def Sums (g : Nat) : List Nat → Nat → Prop
  | [], n => n = 0
  | d::ds, n => ∃ m, Sums g ds m ∧ (n = (1+d)+m ∨ n = (1+(g-d))+m)

def Dyadic (n : Nat) : Prop := ∃ k : Nat, 2 ≤ k ∧ n = 2^k

def Good (g : Nat) (ds : List Nat) : Prop := ∃ n, Sums g ds n ∧ Dyadic n

def Adj (f : Site B → Site B) (x y : Site B) : Prop :=
  (x.1 = y.1 ∧ Near x.2 y.2) ∨ f x = y

def Steps {V : Type} (r : V → V → Prop) : V → List V → V → Prop
  | x, [], y => x = y
  | x, v::vs, y => x = v ∧ ∃ z, r v z ∧ Steps r z vs y

def HasCycle {V : Type} (r : V → V → Prop) (n : Nat) : Prop :=
  3 ≤ n ∧ ∃ (x : V) (vs : List V), Steps r x vs x ∧ vs.Nodup ∧ vs.length = n

end EG
