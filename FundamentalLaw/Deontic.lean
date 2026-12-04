/-!
# A collision checker for rules

A small, generic tool. A *rule* says that somebody must, must not, or may do something, in a
situation described by a list of facts. Two rules *collide* when they address the same person
and the same act, can apply in the same situation, and pull in different directions.

The checker then asks how far the text itself settles the collision:

* `byTheText`: one of the two provisions refers to the other, or states the substitute rule
  for the overlap in so many words ("kivéve", "azonban", "eltérően", "ilyen esetben");
* `bySpecialty`: there is no such wording, but one rule applies to a strictly narrower
  situation, so the usual maxim (*lex specialis*) picks it. The Fundamental Law never states
  that maxim, so this is already interpretation;
* `open_`: neither rule is narrower. The text gives no answer.

Nothing here is specific to Hungary. `FL.Collisions` feeds the checker with rules read from
the Fundamental Law.
-/

namespace FL.Deontic

/-- What a rule does to an act. -/
inductive Mode
  /-- a duty: "aláírja", "köteles", "kell" -/
  | must
  /-- a ban: "nem lehet", "tilos", "csak akkor … ha" -/
  | mustNot
  /-- a power or a permission: the suffix "hat" or "het", "jogosult" -/
  | may
deriving Repr, DecidableEq

/-- One fact with the truth value a rule requires of it. -/
structure Lit (F : Type) where
  fact : F
  holds : Bool
deriving Repr, DecidableEq

/-- A rule, over subjects `S`, acts `A` and facts `F`; `R` is the type of rule names. -/
structure Spec (R S A F : Type) where
  /-- where the rule is in the text -/
  src : String
  who : S
  /-- the acts the rule is about (a rule such as "may not exercise their powers" covers many) -/
  acts : List A
  mode : Mode
  /-- the situation: every listed fact must have the listed value -/
  cond : List (Lit F) := []
  /-- rules this provision refers to, or whose act it expressly re-regulates for its own
  situation -/
  names : List R := []

/-- How two rules collide. -/
inductive Kind
  /-- a duty and a ban on the same act, or two duties that cannot both be carried out -/
  | contradiction
  /-- a power to do what another rule forbids -/
  | powerVsBan
  /-- a duty in one place, discretion over the same act in another -/
  | dutyVsDiscretion
deriving Repr, DecidableEq

/-- How far the text settles a collision. -/
inductive Settled
  | byTheText
  | bySpecialty
  | open_
deriving Repr, DecidableEq

section
variable {R S A F : Type} [DecidableEq R] [DecidableEq S] [DecidableEq A] [DecidableEq F]

/-- Two situations can occur together: no fact is required to be both true and false. -/
def compatible (c d : List (Lit F)) : Bool :=
  c.all fun l => d.all fun m => decide (l.fact ≠ m.fact) || decide (l.holds = m.holds)

/-- `c` is at least as specific as `d`: every requirement of `d` is also one of `c`. -/
def atLeastAsSpecific (c d : List (Lit F)) : Bool :=
  d.all fun m => c.any fun l => decide (l = m)

def strictlyNarrower (c d : List (Lit F)) : Bool :=
  atLeastAsSpecific c d && !atLeastAsSpecific d c

/-- Does a situation (an assignment of truth values to facts) satisfy a condition? -/
def holdsIn (w : F → Bool) (c : List (Lit F)) : Bool :=
  c.all fun l => decide (w l.fact = l.holds)

/-- The situation in which exactly the facts required to be true by `c` or `d` are true. -/
def witness (c d : List (Lit F)) : F → Bool :=
  fun f => (c ++ d).any fun l => decide (l.fact = f) && l.holds

def shareAct (x y : Spec R S A F) : Bool :=
  x.acts.any fun a => y.acts.any fun b => decide (a = b)

/-- `excl a b`: acts `a` and `b` cannot both be carried out. -/
def exclusiveActs (excl : A → A → Bool) (x y : Spec R S A F) : Bool :=
  x.acts.any fun a => y.acts.any fun b => excl a b || excl b a

/-- The collision between two rules, if there is one. -/
def kind (excl : A → A → Bool) (x y : Spec R S A F) : Option Kind :=
  if decide (x.who ≠ y.who) || !compatible x.cond y.cond then none
  else match x.mode, y.mode with
    | .must, .mustNot | .mustNot, .must => if shareAct x y then some .contradiction else none
    | .may, .mustNot | .mustNot, .may => if shareAct x y then some .powerVsBan else none
    | .must, .may | .may, .must => if shareAct x y then some .dutyVsDiscretion else none
    | .must, .must => if exclusiveActs excl x y then some .contradiction else none
    | _, _ => none

/-- How far the text settles the collision between rules `r` and `q`. -/
def settled (spec : R → Spec R S A F) (r q : R) : Settled :=
  let x := spec r
  let y := spec q
  if (x.names.any fun n => decide (n = q)) || (y.names.any fun n => decide (n = r)) then .byTheText
  else if strictlyNarrower x.cond y.cond || strictlyNarrower y.cond x.cond then .bySpecialty
  else .open_

/-- All unordered pairs of a list. -/
def pairs : List R → List (R × R)
  | [] => []
  | r :: rs => rs.map (fun q => (r, q)) ++ pairs rs

/-- A collision found by the checker. -/
structure Found (R : Type) where
  first : R
  second : R
  kind : Kind
  settled : Settled
deriving Repr, DecidableEq

/-- Every collision among the listed rules. -/
def collisions (spec : R → Spec R S A F) (excl : A → A → Bool) (all : List R) : List (Found R) :=
  (pairs all).filterMap fun p =>
    (kind excl (spec p.1) (spec p.2)).map fun k => ⟨p.1, p.2, k, settled spec p.1 p.2⟩

end

/-! ## The checker on a toy example -/

namespace Example

inductive Fact | raining deriving Repr, DecidableEq
inductive Rule | openWindow | keepShutInRain | mayAir deriving Repr, DecidableEq

def spec : Rule → Spec Rule Unit Unit Fact
  | .openWindow     => {
      src := "1", who := (), acts := [()], mode := .must }
  | .keepShutInRain => {
      src := "2", who := (), acts := [()], mode := .mustNot, cond := [⟨.raining, true⟩] }
  | .mayAir         => {
      src := "3", who := (), acts := [()], mode := .may, cond := [⟨.raining, false⟩] }

/-- A duty and a narrower ban collide, and specialty settles it. The ban and the permission
never apply together, so they do not collide. -/
theorem toy :
    collisions spec (fun _ _ => false) [.openWindow, .keepShutInRain, .mayAir] =
      [⟨.openWindow, .keepShutInRain, .contradiction, .bySpecialty⟩,
       ⟨.openWindow, .mayAir, .dutyVsDiscretion, .bySpecialty⟩] := by decide

end Example

end FL.Deontic
