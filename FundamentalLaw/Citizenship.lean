import FundamentalLaw.Basic

/-!
# Citizenship and its suspension (Art. G, XIV, XXIII, 10(2))

* Art. G(1): the child of a Hungarian citizen is a Hungarian citizen by birth.
* Art. G(3): (i) nobody may be **deprived** of Hungarian citizenship acquired by birth or lawfully.
  (ii) The citizenship of a Hungarian citizen who also holds another state's citizenship may be
  **suspended** for a definite period, as laid down in a cardinal law. (iii) For the period of the
  suspension the person **loses** Hungarian citizenship. (iv) Collective suspension is prohibited.
* Art. XIV(2): a Hungarian citizen may not be expelled from Hungary and may return at any time.
* Art. XIV(3): nobody may be expelled to a state where they risk the death penalty, torture or
  inhuman treatment.
* Art. XXIII(1): every adult Hungarian citizen may vote and stand in parliamentary elections.
* Art. 10(2): any Hungarian citizen aged 35 or over may be elected President.

The grounds for suspension are left to a cardinal law, which 67 of 199 MPs can pass (see
`FL.cardinal_min_199`); they are not modelled.
-/

namespace FL.Citizenship

structure Person where
  /-- Holds Hungarian citizenship by birth or lawful acquisition. -/
  hungarian : Bool
  /-- Also holds the citizenship of another state. -/
  otherCitizenship : Bool
  /-- A suspension under Art. G(3) is currently in force. -/
  suspended : Bool
  adult : Bool
deriving Repr, DecidableEq

/-- Art. G(3), second and fourth sentences: only a dual citizen, only individually, only for a
definite period. -/
def suspensionPermitted (p : Person) (individualDecision definitePeriod : Bool) : Bool :=
  p.hungarian && p.otherCitizenship && individualDecision && definitePeriod

/-- A state of affairs is lawful if any suspension in force was permitted. -/
def lawful (p : Person) : Prop :=
  p.suspended = true → suspensionPermitted p true true = true

instance (p : Person) : Decidable (lawful p) := by unfold lawful; infer_instance

/-- Art. G(3), third sentence: during the suspension the person is not a Hungarian citizen. -/
def citizenNow (p : Person) : Bool := p.hungarian && !p.suspended

def mayVoteForParliament (p : Person) : Bool := p.adult && citizenNow p     -- XXIII(1)
def protectedFromExpulsion (p : Person) : Bool := citizenNow p              -- XIV(2)
def mayReturnAtAnyTime (p : Person) : Bool := citizenNow p                  -- XIV(2)
def eligibleForPresident (p : Person) (age : Nat) : Bool := citizenNow p && decide (35 ≤ age)
/-- Art. XIV(3) protects everyone, citizen or not. -/
def protectedFromRefoulement (_ : Person) : Bool := true

/-- **People with only Hungarian citizenship are immune.** Suspension can never make anyone
stateless. -/
theorem sole_citizens_cannot_be_suspended (p : Person) (h : lawful p)
    (hsole : p.otherCitizenship = false) : p.suspended = false := by
  cases hs : p.suspended
  · rfl
  · have := h hs; simp [suspensionPermitted, hsole] at this

/-- Collective and open-ended suspensions are never permitted. -/
theorem no_collective_or_indefinite (p : Person) (d : Bool) :
    suspensionPermitted p false d = false ∧ suspensionPermitted p d false = false := by
  cases d <;> simp [suspensionPermitted]

/-- **What a suspension takes away.** A suspended dual citizen cannot vote for Parliament, can be
expelled from Hungary, has no right to return, and cannot be elected President; only the ban on
expulsion to torture or death remains. -/
theorem effects_of_suspension (p : Person) (hs : p.suspended = true) (age : Nat) :
    mayVoteForParliament p = false ∧ protectedFromExpulsion p = false ∧
    mayReturnAtAnyTime p = false ∧ eligibleForPresident p age = false ∧
    protectedFromRefoulement p = true := by
  simp [mayVoteForParliament, protectedFromExpulsion, mayReturnAtAnyTime, eligibleForPresident,
    citizenNow, protectedFromRefoulement, hs]

/-- Two citizens by birth can therefore have different rights depending only on whether they hold
a second passport. -/
theorem dual_citizens_are_exposed :
    ∃ a b : Person, a.hungarian = true ∧ b.hungarian = true ∧ lawful a ∧ lawful b ∧
      protectedFromExpulsion a = true ∧ protectedFromExpulsion b = false :=
  ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩, rfl, rfl, by decide, by decide, rfl, rfl⟩

/-! ## Is Art. G(3) consistent with itself? -/

/-- What counts as being "deprived" of citizenship in the first sentence of Art. G(3). -/
inductive Reading
  /-- Any loss of citizenship, including a temporary one. -/
  | anyLoss
  /-- Only a permanent loss. -/
  | permanentLossOnly
deriving Repr, DecidableEq

def deprived (r : Reading) (p : Person) : Bool :=
  match r with
  | .anyLoss => p.hungarian && !citizenNow p
  | .permanentLossOnly => false

/-- Art. G(3) first sentence, as a constraint. -/
def firstSentenceHolds (r : Reading) (p : Person) : Prop := deprived r p = false

instance (r : Reading) (p : Person) : Decidable (firstSentenceHolds r p) := by
  unfold firstSentenceHolds; infer_instance

/-- **Finding: the first and third sentences of Art. G(3) only fit together on a narrow
reading.** The third sentence says a suspended person *loses* citizenship. If "deprived" in the
first sentence covers any loss, a suspension that the second sentence permits breaks the first.
The paragraph is consistent only if "deprived" means permanent loss. -/
theorem G3_consistent_only_if_deprivation_is_permanent :
    (∃ p, lawful p ∧ ¬ firstSentenceHolds .anyLoss p) ∧
    (∀ p, firstSentenceHolds .permanentLossOnly p) := by
  refine ⟨⟨⟨true, true, true, true⟩, by decide, by decide⟩, fun p => rfl⟩

end FL.Citizenship
