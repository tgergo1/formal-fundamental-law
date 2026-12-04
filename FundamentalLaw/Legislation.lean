import FundamentalLaw.Thresholds

/-!
# Making an ordinary or cardinal law (Art. 6, T(4), 5(6))

* Art. 6(1): bills may come from the President, the Government, a committee or an MP.
* Art. 6(2): before the final vote, the sponsor, the Government or the Speaker may move that
  Parliament send the adopted law to the Constitutional Court (preliminary review).
* Art. 6(3): the Speaker signs within 5 days; the President signs within 5 days.
* Art. 6(4): if the President thinks the law is unconstitutional, and there was no 6(2) review,
  they refer it to the Court.
* Art. 6(5): if the President disagrees with it and has not used 6(4), they may return it to
  Parliament **once** (political veto), even after a 6(2) review that found no conflict.
* Art. 6(6),(8): the Court decides within 30 days (10 days on a repeat referral).
* Art. 6(7): if the Court finds no conflict on the President's referral, the President signs
  without delay.
* Art. 6(9): after a returned law is re-adopted **unchanged**, the President may only ask for a
  review on procedural grounds.

We model the President's options on one bill that Parliament keeps re-adopting unchanged and
the Court keeps upholding, the scenario in which the President would want to block it.
-/

namespace FL.Legislation

open FL

/-- Art. 6(1). -/
def mayInitiate : Actor → Bool
  | .president | .government | .committee | .mp => true
  | _ => false

structure BillState where
  /-- Art. 6(2) preliminary review already happened (and found no conflict). -/
  parliamentReferred : Bool
  /-- The President has used a referral under 6(4) or 6(9). -/
  presidentReferred : Bool
  /-- The President has used the one political veto of 6(5). -/
  returned : Bool
  /-- Art. 6(7): the Court has upheld the law on the President's referral, so they must sign. -/
  mustSign : Bool
deriving Repr, DecidableEq

inductive PresAction
  | sign
  | referSubstantive  -- 6(4)
  | returnToParliament -- 6(5)
  | referProcedural   -- 6(9): after a return, on procedure (or on the provisions Parliament changed)
deriving Repr, DecidableEq

/-- Which presidential actions the text allows in each state. -/
def allowed (s : BillState) : PresAction → Bool
  | .sign => true
  | .referSubstantive => !s.mustSign && !s.parliamentReferred && !s.presidentReferred && !s.returned
  | .returnToParliament => !s.mustSign && !s.returned && !s.presidentReferred
  | .referProcedural => !s.mustSign && s.returned && !s.presidentReferred

/-- Effect of an intervention, with the Court upholding and Parliament re-adopting unchanged. -/
def apply (s : BillState) : PresAction → BillState
  | .sign => s
  | .referSubstantive => { s with presidentReferred := true, mustSign := true }
  | .returnToParliament => { s with returned := true }
  | .referProcedural => { s with presidentReferred := true, mustSign := true }

/-- How many more interventions the President can still make. -/
def budget (s : BillState) : Nat :=
  if s.mustSign then 0
  else if s.presidentReferred then 0
  else if s.returned then 1
  else 2

theorem intervention_decreases_budget (s : BillState) (a : PresAction)
    (ha : allowed s a = true) (hns : a ≠ .sign) : budget (apply s a) < budget s := by
  obtain ⟨p, r, ret, m⟩ := s
  cases p <;> cases r <;> cases ret <;> cases m <;> cases a <;>
    simp_all [allowed, apply, budget]

/-- A lawful sequence of presidential interventions (signing ends the process). -/
inductive Lawful : BillState → List PresAction → Prop
  | nil (s) : Lawful s []
  | cons {s a rest} : allowed s a = true → a ≠ .sign → Lawful (apply s a) rest →
      Lawful s (a :: rest)

theorem lawful_length_le_budget {s : BillState} {l : List PresAction} (h : Lawful s l) :
    l.length ≤ budget s := by
  induction h with
  | nil => simp
  | cons ha hns _ ih =>
    have := intervention_decreases_budget _ _ ha hns
    simp; omega

def fresh : BillState := ⟨false, false, false, false⟩

/-- **The President cannot block a law indefinitely.** Against a Parliament that keeps
re-adopting it and a Court that keeps upholding it, the President has at most two lawful
interventions before they must sign. -/
theorem president_at_most_two_interventions (l : List PresAction) (h : Lawful fresh l) :
    l.length ≤ 2 :=
  lawful_length_le_budget h

/-- ... and two is achievable: return it (6(5)), then ask for a procedural review (6(9)). -/
theorem two_interventions_possible : Lawful fresh [.returnToParliament, .referProcedural] := by
  refine .cons (by decide) (by decide) (.cons (by decide) (by decide) (.nil _))

/-- The same bound holds when Parliament itself had the law reviewed first (Art. 6(2)): the
President can then only return it (6(5), last sentence) and afterwards ask for a 6(9) review. -/
def afterParliamentReview : BillState := ⟨true, false, false, false⟩

theorem at_most_two_after_parliament_review (l : List PresAction)
    (h : Lawful afterParliamentReview l) : l.length ≤ 2 :=
  lawful_length_le_budget h

/-! ## How long can the President and the Court hold a law up?

Days that are not in Parliament's own hands: the Speaker has 5 days to sign and the President 5
days to act after each adoption (Art. 6(3)); the Court has 30 days for a review (Art. 6(6)); after
the Court upholds the law the President signs without delay (Art. 6(7)). -/

def actionDays : PresAction → Nat
  | .sign => 0
  | .referSubstantive => 30          -- the Court's 30 days
  | .returnToParliament => 10        -- Speaker and President again after the second adoption
  | .referProcedural => 30

/-- Total days outside Parliament for a sequence of interventions. -/
def delay (l : List PresAction) : Nat := 10 + (l.map actionDays).foldr (· + ·) 0

/-- A decision procedure for lawful sequences. -/
def lawfulB : BillState → List PresAction → Bool
  | _, [] => true
  | s, a :: rest => allowed s a && decide (a ≠ .sign) && lawfulB (apply s a) rest

theorem lawful_iff (s : BillState) (l : List PresAction) : Lawful s l ↔ lawfulB s l = true := by
  induction l generalizing s with
  | nil => exact ⟨fun _ => rfl, fun _ => .nil s⟩
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | cons ha hns hrest => simp [lawfulB, ha, hns, (ih _).1 hrest]
    · intro h
      simp only [lawfulB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons h.1.1 h.1.2 ((ih _).2 h.2)

/-- The complete list of what a President can lawfully do with a fresh law before signing:
nothing; refer it on substance; return it; return it and then ask for a 6(9) review. -/
theorem lawful_sequences (l : List PresAction) :
    Lawful fresh l ↔ l = [] ∨ l = [.referSubstantive] ∨ l = [.returnToParliament] ∨
      l = [.returnToParliament, .referProcedural] := by
  constructor
  · intro h
    have hlen := president_at_most_two_interventions l h
    have hb := (lawful_iff _ _).1 h
    match l, hlen, hb with
    | [], _, _ => simp
    | [a], _, hb => cases a <;> simp_all [lawfulB, allowed, fresh]
    | [a, b], _, hb => cases a <;> cases b <;> simp_all [lawfulB, allowed, fresh, apply]
    | _ :: _ :: _ :: _, hlen, _ => simp at hlen
  · intro h
    rcases h with h | h | h | h <;> subst h <;> exact (lawful_iff _ _).2 (by decide)

/-- **At most 50 days.** Whatever the President does, the Speaker's, the President's and the
Court's deadlines add up to at most 50 days before the law must be signed; all other time is
Parliament's own. The bound is reached by a return followed by a 6(9) review. -/
theorem president_and_court_delay_at_most_50_days (l : List PresAction) (h : Lawful fresh l) :
    delay l ≤ 50 := by
  rcases (lawful_sequences l).1 h with h | h | h | h <;> subst h <;> decide

theorem fifty_days_is_reached : delay [.returnToParliament, .referProcedural] = 50 := by decide

/-- The deadlines bind only if they are kept: the text attaches no consequence to a President who
simply does not sign. See `FL.Duties`. -/
theorem signing_within_ten_days_without_intervention : delay [] = 10 := by decide

/-- If the President refers a law on substance and the Court upholds it, the political veto is
gone: after a 6(4) referral, the only lawful action is to sign (6(5), 6(7)). -/
theorem referral_forecloses_veto :
    ∀ a, allowed (apply fresh .referSubstantive) a = true → a = .sign := by
  intro a; cases a <;> decide

/-- Cardinal laws (T(4)) differ from ordinary laws only in the vote; the President's options above
are the same for both. The vote: 67 of 199 can suffice for a cardinal law, 51 for an ordinary law. -/
theorem law_minimums :
    Decision.cardinalLaw.passes ⟨199, 100, 67⟩ = true ∧
    Decision.ordinaryLaw.passes ⟨199, 100, 51⟩ = true := by decide

end FL.Legislation
