import FundamentalLaw.Thresholds
import FundamentalLaw.TextAudit

/-!
# The President of the Republic: election, term, removal and succession (Art. 9–14)

* Art. 10: elected by Parliament for 5 years; any Hungarian citizen aged 35+; re-electable once.
* Art. 11(1): election 30–60 days before the term ends, or within 30 days of an early vacancy.
* Art. 11(2): a nomination needs written endorsement by at least one fifth of the MPs; each MP may
  endorse one candidate only (endorsing several voids all of them).
* Art. 11(3): first round: two-thirds of all MPs.
* Art. 11(4): second round between the top two; whoever gets the most valid votes wins,
  "regardless of the number of MPs voting"; if this round also fails, a new election follows on new
  nominations.
* Art. 12(3)–(4): the mandate ends on expiry, death, incapacity for more than 90 days, loss of
  eligibility, incompatibility, resignation or removal; incapacity, eligibility and
  incompatibility are found by two-thirds of the MPs present.
* Art. 13: removal: one fifth of MPs propose, two-thirds of all MPs start it (secret ballot), from
  then the President may not exercise their powers; the Constitutional Court decides.
* Art. 14(1): when the President is temporarily impeded, or the office is vacant until the new
  President takes office, the Speaker exercises the President's functions and powers.
* Art. 14(2): Parliament finds the fact of temporary impediment, on the initiative of the
  President, the Government or any MP. No special majority is set, so 5(6) applies.
* Art. 14(3): meanwhile the Speaker may not exercise MP rights, and a deputy speaker designated by
  Parliament performs the Speaker's duties.
-/

namespace FL.President

open FL

/-! ## Eligibility and term limits -/

/-- Art. 10(2). The "Hungarian citizen" condition is kept as an input. -/
def eligible (citizen : Bool) (age : Nat) (previousTerms : Nat) : Bool :=
  citizen && decide (35 ≤ age) && decide (previousTerms ≤ 1)  -- 10(3)

/-- Art. 10(1),(3): no one can serve more than two full terms, so at most 10 years. -/
theorem max_two_terms (terms : Nat) (h : ∀ k, k < terms → eligible true 40 k = true) :
    terms ≤ 2 ∧ 5 * terms ≤ 10 := by
  by_cases ht : terms ≤ 2
  · omega
  · have := h 2 (by omega); simp [eligible] at this

/-! ## Nomination (Art. 11(2)) -/

/-- Sum of a list of naturals (kept local to stay within the core library). -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem len_mul_le (n : Nat) : ∀ l : List Nat, (∀ c ∈ l, n ≤ 5 * c) → l.length * n ≤ 5 * total l
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := len_mul_le n xs (fun c hc => h c (by simp [hc]))
    simp [total, Nat.succ_mul]; omega

/-- **At most five candidates.** Each valid nomination needs endorsements from at least a fifth
of the `n` MPs, and endorsements cannot overlap, so there can be at most five candidates. -/
theorem at_most_five_candidates (n : Nat) (hn : 0 < n) (endorsements : List Nat)
    (hvalid : ∀ c ∈ endorsements, n ≤ 5 * c) (hdisjoint : total endorsements ≤ n) :
    endorsements.length ≤ 5 := by
  have h1 := len_mul_le n endorsements hvalid
  have h2 : endorsements.length * n ≤ 5 * n := by omega
  exact Nat.le_of_mul_le_mul_right h2 hn

/-- A group of MPs can put a candidate forward only if it has a fifth of all MPs. -/
def canNominate (seats willing : Nat) : Bool := decide (seats ≤ 5 * willing)

/-! ## The two rounds (Art. 11(3)–(4)) -/

inductive Round2Result | firstWins | secondWins | failed
deriving Repr, DecidableEq

/-- Art. 11(3): first round, two-thirds of all MPs. -/
def round1Elects (seats votes : Nat) : Bool := decide (2 * seats ≤ 3 * votes)

/-- Art. 11(4): second round, plurality of valid votes, no minimum. -/
def round2 (a b : Nat) : Round2Result :=
  if b < a then .firstWins else if a < b then .secondWins else .failed

/-- **Finding: no minimum in the second round.** A President can be elected with a single valid
vote, if the other MPs present cast invalid ballots. -/
theorem round2_single_vote : round2 1 0 = .firstWins := by decide

/-- **Finding: the two-thirds requirement for the President is only a first try.** If nobody
reaches two-thirds, the second round follows within the same two days (Art. 11(5)) and whoever
has more votes wins. Any bloc that outvotes each rival elects the President alone. -/
theorem plurality_elects_president (a b : Nat) (h : b < a) : round2 a b = .firstWins := by
  simp [round2, h]

/-- With 199 seats: 100 votes fail in the first round and win the second. -/
theorem bare_majority_elects_president :
    round1Elects 199 100 = false ∧ round2 100 99 = .firstWins := by decide

/-- A tie in the second round means a fresh nomination, and nothing limits the number of
repetitions. -/
theorem round2_tie_fails (k : Nat) : round2 k k = .failed := by simp [round2]

/-! ## Who acts as head of state (Art. 13(4), 14) -/

structure HeadState where
  /-- The President's mandate has not ended (Art. 12(3)). -/
  presidentInOffice : Bool
  /-- Parliament has found a temporary impediment (Art. 14(2)). -/
  presidentImpeded : Bool
  /-- Removal proceedings started; the President may not exercise powers (Art. 13(4)). -/
  presidentSuspended : Bool
  /-- The Speaker's office is filled and the Speaker can act. -/
  speakerAvailable : Bool
deriving Repr, DecidableEq

/-- Art. 13(4) bars the President from acting during removal proceedings, but Art. 14(1) only
names "temporary impediment" and "vacancy" as the cases in which the Speaker steps in. Whether
the suspension counts as an impediment is a matter of interpretation, so both readings are
modelled. -/
inductive Reading | suspensionCountsAsImpediment | literal
deriving Repr, DecidableEq

def actingHead (r : Reading) (s : HeadState) : Option Actor :=
  if s.presidentInOffice && !s.presidentImpeded && !s.presidentSuspended then some .president
  else if (!s.presidentInOffice || s.presidentImpeded ||
            (r == .suspensionCountsAsImpediment && s.presidentSuspended)) && s.speakerAvailable
    then some .speaker
  else none

/-- When the Speaker is available and the suspension is read as an impediment, someone always
holds the head-of-state powers. -/
theorem no_gap_under_generous_reading (s : HeadState) (h : s.speakerAvailable = true) :
    (actingHead .suspensionCountsAsImpediment s).isSome = true := by
  obtain ⟨a, b, c, d⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [actingHead]

/-- **Gap 1.** If the presidency is vacant (or impeded) and the Speaker cannot act, the
Fundamental Law names no one. Art. 14(3) gives a deputy speaker the *Speaker's* duties,
not the President's. -/
theorem gap_speaker_unavailable (r : Reading) :
    actingHead r ⟨false, false, false, false⟩ = none := by
  cases r <;> rfl

/-- **Gap 2.** On a literal reading, during removal proceedings (Art. 13(4)) nobody may exercise
the President's powers, because Art. 14(1) does not cover that case. -/
theorem gap_during_removal :
    actingHead .literal ⟨true, false, true, true⟩ = none := by decide

/-! ## Finding the President "temporarily impeded" -/

/-- Comparison of the ways to take the presidential powers away from a sitting President. -/
def impedimentFinding : Majority := .simple          -- 14(2) with 5(6)
def incapacityFinding : Majority := .twoThirdsPresent -- 12(4)
def startRemoval : Majority := .twoThirdsAll          -- 13(3)

/-- **Finding.** A simple majority of the MPs present (51 of 100) can transfer the
President's powers to the Speaker by finding a "temporary impediment" (Art. 14(1)–(2)). Removal
needs 133 of 199 and a Constitutional Court ruling. Whether an impediment exists is a question of
fact that the text leaves to Parliament; we keep it as an uninterpreted predicate. -/
theorem impediment_cheaper_than_removal :
    impedimentFinding.passes ⟨199, 100, 51⟩ = true ∧
    incapacityFinding.passes ⟨199, 100, 51⟩ = false ∧
    startRemoval.passes ⟨199, 100, 51⟩ = false := by decide

/-- **Finding: an indefinitely vacant presidency is lawful if no fifth of the MPs nominates.** If the
MPs willing to nominate are fewer than a fifth of Parliament (for example, a governing bloc of more
than four fifths abstains from nominating), no valid election can ever be held, and the Speaker,
elected by a simple majority (Art. 5(2) with 5(6)), keeps exercising the President's powers. The
30-day deadline of Art. 11(1) has no sanction or fallback in the text. -/
theorem vacancy_can_persist (seats willing : Nat) (h : 5 * willing < seats) (rounds : Nat) :
    (List.replicate rounds (canNominate seats willing)).all (· == false) = true ∧
    actingHead .literal ⟨false, false, false, true⟩ = some .speaker := by
  refine ⟨?_, by decide⟩
  have : canNominate seats willing = false := by simp [canNominate]; omega
  simp [this, List.all_replicate]

/-! ## Removal from office (Art. 13) -/

/-- A removal procedure: who proposed it, the vote that started it, how long it has been pending
before the Constitutional Court, and the Court's ruling if any (`some true`: constitutional
liability established). -/
structure Removal where
  seats : Nat
  proposers : Nat
  startVote : Vote
  daysPending : Nat
  ruling : Option Bool
deriving Repr, DecidableEq

/-- Art. 13(2)–(3): a fifth of the MPs propose, two-thirds of all MPs start the procedure. -/
def Removal.started (r : Removal) : Bool :=
  decide (r.seats ≤ 5 * r.proposers) && Decision.startImpeachment.passes r.startVote

/-- Art. 13(4): from Parliament's decision until the end of the procedure the President may not
exercise their powers. -/
def Removal.presidentSuspended (r : Removal) : Bool := r.started && r.ruling.isNone

/-- Art. 13(6): if the Court establishes liability it **may** remove the President. -/
def removalPermitted (ruling : Option Bool) : Bool := ruling == some true

/-- **Finding: a suspension with no end date.** Art. 13 sets no deadline for the Constitutional
Court. Once two-thirds of all MPs have started the procedure, the President stays barred from
acting for as long as the Court has not ruled, for any number of days. -/
theorem suspension_has_no_time_limit (days : Nat) :
    (Removal.mk 199 40 ⟨199, 199, 133⟩ days none).presidentSuspended = true := by
  simp [Removal.presidentSuspended, Removal.started]; decide

/-- On the literal reading of Art. 14(1) nobody exercises the President's powers during that
time; on the other reading the Speaker does. -/
theorem who_acts_during_removal :
    actingHead .literal ⟨true, false, true, true⟩ = none ∧
    actingHead .suspensionCountsAsImpediment ⟨true, false, true, true⟩ = some .speaker := by
  decide

/-- Starting the procedure takes 133 of 199 votes, and a group of 39 cannot even propose it. -/
theorem removal_thresholds :
    (Removal.mk 199 39 ⟨199, 199, 133⟩ 0 none).started = false ∧
    (Removal.mk 199 40 ⟨199, 199, 132⟩ 0 none).started = false ∧
    (Removal.mk 199 40 ⟨199, 199, 133⟩ 0 none).started = true := by decide

/-- Removal itself is the Court's choice even when liability is established (Art. 13(6):
"megfoszthatja"); without that finding it is not available at all. -/
theorem removal_needs_court_finding :
    removalPermitted (some true) = true ∧ removalPermitted (some false) = false ∧
    removalPermitted none = false := by decide

/-! ## The transitional President (closing point 34) -/

/-- Closing point 34: the mandate of the President in office ended on the day after the
seventeenth amendment entered into force. Parliament then elects a President, under Art. 11, for a
term lasting **until the new Constitution enters into force, but at most five years**.
`newConstitutionAfterMonths = none` means no new Constitution enters into force. -/
def transitionalTermMonths (newConstitutionAfterMonths : Option Nat) : Nat :=
  match newConstitutionAfterMonths with
  | none => 60
  | some m => min m 60

theorem transitional_term_at_most_five_years (m : Option Nat) :
    transitionalTermMonths m ≤ 60 := by
  cases m <;> simp [transitionalTermMonths]; omega

/-- The transitional term can be arbitrarily short: it ends when a new Constitution enters into
force, and adopting one is in the hands of two-thirds of the MPs (Art. S(2)). -/
theorem transitional_term_can_be_cut_short (m : Nat) (h : m ≤ 60) :
    transitionalTermMonths (some m) = m := by
  simp [transitionalTermMonths]; omega

/-- **Finding: the text announces a new Constitution.** Closing point 34 is the only place that
mentions "a new Constitution" (új Alkotmány). The text does not say what that is or how it comes
about; Art. S only knows the adoption of "an Alaptörvény" (Fundamental Law) by two-thirds of all
MPs. -/
theorem new_constitution_mentioned_once :
    Census.newConstitutionMentions = [⟨3, 34, 0, 0⟩] := by decide +kernel

/-- If the deadlines are kept, the Speaker acts as head of state for at most 38 days after the
mandate ended: election within 30 days (Art. 11(1)), taking office on the eighth day after the
result is announced (Art. 11(6)). -/
theorem interregnum_at_most_38_days (electedOnDay inOfficeOnDay : Nat)
    (h1 : electedOnDay ≤ 30) (h2 : inOfficeOnDay = electedOnDay + 8) : inOfficeOnDay ≤ 38 := by
  omega

/-- During that time the Speaker holds every power of the President (Art. 14(1)). -/
theorem speaker_acts_in_the_interregnum :
    actingHead .literal ⟨false, false, false, true⟩ = some .speaker := by decide

/-! ## Does the second round need a quorum? -/

/-- Art. 11(4) says the second round is decided "regardless of the number of those taking part in
the vote". Art. 5(5) says Parliament has a quorum only if more than half of the MPs are present.
The text does not say which gives way. -/
inductive Round2Reading | quorumStillApplies | noQuorumNeeded
deriving Repr, DecidableEq

def round2Valid (r : Round2Reading) (seats present : Nat) : Bool :=
  match r with
  | .quorumStillApplies => quorate ⟨seats, present, 0⟩
  | .noQuorumNeeded => true

/-- **Finding.** With 60 of 199 MPs in the chamber, the second round elects a President on one
reading and is void on the other. -/
theorem round2_quorum_is_open :
    round2Valid .noQuorumNeeded 199 60 = true ∧ round2Valid .quorumStillApplies 199 60 = false := by
  decide

end FL.President
