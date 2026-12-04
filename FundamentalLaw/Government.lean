import FundamentalLaw.Thresholds

/-!
# The Government and the Prime Minister (Art. 16, 20–22, 3(3))

* Art. 16(3): Parliament elects the PM on the President's proposal; nobody who has held the office
  for a total of at least eight years (counting from 2 May 1990) may be elected.
* Art. 16(4): election needs more than half of all MPs.
* Art. 16(5)–(6): deadlines for the President's proposal, by reason the previous PM's mandate ended.
* Art. 20(2): the PM's mandate ends (a) when a new Parliament convenes, (b) on a constructive
  no-confidence vote, (c) on losing a confidence vote, (d) resignation, (e) death,
  (f) incompatibility, (g) loss of eligibility, (h) having held office for a total of eight years.
* Art. 21: constructive no-confidence (a fifth of MPs table it naming a successor; more than half
  of all MPs adopt it, which also elects the successor); confidence votes.
* Art. 22(2)–(3): who runs the government in the meantime.
* Art. 3(3)a: the President may dissolve Parliament if no PM is elected within 40 days of the
  first proposal.
-/

namespace FL.Government

open FL

/-- Art. 20(2) a–h. -/
inductive EndReason
  | newParliament      -- a
  | constructiveNoConfidence -- b
  | lostConfidenceVote -- c
  | resignation        -- d
  | death              -- e
  | incompatibility    -- f
  | ineligibility      -- g
  | eightYearLimit     -- h
deriving Repr, DecidableEq

/-- Art. 16(5)–(6): the deadline (in days) for the President's proposal of a new PM.
`none` means the text sets none. Under (b) a successor is elected at once (Art. 21(2)),
so no proposal is needed; we record 0. -/
def proposalDeadline : EndReason → Option Nat
  | .newParliament => some 0          -- 16(5)a: at the constituent sitting
  | .constructiveNoConfidence => some 0 -- 21(2): successor elected in the same vote
  | .lostConfidenceVote => some 15    -- 16(5)b
  | .resignation => some 15           -- 16(5)b
  | .death => some 15                 -- 16(5)b
  | .incompatibility => some 15       -- 16(5)b
  | .ineligibility => some 15         -- 16(5)b
  | .eightYearLimit => none           -- not listed in 16(5)

/-- Who exercises the PM's powers until a successor is elected (Art. 21(2), 22(2)–(3)). -/
inductive Interim
  | newPrimeMinister   -- 21(2)
  | caretakerPM        -- 22(2): the outgoing PM, with limits
  | deputyPM           -- 22(3): the (first) deputy PM, with the same limits
  | unspecified
deriving Repr, DecidableEq

def interim : EndReason → Interim
  | .constructiveNoConfidence => .newPrimeMinister
  | .newParliament | .resignation => .caretakerPM
  | .death | .incompatibility | .ineligibility | .lostConfidenceVote => .deputyPM
  | .eightYearLimit => .unspecified

/-- Every ending listed in Art. 20(2)(a)–(g) has an interim PM and a proposal deadline. -/
theorem covered_cases (r : EndReason) (h : r ≠ .eightYearLimit) :
    interim r ≠ .unspecified ∧ (proposalDeadline r).isSome = true := by
  cases r <;> simp_all [interim, proposalDeadline]

/-- **Finding: the eight-year limit was added without its knock-on rules.** When a PM's
mandate ends under Art. 20(2)h, neither Art. 22 (who acts in the meantime) nor Art. 16(5)
(when the President must propose a successor) names that case. One can argue it is covered by
(g), loss of eligibility, but the text lists (h) separately. Art. 22(1) still keeps the
Government as a caretaker, so the gap is about who leads it. -/
theorem eight_year_limit_gap :
    interim .eightYearLimit = .unspecified ∧ proposalDeadline .eightYearLimit = none := by decide

/-- Art. 16(3), 20(2)h: cumulative tenure since 2 May 1990, counted in whole months. -/
def mayBeElected (monthsServedSince1990 : Nat) : Bool := decide (monthsServedSince1990 < 8 * 12)

/-- **Constructive no-confidence never leaves a vacuum**: the same vote that removes the PM
elects the successor (Art. 21(2)), and needs the same majority as a normal PM election. -/
theorem no_confidence_same_majority_as_election :
    Decision.noConfidence.requires = Decision.electPrimeMinister.requires ∧
    interim .constructiveNoConfidence = .newPrimeMinister := by decide

/-- A no-confidence motion needs a fifth of MPs to table (Art. 21(1)) and more than half of all
MPs to pass: 40 and 100 of 199. -/
def canTableNoConfidence (seats signers : Nat) : Bool := decide (seats ≤ 5 * signers)

theorem no_confidence_199 :
    canTableNoConfidence 199 40 = true ∧ canTableNoConfidence 199 39 = false ∧
    Decision.noConfidence.passes ⟨199, 199, 100⟩ = true ∧
    Decision.noConfidence.passes ⟨199, 199, 99⟩ = false := by decide

/-! ## Dissolution by the President (Art. 3(3)–(5), 55(1)) -/

structure DissolutionState where
  daysSinceFirstPMProposal : Option Nat  -- `none`: no PM vacancy pending
  pmElected : Bool
  afterMarch31WithoutBudget : Bool
  budgetAdopted : Bool
  warOrEmergency : Bool                  -- Art. 55(1)
deriving Repr, DecidableEq

/-- The only cases in which the President may dissolve Parliament. -/
def presidentMayDissolve (s : DissolutionState) : Bool :=
  !s.warOrEmergency &&
  (((match s.daysSinceFirstPMProposal with | some d => decide (40 < d) | none => false)
      && !s.pmElected) ||
   (s.afterMarch31WithoutBudget && !s.budgetAdopted))

/-- **The President has no discretionary power of dissolution.** -/
theorem dissolution_only_on_triggers (s : DissolutionState) (h : presidentMayDissolve s = true) :
    s.warOrEmergency = false ∧
    ((∃ d, s.daysSinceFirstPMProposal = some d ∧ 40 < d ∧ s.pmElected = false) ∨
     (s.afterMarch31WithoutBudget = true ∧ s.budgetAdopted = false)) := by
  obtain ⟨d, p, a, b, w⟩ := s
  cases w <;> cases d <;> simp_all [presidentMayDissolve]

/-! ## Forming a Government: the President's monopoly of proposal (Art. 16(3)–(6), 3(3)a)

Parliament can only vote on the person the President proposes. If a proposal fails, the President
makes a new one within 15 days. If no Prime Minister is elected within 40 days of the first
proposal, the President may dissolve Parliament. -/

/-- One proposal: the day it was made (counted from the first proposal) and whether more than
half of all MPs voted for the nominee. -/
structure Proposal (C : Type) where
  day : Nat
  nominee : C
  elected : Bool

inductive FormationOutcome (C : Type)
  | primeMinister (c : C)
  | presidentMayDissolve
  | pending

/-- The outcome of a formation attempt as of `today`. -/
def formation {C : Type} (today : Nat) : List (Proposal C) → FormationOutcome C
  | [] => if 40 < today then .presidentMayDissolve else .pending
  | p :: rest => if p.elected then .primeMinister p.nominee else formation today rest

/-- The proposals respect the 15-day rule of Art. 16(6). -/
def deadlinesKept {C : Type} : Nat → List (Proposal C) → Bool
  | _, [] => true
  | prev, p :: rest => decide (p.day ≤ prev + 15) && deadlinesKept p.day rest

/-- **Parliament cannot choose the Prime Minister on its own.** Whoever is elected in a formation
round is one of the President's nominees. -/
theorem prime_minister_is_a_nominee {C : Type} (today : Nat) (ps : List (Proposal C)) (c : C)
    (h : formation today ps = .primeMinister c) : ∃ p ∈ ps, p.nominee = c := by
  induction ps with
  | nil => simp only [formation] at h; split at h <;> cases h
  | cons p rest ih =>
    simp only [formation] at h
    split at h
    · cases h; exact ⟨p, by simp, rfl⟩
    · obtain ⟨q, hq, hc⟩ := ih h; exact ⟨q, by simp [hq], hc⟩

/-- **Finding: the President can force a new election after any election.** If there is a
candidate Parliament will not elect, the President can propose that candidate on days 0, 15 and
30, keeping every deadline, and on day 41 holds the right to dissolve Parliament. Parliament's
only defence is to elect one of the nominees; it has no way to put its own candidate to a vote in
a formation round. While the presidency is vacant, this power is the Speaker's (Art. 14(1)). -/
theorem president_can_force_dissolution {C : Type} (unacceptable : C) :
    let ps : List (Proposal C) :=
      [⟨0, unacceptable, false⟩, ⟨15, unacceptable, false⟩, ⟨30, unacceptable, false⟩]
    deadlinesKept 0 ps = true ∧
    (match formation 41 ps with | .presidentMayDissolve => True | _ => False) := by
  refine ⟨by simp [deadlinesKept], ?_⟩
  simp [formation]

/-- The dissolution right is real: it matches the trigger of Art. 3(3)a. -/
theorem forced_dissolution_is_lawful :
    presidentMayDissolve
      { daysSinceFirstPMProposal := some 41, pmElected := false,
        afterMarch31WithoutBudget := false, budgetAdopted := true,
        warOrEmergency := false } = true := by decide

/-- A constructive vote of no confidence (Art. 21) is the only route by which Parliament itself
names the Prime Minister: a fifth of the MPs table it and more than half of all MPs carry it. -/
theorem parliament_names_pm_only_by_no_confidence :
    interim .constructiveNoConfidence = .newPrimeMinister ∧
    Decision.noConfidence.requires = .absolute ∧ canTableNoConfidence 199 40 = true := by decide

/-! ## The eight-year limit in time (Art. 16(3), 20(2)h) -/

/-- Months a Prime Minister with `served` months of earlier tenure can still serve. -/
def monthsLeft (served : Nat) : Nat := 96 - served

/-- A Prime Minister elected with earlier service reaches the limit in mid-term: the mandate ends
by operation of law, with no vote of Parliament, and the gap of `eight_year_limit_gap` opens. -/
theorem limit_can_fall_mid_term :
    mayBeElected 60 = true ∧ monthsLeft 60 = 36 ∧ 36 < 48 := by decide

/-- Nobody who has reached the limit can be elected again, so the limit is absolute: no sequence
of mandates gives more than 96 months in total. -/
theorem no_tenure_beyond_eight_years (served : Nat) (h : mayBeElected served = true) :
    served + monthsLeft served = 96 := by
  simp [mayBeElected] at h; simp [monthsLeft]; omega

end FL.Government
