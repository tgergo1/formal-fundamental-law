import FundamentalLaw.Offices

/-!
# Deadlines and duties: what happens when they are missed?

The Fundamental Law sets many deadlines. For each one this file records who owes the act, the
deadline, and what the **text itself** says follows if it is missed. A legal duty is still a duty
when the text names no consequence; the point is to see which duties are self-enforcing and which
depend on good faith or on a general remedy.

General remedies in the text: against the President, removal for an intentional breach of the
Fundamental Law (Art. 13: two-thirds of all MPs, then the Constitutional Court); against the
Government, a vote of no confidence (Art. 21). The text names no remedy against the Speaker or
against the Constitutional Court.
-/

namespace FL.Duties

open FL

inductive Duty
  | conveneConstituentSitting   -- 3(1): President, within 30 days of the election
  | electNewParliament          -- 3(6): within 90 days of dissolution
  | speakerSignsLaw             -- 6(3): 5 days
  | presidentSignsLaw           -- 6(3): 5 days
  | courtPreliminaryReview      -- 6(6): 30 days (6(8): 10 days on a repeat)
  | electPresident              -- 11(1): 30–60 days before expiry, or within 30 days of a vacancy
  | finishPresidentialVote      -- 11(5): two consecutive days
  | proposePrimeMinister        -- 16(5)b, 16(6): 15 days
  | electPrimeMinister          -- 3(3)a: 40 days from the first proposal
  | decideConfidence            -- 21(5): between 3 and 8 days
  | courtJudicialReferral       -- 24(2)b: 90 days
  | courtAmendmentReview        -- 24(6): 30 days
  | speakerSignsAmendment       -- S(3): 5 days
  | presidentSignsAmendment     -- S(3): 5 days
  | adoptBudgetByNewYear        -- 36(7)
  | adoptBudgetByMarch31        -- 3(3)b
  | endEmergencyAfter30Days     -- 50(3)
  | endDangerAfter30Days        -- 51(2)
  | endPreDeclarationDecrees    -- 54(3): 60 days
  | electParliamentAfterWar     -- 55(1): within 90 days of the end of the state of war
deriving Repr, DecidableEq

def Duty.all : List Duty :=
  [.conveneConstituentSitting, .electNewParliament, .speakerSignsLaw, .presidentSignsLaw,
   .courtPreliminaryReview, .electPresident, .finishPresidentialVote, .proposePrimeMinister,
   .electPrimeMinister, .decideConfidence, .courtJudicialReferral, .courtAmendmentReview,
   .speakerSignsAmendment, .presidentSignsAmendment, .adoptBudgetByNewYear,
   .adoptBudgetByMarch31, .endEmergencyAfter30Days, .endDangerAfter30Days,
   .endPreDeclarationDecrees, .electParliamentAfterWar]

def owedBy : Duty → Actor
  | .conveneConstituentSitting | .presidentSignsLaw | .proposePrimeMinister
  | .presidentSignsAmendment | .electNewParliament | .electParliamentAfterWar => .president
  | .speakerSignsLaw | .speakerSignsAmendment => .speaker
  | .courtPreliminaryReview | .courtJudicialReferral | .courtAmendmentReview =>
      .constitutionalCourt
  | .electPresident | .finishPresidentialVote | .electPrimeMinister | .decideConfidence
  | .adoptBudgetByNewYear | .adoptBudgetByMarch31 | .endEmergencyAfter30Days => .parliament
  | .endDangerAfter30Days | .endPreDeclarationDecrees => .government

def deadlineDays : Duty → Option Nat
  | .conveneConstituentSitting => some 30
  | .electNewParliament => some 90
  | .speakerSignsLaw | .presidentSignsLaw | .speakerSignsAmendment
  | .presidentSignsAmendment => some 5
  | .courtPreliminaryReview | .courtAmendmentReview => some 30
  | .electPresident => some 30
  | .finishPresidentialVote => some 2
  | .proposePrimeMinister => some 15
  | .electPrimeMinister => some 40
  | .decideConfidence => some 8
  | .courtJudicialReferral => some 90
  | .adoptBudgetByNewYear | .adoptBudgetByMarch31 => none   -- calendar dates
  | .endEmergencyAfter30Days | .endDangerAfter30Days => some 30
  | .endPreDeclarationDecrees => some 60
  | .electParliamentAfterWar => some 90

/-- What the text says happens when the deadline passes. -/
inductive IfMissed
  /-- The legal effect ends by itself; nobody has to act. -/
  | lapsesAutomatically
  /-- The text hands someone a power or names who acts in the meantime. -/
  | textProvidesAnswer
  /-- The text says nothing. -/
  | nothing
deriving Repr, DecidableEq

def ifMissed : Duty → IfMissed
  | .endEmergencyAfter30Days | .endDangerAfter30Days | .endPreDeclarationDecrees =>
      .lapsesAutomatically
  | .electPrimeMinister => .textProvidesAnswer    -- 3(3)a: the President may dissolve
  | .adoptBudgetByMarch31 => .textProvidesAnswer  -- 3(3)b: the President may dissolve
  | .adoptBudgetByNewYear => .textProvidesAnswer  -- 36(7): pro rata spending
  | .electPresident => .textProvidesAnswer        -- 14(1): the Speaker acts
  | _ => .nothing

/-- **Thirteen of the twenty deadlines have no consequence in the text.** -/
theorem deadlines_without_consequence :
    (Duty.all.filter fun d => ifMissed d == .nothing) =
      [.conveneConstituentSitting, .electNewParliament, .speakerSignsLaw, .presidentSignsLaw,
       .courtPreliminaryReview, .finishPresidentialVote, .proposePrimeMinister,
       .decideConfidence, .courtJudicialReferral, .courtAmendmentReview,
       .speakerSignsAmendment, .presidentSignsAmendment, .electParliamentAfterWar] := by decide

/-- Only the three time limits of the special legal order enforce themselves. -/
theorem self_enforcing :
    (Duty.all.filter fun d => ifMissed d == .lapsesAutomatically) =
      [.endEmergencyAfter30Days, .endDangerAfter30Days, .endPreDeclarationDecrees] := by decide

/-- Whose unsanctioned duties are they? Six are the President's, two the Speaker's, three the
Constitutional Court's and two Parliament's. -/
theorem unsanctioned_by_actor :
    ((Duty.all.filter fun d => ifMissed d == .nothing).filter (owedBy · == .president)).length = 6 ∧
    ((Duty.all.filter fun d => ifMissed d == .nothing).filter (owedBy · == .speaker)).length = 2 ∧
    ((Duty.all.filter fun d => ifMissed d == .nothing).filter
      (owedBy · == .constitutionalCourt)).length = 3 ∧
    ((Duty.all.filter fun d => ifMissed d == .nothing).filter (owedBy · == .parliament)).length = 2
    := by decide

/-! ## The pocket veto and its two cures -/

/-- The remedies the text offers against a President who does not act. -/
inductive Remedy
  /-- Art. 13: removal for an intentional breach, started by two-thirds of all MPs. -/
  | removal
  /-- Art. 14(1)–(2): Parliament finds the President temporarily impeded, and the Speaker acts. -/
  | impedimentFinding
deriving Repr, DecidableEq

def Remedy.decision : Remedy → Decision
  | .removal => .startImpeachment
  | .impedimentFinding => .findImpediment

/-- **Finding: an unlawful pocket veto is cured by two-thirds, or by a contested shortcut.** If a
President simply does not sign a law, the text's own remedy is removal, which a third of
Parliament can block. A bare majority has only the route of declaring the President "temporarily
impeded" so that the Speaker signs; whether a refusal to sign is an "impediment" is a question
the text leaves to Parliament itself. -/
theorem pocket_veto_cures :
    ifMissed .presidentSignsLaw = .nothing ∧
    Remedy.removal.decision.requires = .twoThirdsAll ∧
    Remedy.impedimentFinding.decision.requires = .simple ∧
    Remedy.removal.decision.passes ⟨199, 199, 132⟩ = false ∧
    Remedy.impedimentFinding.decision.passes ⟨199, 199, 100⟩ = true := by decide

/-- **Finding: a new Parliament depends on the President convening it.** Parliament's mandate runs
until the next Parliament's constituent sitting (Art. 3(1)), and only the President convenes that
sitting. The text names no one else and no automatic date, so if the sitting is not convened the
old Parliament and the old Government (Art. 20(2)a) stay in office. -/
theorem constituent_sitting_has_no_fallback :
    owedBy .conveneConstituentSitting = .president ∧
    ifMissed .conveneConstituentSitting = .nothing := by decide

end FL.Duties
