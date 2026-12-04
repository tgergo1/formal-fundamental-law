import FundamentalLaw.TextAudit

/-!
# The President's powers and the countersignature (Art. 9, 3, 6, S, 16, 56)

* Art. 9(3): powers the President exercises alone (a–n).
* Art. 9(4): powers that need the countersignature of a member of the Government (a–j); a statute
  may exempt a decision that a statute assigned to the President (9(5)).
* Art. 9(6): the President refuses to act under 9(4)b–e if the legal conditions are missing or
  there is good reason to conclude that it would seriously disturb the democratic functioning of
  the state. Art. 9(7): the President refuses 9(4)f if it would offend the values of the
  Fundamental Law.
* Art. 9(8): a cardinal law lists the intentional crimes against children for which individual
  pardon is excluded.
-/

namespace FL.Powers

open FL

inductive Power
  -- Art. 9(3)
  | represent                 -- a
  | attendParliament          -- b
  | initiateLaw               -- c
  | initiateReferendum        -- d
  | setElectionDates          -- e
  | specialOrderDecisions     -- f (and Art. 56)
  | conveneConstituentSitting -- g
  | dissolveParliament        -- h (Art. 3(3))
  | referOrReturnLaw          -- i (Art. 6(4)–(5), S(3))
  | nominate                  -- j: Prime Minister, Kúria, OBH, Prosecutor General, Commissioner
  | appointJudges             -- k
  | appointFiscalCouncilPresident -- k
  | confirmAcademyPresidents  -- l
  | organiseOffice            -- m
  | individualPardon          -- n
  -- Art. 9(4)
  | recogniseTreaty           -- a
  | ambassadors               -- b
  | appointMinisters          -- c
  | appointMnbGovernor        -- c
  | appointRegulatorHead      -- c
  | appointProfessors         -- c
  | rectors                   -- d
  | generals                  -- e
  | decorations               -- f
  | territorialOrganisation   -- h
  | citizenshipDecisions      -- i
  | statutoryPowers           -- j
deriving Repr, DecidableEq

def Power.all : List Power :=
  [.represent, .attendParliament, .initiateLaw, .initiateReferendum, .setElectionDates,
   .specialOrderDecisions, .conveneConstituentSitting, .dissolveParliament, .referOrReturnLaw,
   .nominate, .appointJudges, .appointFiscalCouncilPresident, .confirmAcademyPresidents,
   .organiseOffice, .individualPardon, .recogniseTreaty, .ambassadors, .appointMinisters,
   .appointMnbGovernor, .appointRegulatorHead, .appointProfessors, .rectors, .generals,
   .decorations, .territorialOrganisation, .citizenshipDecisions, .statutoryPowers]

/-- Art. 9(5): everything in 9(4) needs a countersignature. -/
def needsCountersignature : Power → Bool
  | .recogniseTreaty | .ambassadors | .appointMinisters | .appointMnbGovernor
  | .appointRegulatorHead | .appointProfessors | .rectors | .generals | .decorations
  | .territorialOrganisation | .citizenshipDecisions | .statutoryPowers => true
  | _ => false

/-- Art. 9(6)–(7): the cases in which the President must refuse. -/
def presidentMayRefuse : Power → Bool
  | .ambassadors | .appointMinisters | .appointMnbGovernor | .appointRegulatorHead
  | .appointProfessors | .rectors | .generals | .decorations => true
  | _ => false

/-- **The Government cannot block any of the President's checks.** Dissolving Parliament,
referring or returning a law, nominating the Prime Minister and the four other officeholders,
appointing judges, setting election dates and special-legal-order decisions all need no
countersignature. -/
theorem checks_need_no_countersignature :
    needsCountersignature .dissolveParliament = false ∧
    needsCountersignature .referOrReturnLaw = false ∧
    needsCountersignature .nominate = false ∧
    needsCountersignature .appointJudges = false ∧
    needsCountersignature .setElectionDates = false ∧
    needsCountersignature .conveneConstituentSitting = false ∧
    needsCountersignature .specialOrderDecisions = false := by decide

/-- 15 powers are exercised alone and 12 need a countersignature. -/
theorem countersignature_census :
    (Power.all.filter fun p => !needsCountersignature p).length = 15 ∧
    (Power.all.filter needsCountersignature).length = 12 := by decide

/-- **Individual pardon is the President's alone.** It sits in Art. 9(3)n, so no countersignature
is needed, and the slot it would occupy among the countersigned powers, Art. 9(4)g, is empty in
the current text. The only limit is the list of crimes against children in a cardinal law
(Art. 9(8)). -/
theorem pardon_needs_no_countersignature :
    needsCountersignature .individualPardon = false ∧
    TextAudit.found ⟨2, 9, 3, 14⟩ = true ∧ TextAudit.live ⟨2, 9, 4, 7⟩ = false := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- The President may refuse only countersigned acts; for the powers exercised alone there is
nothing to refuse, and for treaties, territorial and citizenship decisions and statutory powers the
text gives no ground of refusal. -/
theorem refusal_only_for_countersigned (p : Power) (h : presidentMayRefuse p = true) :
    needsCountersignature p = true := by
  cases p <;> simp_all [presidentMayRefuse, needsCountersignature]

/-! ## Forming a Government never deadlocks on the countersignature

Ministers are appointed by the President on the Prime Minister's proposal (Art. 16(7)) with a
countersignature by a member of the Government (Art. 9(4)c, 9(5)). The members of the Government
are the Prime Minister and the ministers (Art. 16(1)); the Prime Minister takes office on election
(Art. 16(4)). -/

structure GovernmentState where
  primeMinisterInOffice : Bool
  ministers : Nat
deriving Repr, DecidableEq

def membersAvailable (g : GovernmentState) : Nat :=
  (if g.primeMinisterInOffice then 1 else 0) + g.ministers

def canAppointMinister (g : GovernmentState) : Bool := decide (0 < membersAvailable g)

/-- As soon as a Prime Minister is elected there is someone to countersign the first minister's
appointment. -/
theorem first_minister_can_be_appointed :
    canAppointMinister ⟨true, 0⟩ = true := by decide

/-- With no Prime Minister and no minister, nobody could countersign; Art. 22 prevents that state
by keeping the outgoing Government in office as a caretaker. -/
theorem empty_government_would_deadlock : canAppointMinister ⟨false, 0⟩ = false := by decide

end FL.Powers
