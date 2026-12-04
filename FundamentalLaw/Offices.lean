import FundamentalLaw.Thresholds

/-!
# The offices: who fills them, for how long, and what happens when they are empty

One table for every office the Fundamental Law itself fills. Sources:

* President of the Republic: Art. 10–11, 14.
* Prime Minister: Art. 16(3)–(4), 20(2)h, 22; ministers: Art. 16(7), 9(4)c, 22(4).
* Speaker: Art. 5(2), 14(3).
* Constitutional Court members and its President: Art. 24(8).
* President of the Kúria: Art. 26(3); President of the National Office for the Judiciary (OBH):
  Art. 25(6); professional judges: Art. 26(2), 9(3)k.
* Prosecutor General: Art. 29(4), 9(3)j.
* Commissioner for Fundamental Rights and deputies: Art. 30(3), 9(3)j.
* President of the State Audit Office: Art. 43(2).
* President and vice-presidents of the National Asset Recovery and Protection Office: Art. 42(4).
* Governor of the National Bank: Art. 41(3), 9(4)c; President of the Fiscal Council: Art. 44(4),
  9(3)k.
* Head of an autonomous regulatory organ: Art. 23(2).
* MPs: Art. 2, XXIII(2); mayors: Art. 35.

`none` in a field means that the Fundamental Law is silent; a cardinal law may say more.
-/

namespace FL.Offices

open FL

inductive Office
  | president | primeMinister | minister | speaker
  | ccMember | ccPresident | curiaPresident | obhPresident | judge
  | prosecutorGeneral | ombudsman | ombudsmanDeputy
  | auditOfficePresident | assetOfficeHead
  | mnbGovernor | fiscalCouncilPresident | regulatorHead
  | mp | mayor
deriving Repr, DecidableEq

def Office.all : List Office :=
  [.president, .primeMinister, .minister, .speaker, .ccMember, .ccPresident, .curiaPresident,
   .obhPresident, .judge, .prosecutorGeneral, .ombudsman, .ombudsmanDeputy,
   .auditOfficePresident, .assetOfficeHead, .mnbGovernor, .fiscalCouncilPresident,
   .regulatorHead, .mp, .mayor]

theorem Office.all_complete (o : Office) : o ∈ Office.all := by cases o <;> decide

inductive Selection
  | parliament (d : Decision)       -- elected by Parliament
  | presidentAlone                  -- appointed by the President, no countersignature
  | presidentCountersigned          -- appointed by the President, countersigned (Art. 9(5))
  | primeMinister                   -- appointed by the Prime Minister
  | peers                           -- elected by the body's own members
  | voters                          -- elected directly
deriving Repr, DecidableEq

/-- Who must propose the person before the selecting body can act. -/
inductive Proposer
  | president        -- only the President's nominee can be voted on
  | primeMinister
  | fifthOfMPs       -- Art. 11(2)
  | unspecified      -- the Fundamental Law names no proposer
deriving Repr, DecidableEq

inductive Renewal | banned | once | unlimited | silent | otherLimit
deriving Repr, DecidableEq

/-- Who exercises the office when it is vacant, according to the Fundamental Law. -/
inductive StandIn
  | speaker            -- Art. 14(1)
  | caretakerOrDeputy  -- Art. 22
  | incumbentStays     -- Art. 35(3)
  | deputySpeaker      -- Art. 14(3), only while the Speaker acts as head of state
  | notInFundamentalLaw
deriving Repr, DecidableEq

structure Rules where
  selection : Selection
  proposer : Proposer
  termYears : Option Nat
  renewal : Renewal
  minAge : Option Nat
  maxAge : Option Nat
  standIn : StandIn
deriving Repr, DecidableEq

def rules : Office → Rules
  | .president => ⟨.parliament .electPresidentRound1, .fifthOfMPs, some 5, .once, some 35, none, .speaker⟩
  | .primeMinister => ⟨.parliament .electPrimeMinister, .president, none, .otherLimit, none, none, .caretakerOrDeputy⟩
  | .minister => ⟨.presidentCountersigned, .primeMinister, none, .silent, none, none, .caretakerOrDeputy⟩
  | .speaker => ⟨.parliament .electSpeaker, .unspecified, none, .silent, none, none, .deputySpeaker⟩
  | .ccMember => ⟨.parliament .electConstitutionalJudge, .unspecified, some 9, .banned, none, some 70, .notInFundamentalLaw⟩
  | .ccPresident => ⟨.peers, .unspecified, some 3, .unlimited, none, some 70, .notInFundamentalLaw⟩
  | .curiaPresident => ⟨.parliament .electCuriaPresident, .president, some 6, .banned, none, none, .notInFundamentalLaw⟩
  | .obhPresident => ⟨.parliament .electOBHPresident, .president, some 6, .banned, none, none, .notInFundamentalLaw⟩
  | .judge => ⟨.presidentAlone, .unspecified, none, .silent, some 35, some 70, .notInFundamentalLaw⟩
  | .prosecutorGeneral => ⟨.parliament .electProsecutorGeneral, .president, some 9, .silent, none, none, .notInFundamentalLaw⟩
  | .ombudsman => ⟨.parliament .electOmbudsman, .president, some 6, .silent, none, none, .notInFundamentalLaw⟩
  | .ombudsmanDeputy => ⟨.parliament .electOmbudsman, .unspecified, some 6, .silent, none, none, .notInFundamentalLaw⟩
  | .auditOfficePresident => ⟨.parliament .electAuditOfficePresident, .unspecified, some 12, .silent, none, none, .notInFundamentalLaw⟩
  | .assetOfficeHead => ⟨.parliament .electAssetOfficeHead, .unspecified, some 6, .silent, none, none, .notInFundamentalLaw⟩
  | .mnbGovernor => ⟨.presidentCountersigned, .unspecified, some 6, .silent, none, none, .notInFundamentalLaw⟩
  | .fiscalCouncilPresident => ⟨.presidentAlone, .unspecified, some 6, .silent, none, none, .notInFundamentalLaw⟩
  | .regulatorHead => ⟨.primeMinister, .unspecified, none, .silent, none, none, .notInFundamentalLaw⟩
  | .mp => ⟨.voters, .unspecified, some 4, .otherLimit, none, none, .notInFundamentalLaw⟩
  | .mayor => ⟨.voters, .unspecified, some 5, .silent, none, none, .incumbentStays⟩

/-- The majority Parliament needs for an office it elects. -/
def parliamentMajority (o : Office) : Option Majority :=
  match (rules o).selection with
  | .parliament d => some d.requires
  | _ => none

/-! ## The two-thirds offices -/

def twoThirdsOffices : List Office :=
  Office.all.filter fun o => parliamentMajority o == some .twoThirdsAll

/-- Nine offices are filled by two-thirds of all MPs. -/
theorem two_thirds_offices :
    twoThirdsOffices = [.president, .ccMember, .curiaPresident, .obhPresident,
      .prosecutorGeneral, .ombudsman, .ombudsmanDeputy, .auditOfficePresident,
      .assetOfficeHead] := by decide

/-- **Finding: eight offices can be left empty by a third of Parliament, and the Fundamental Law
names no stand-in for any of them.** Only the presidency has a fallback (a second round by
plurality, Art. 11(4), and the Speaker, Art. 14(1)). -/
theorem blockable_offices_have_no_stand_in :
    (twoThirdsOffices.filter fun o => (rules o).standIn == .notInFundamentalLaw) =
      [.ccMember, .curiaPresident, .obhPresident, .prosecutorGeneral, .ombudsman,
       .ombudsmanDeputy, .auditOfficePresident, .assetOfficeHead] := by decide

/-- For each of them, 67 of 199 MPs who attend and vote no are enough to block the election. -/
theorem third_blocks_two_thirds_office (o : Office) (ho : o ∈ twoThirdsOffices) (v : Vote)
    (hs : v.seats = 199) (hv : v.WF) (hbloc : v.yes + 67 ≤ v.present) :
    ∃ d, (rules o).selection = .parliament d ∧ d.passes v = false := by
  have hblock := (blocks_twoThirdsAll_iff 199 67 (by decide) (by decide)).2 (by decide) v hs hv hbloc
  rw [two_thirds_offices] at ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with h | h | h | h | h | h | h | h | h <;> subst h <;>
    exact ⟨_, rfl, by simpa [Decision.passes, Decision.requires] using hblock⟩

/-! ## The President as gatekeeper -/

def presidentNominates : List Office :=
  Office.all.filter fun o => (rules o).proposer == .president

/-- **For five offices Parliament can only vote on the President's nominee**: the Prime Minister,
the Presidents of the Kúria and of the OBH, the Prosecutor General and the Commissioner for
Fundamental Rights (Art. 9(3)j). Deadlines for the nomination exist only for the Prime Minister
(Art. 16(5)–(6)). -/
theorem president_gatekeeps :
    presidentNominates = [.primeMinister, .curiaPresident, .obhPresident, .prosecutorGeneral,
      .ombudsman] := by decide

/-- Four of the five need two-thirds of all MPs on top: a double lock of President and
supermajority. -/
theorem double_lock :
    (presidentNominates.filter fun o => parliamentMajority o == some .twoThirdsAll) =
      [.curiaPresident, .obhPresident, .prosecutorGeneral, .ombudsman] := by decide

/-- While the presidency is vacant the Speaker exercises all of the President's powers
(Art. 14(1)), nominations included, and the Speaker is elected by a simple majority. -/
theorem acting_president_is_a_simple_majority_office :
    (rules .president).standIn = .speaker ∧ parliamentMajority .speaker = some .simple := by
  decide

/-! ## Terms against Parliament's four years -/

/-- How many later general elections an officeholder is certain to see out, with elections every
four years and a term of `t` years starting at any point in a Parliament's life. -/
def electionsOutlasted (t : Nat) : Nat := (t - 1) / 4

/-- **Every fixed term in the table outlasts the Parliament that granted it.** All are longer than
four years, so an officeholder elected by one two-thirds majority serves under the next
Parliament whatever its composition. -/
theorem every_fixed_term_outlasts_parliament (o : Office) (t : Nat)
    (ho : parliamentMajority o = some .twoThirdsAll) (ht : (rules o).termYears = some t) :
    4 < t := by
  cases o <;> simp_all [parliamentMajority, rules, Decision.requires] <;> omega

/-- The President of the State Audit Office, the Prosecutor General and the members of the
Constitutional Court are certain to serve through two later general elections. -/
theorem long_terms :
    electionsOutlasted 12 = 2 ∧ electionsOutlasted 9 = 2 ∧ electionsOutlasted 6 = 1 ∧
    electionsOutlasted 5 = 1 := by decide

/-! ## Re-election and age -/

/-- Re-election is banned for three offices (Constitutional Court member, Presidents of the Kúria
and of the OBH) and capped for three (President: once; Prime Minister: eight years in total;
MP: three elections or twelve years). -/
theorem renewal_census :
    (Office.all.filter fun o => (rules o).renewal == .banned) =
      [.ccMember, .curiaPresident, .obhPresident] ∧
    (Office.all.filter fun o => (rules o).renewal == .once || (rules o).renewal == .otherLimit) =
      [.president, .primeMinister, .mp] := by decide

/-- **Finding: for five long-term offices filled by two-thirds the text is silent on
re-election**: the Prosecutor General (9 years), the State Audit Office President (12 years), the
Commissioner for Fundamental Rights and deputies, and the head of the Asset Recovery Office. -/
theorem silent_on_reelection :
    (twoThirdsOffices.filter fun o => (rules o).renewal == .silent) =
      [.prosecutorGeneral, .ombudsman, .ombudsmanDeputy, .auditOfficePresident,
       .assetOfficeHead] := by decide

/-- The only minimum age is 35 (the President, and judges on appointment, Art. 10(2), 26(2));
the only maximum age is 70 (Constitutional Court, judges). The Prime Minister, ministers, MPs and
the other officeholders have no age rule in the text. -/
theorem age_rules :
    (Office.all.filter fun o => (rules o).minAge.isSome) =
      [.president, .judge] ∧
    (Office.all.filter fun o => (rules o).maxAge.isSome) = [.ccMember, .ccPresident, .judge] := by
  decide

/-! ## Who fills an empty chair -/

/-- Only five offices have a stand-in named in the Fundamental Law. -/
theorem offices_with_stand_in :
    (Office.all.filter fun o => (rules o).standIn != .notInFundamentalLaw) =
      [.president, .primeMinister, .minister, .speaker, .mayor] := by decide

/-- The offices one person or body controls without Parliament: the President alone appoints
judges and the Fiscal Council's President; with a Government countersignature, ministers and the
Governor of the National Bank; the Prime Minister appoints the regulators' heads. -/
theorem appointments_without_parliament :
    (Office.all.filter fun o => (rules o).selection == .presidentAlone) =
      [.judge, .fiscalCouncilPresident] ∧
    (Office.all.filter fun o => (rules o).selection == .presidentCountersigned) =
      [.minister, .mnbGovernor] ∧
    (Office.all.filter fun o => (rules o).selection == .primeMinister) = [.regulatorHead] := by
  decide

end FL.Offices
