import FundamentalLaw.Generated.Census

/-!
# Basic vocabulary: votes, majorities and decision types

Source: Magyarország Alaptörvénye (Fundamental Law of Hungary), consolidated text in
force from 1 October 2026, Nemzeti Jogszabálytár (njt.hu), `2011-4301-02-00`.
Article numbers below refer to that text ("Art. S(2)" = Article S, paragraph 2).

The Fundamental Law never fixes the number of MPs (that is in a cardinal law), so the
size of Parliament is always a parameter `seats`. Examples use 199, the current size.
-/

namespace FL

/-- One recorded vote of Parliament: number of MPs (`seats`), MPs present, MPs voting yes. -/
structure Vote where
  seats : Nat
  present : Nat
  yes : Nat
deriving Repr, DecidableEq

/-- A physically possible vote: nobody votes without being present, nobody is present
without holding a seat. -/
def Vote.WF (v : Vote) : Prop := v.yes ≤ v.present ∧ v.present ≤ v.seats

/-- Art. 5(5): Parliament has a quorum when more than half of the MPs are present. -/
def quorate (v : Vote) : Bool := v.seats < 2 * v.present

/-- The four majority types used in the Fundamental Law. -/
inductive Majority
  /-- Art. 5(6): more than half of the MPs present (default rule). Art. 5(6) also lets the
  standing orders require a qualified majority for some decisions; the model uses the
  constitutional floor. -/
  | simple
  /-- "az országgyűlési képviselők több mint a felének szavazata": more than half of all MPs
  (Art. 16(4), 21(2), 21(3)). -/
  | absolute
  /-- "a jelen lévő országgyűlési képviselők kétharmadának szavazata": two-thirds of the MPs
  present (Art. T(4), 4(4), 5(7), 12(4), 20(4), 51(4), 53(1)b). -/
  | twoThirdsPresent
  /-- "az országgyűlési képviselők kétharmadának szavazata": two-thirds of all MPs
  (Art. S(2), 1(3), 5(1), 11(3), 13(3), 24(8), 25(6), 49(2), 50(2), 50(3)). -/
  | twoThirdsAll
deriving Repr, DecidableEq

/-- The numeric code used for majorities in the generated census of the text. -/
def Majority.code : Majority → Nat
  | .simple => 0 | .absolute => 1 | .twoThirdsPresent => 2 | .twoThirdsAll => 3

/-- Whether a vote meets a majority. Every decision needs a quorum (Art. 5(5));
"two-thirds" means at least two-thirds. -/
def Majority.passes : Majority → Vote → Bool
  | .simple,           v => quorate v && decide (v.present < 2 * v.yes)
  | .absolute,         v => quorate v && decide (v.seats < 2 * v.yes)
  | .twoThirdsPresent, v => quorate v && decide (2 * v.present ≤ 3 * v.yes)
  | .twoThirdsAll,     v => quorate v && decide (2 * v.seats ≤ 3 * v.yes)

/-- Decisions of Parliament. The first group has a threshold fixed by the Fundamental Law
itself; the second group has none, so the default rule of Art. 5(6) applies. -/
inductive Decision
  /-- Art. S(2): adopting or amending the Fundamental Law. -/
  | amendFundamentalLaw
  /-- Art. E(4): authorising a treaty that transfers competences to the EU. -/
  | euTreaty
  /-- Art. T(4): adopting or amending a cardinal law. -/
  | cardinalLaw
  /-- Art. 1(3): declaring a war situation, concluding peace. -/
  | warOrPeace
  /-- Art. 4(4): finding an MP ineligible, incompatible or absent for a year. -/
  | mpMandateLoss
  /-- Art. 5(1): holding a closed sitting. -/
  | closedSitting
  /-- Art. 5(7): the standing orders. -/
  | standingOrders
  /-- Art. 11(3): electing the President in the first round. -/
  | electPresidentRound1
  /-- Art. 12(4): finding the President incapable, ineligible or incompatible. -/
  | presidentIncapacity
  /-- Art. 13(3): starting removal proceedings against the President. -/
  | startImpeachment
  /-- Art. 16(4): electing the Prime Minister. -/
  | electPrimeMinister
  /-- Art. 20(4): finding the Prime Minister ineligible or incompatible. -/
  | pmIneligibility
  /-- Art. 21(2): constructive vote of no confidence. -/
  | noConfidence
  /-- Art. 21(3): confidence vote asked by the Prime Minister. -/
  | confidenceVote
  /-- Art. 24(8): electing a member of the Constitutional Court. -/
  | electConstitutionalJudge
  /-- Art. 25(6): electing the President of the National Office for the Judiciary. -/
  | electOBHPresident
  /-- Art. 26(3): electing the President of the Kúria. -/
  | electCuriaPresident
  /-- Art. 29(4): electing the Prosecutor General. -/
  | electProsecutorGeneral
  /-- Art. 30(3): electing the Commissioner for Fundamental Rights and deputies. -/
  | electOmbudsman
  /-- Art. 37(7): consenting to EU borrowing that creates a payment obligation for Hungary. -/
  | euBorrowing
  /-- Art. 42(4): electing the head and deputies of the National Asset Recovery and Protection Office. -/
  | electAssetOfficeHead
  /-- Art. 43(2): electing the President of the State Audit Office. -/
  | electAuditOfficePresident
  /-- Art. 49(2): declaring a state of war (hadiállapot). -/
  | declareStateOfWar
  /-- Art. 50(2): declaring a state of emergency (szükségállapot). -/
  | declareStateOfEmergency
  /-- Art. 50(3): extending a state of emergency by 30 days. -/
  | extendStateOfEmergency
  /-- Art. 51(4): authorising the Government to extend a state of danger. -/
  | authoriseDangerExtension
  /-- Art. 53(1)b: authorising statute-overriding decrees in a state of danger. -/
  | authoriseDangerDecrees
  /-- Art. 6 with 5(6): adopting an ordinary law (including the budget, Art. 36(1)). -/
  | ordinaryLaw
  /-- Art. 3(2) with 5(6): Parliament dissolving itself. -/
  | selfDissolution
  /-- Art. 5(2) with 5(6): electing the Speaker, deputy speakers and notaries. -/
  | electSpeaker
  /-- Art. 6(2) with 5(6): sending an adopted law to the Constitutional Court. -/
  | referLawToCourt
  /-- Art. 8(1) with 5(6): ordering a national referendum. -/
  | orderReferendum
  /-- Art. 14(2) with 5(6): finding the President temporarily impeded. -/
  | findImpediment
  /-- Art. 35(5) with 5(6): dissolving a local council that operates unconstitutionally. -/
  | dissolveLocalCouncil
  /-- Art. 53(3), 54(6) with 5(6): repealing a Government decree issued in a special legal order. -/
  | repealSpecialOrderDecree
  /-- Art. VII(4) with 5(6): deciding on cooperation with a religious community. -/
  | recogniseChurch
deriving Repr, DecidableEq

/-- All decisions, for exhaustive checks. -/
def Decision.all : List Decision := [
  .amendFundamentalLaw,
  .euTreaty,
  .cardinalLaw,
  .warOrPeace,
  .mpMandateLoss,
  .closedSitting,
  .standingOrders,
  .electPresidentRound1,
  .presidentIncapacity,
  .startImpeachment,
  .electPrimeMinister,
  .pmIneligibility,
  .noConfidence,
  .confidenceVote,
  .electConstitutionalJudge,
  .electOBHPresident,
  .electCuriaPresident,
  .electProsecutorGeneral,
  .electOmbudsman,
  .euBorrowing,
  .electAssetOfficeHead,
  .electAuditOfficePresident,
  .declareStateOfWar,
  .declareStateOfEmergency,
  .extendStateOfEmergency,
  .authoriseDangerExtension,
  .authoriseDangerDecrees,
  .ordinaryLaw,
  .selfDissolution,
  .electSpeaker,
  .referLawToCourt,
  .orderReferendum,
  .findImpediment,
  .dissolveLocalCouncil,
  .repealSpecialOrderDecree,
  .recogniseChurch
]

/-- The majority each decision requires. -/
def Decision.requires : Decision → Majority
  | .amendFundamentalLaw => .twoThirdsAll
  | .euTreaty => .twoThirdsAll
  | .cardinalLaw => .twoThirdsPresent
  | .warOrPeace => .twoThirdsAll
  | .mpMandateLoss => .twoThirdsPresent
  | .closedSitting => .twoThirdsAll
  | .standingOrders => .twoThirdsPresent
  | .electPresidentRound1 => .twoThirdsAll
  | .presidentIncapacity => .twoThirdsPresent
  | .startImpeachment => .twoThirdsAll
  | .electPrimeMinister => .absolute
  | .pmIneligibility => .twoThirdsPresent
  | .noConfidence => .absolute
  | .confidenceVote => .absolute
  | .electConstitutionalJudge => .twoThirdsAll
  | .electOBHPresident => .twoThirdsAll
  | .electCuriaPresident => .twoThirdsAll
  | .electProsecutorGeneral => .twoThirdsAll
  | .electOmbudsman => .twoThirdsAll
  | .euBorrowing => .twoThirdsAll
  | .electAssetOfficeHead => .twoThirdsAll
  | .electAuditOfficePresident => .twoThirdsAll
  | .declareStateOfWar => .twoThirdsAll
  | .declareStateOfEmergency => .twoThirdsAll
  | .extendStateOfEmergency => .twoThirdsAll
  | .authoriseDangerExtension => .twoThirdsPresent
  | .authoriseDangerDecrees => .twoThirdsPresent
  | .ordinaryLaw => .simple
  | .selfDissolution => .simple
  | .electSpeaker => .simple
  | .referLawToCourt => .simple
  | .orderReferendum => .simple
  | .findImpediment => .simple
  | .dissolveLocalCouncil => .simple
  | .repealSpecialOrderDecree => .simple
  | .recogniseChurch => .simple

/-- Where the rule is in the text (see `FL.Census` for the numbering). -/
def Decision.loc : Decision → Census.Loc
  | .amendFundamentalLaw => ⟨0, 19, 2, 0⟩
  | .euTreaty => ⟨0, 5, 4, 0⟩
  | .cardinalLaw => ⟨0, 20, 4, 0⟩
  | .warOrPeace => ⟨2, 1, 3, 0⟩
  | .mpMandateLoss => ⟨2, 4, 4, 0⟩
  | .closedSitting => ⟨2, 5, 1, 0⟩
  | .standingOrders => ⟨2, 5, 7, 0⟩
  | .electPresidentRound1 => ⟨2, 11, 3, 0⟩
  | .presidentIncapacity => ⟨2, 12, 4, 0⟩
  | .startImpeachment => ⟨2, 13, 3, 0⟩
  | .electPrimeMinister => ⟨2, 16, 4, 0⟩
  | .pmIneligibility => ⟨2, 20, 4, 0⟩
  | .noConfidence => ⟨2, 21, 2, 0⟩
  | .confidenceVote => ⟨2, 21, 3, 0⟩
  | .electConstitutionalJudge => ⟨2, 24, 8, 0⟩
  | .electOBHPresident => ⟨2, 25, 6, 0⟩
  | .electCuriaPresident => ⟨2, 26, 3, 0⟩
  | .electProsecutorGeneral => ⟨2, 29, 4, 0⟩
  | .electOmbudsman => ⟨2, 30, 3, 0⟩
  | .euBorrowing => ⟨2, 37, 7, 0⟩
  | .electAssetOfficeHead => ⟨2, 42, 4, 0⟩
  | .electAuditOfficePresident => ⟨2, 43, 2, 0⟩
  | .declareStateOfWar => ⟨2, 49, 2, 0⟩
  | .declareStateOfEmergency => ⟨2, 50, 2, 0⟩
  | .extendStateOfEmergency => ⟨2, 50, 3, 0⟩
  | .authoriseDangerExtension => ⟨2, 51, 4, 0⟩
  | .authoriseDangerDecrees => ⟨2, 53, 1, 2⟩
  | .ordinaryLaw => ⟨2, 6, 3, 0⟩
  | .selfDissolution => ⟨2, 3, 2, 0⟩
  | .electSpeaker => ⟨2, 5, 2, 0⟩
  | .referLawToCourt => ⟨2, 6, 2, 0⟩
  | .orderReferendum => ⟨2, 8, 1, 0⟩
  | .findImpediment => ⟨2, 14, 2, 0⟩
  | .dissolveLocalCouncil => ⟨2, 35, 5, 0⟩
  | .repealSpecialOrderDecree => ⟨2, 53, 3, 0⟩
  | .recogniseChurch => ⟨1, 7, 4, 0⟩

/-- The article each threshold comes from, in the usual citation form. -/
def Decision.source : Decision → String
  | .amendFundamentalLaw => "S(2)"
  | .euTreaty => "E(4)"
  | .cardinalLaw => "T(4)"
  | .warOrPeace => "1(3)"
  | .mpMandateLoss => "4(4)"
  | .closedSitting => "5(1)"
  | .standingOrders => "5(7)"
  | .electPresidentRound1 => "11(3)"
  | .presidentIncapacity => "12(4)"
  | .startImpeachment => "13(3)"
  | .electPrimeMinister => "16(4)"
  | .pmIneligibility => "20(4)"
  | .noConfidence => "21(2)"
  | .confidenceVote => "21(3)"
  | .electConstitutionalJudge => "24(8)"
  | .electOBHPresident => "25(6)"
  | .electCuriaPresident => "26(3)"
  | .electProsecutorGeneral => "29(4)"
  | .electOmbudsman => "30(3)"
  | .euBorrowing => "37(7)"
  | .electAssetOfficeHead => "42(4)"
  | .electAuditOfficePresident => "43(2)"
  | .declareStateOfWar => "49(2)"
  | .declareStateOfEmergency => "50(2)"
  | .extendStateOfEmergency => "50(3)"
  | .authoriseDangerExtension => "51(4)"
  | .authoriseDangerDecrees => "53(1)b"
  | .ordinaryLaw => "6 with 5(6)"
  | .selfDissolution => "3(2) with 5(6)"
  | .electSpeaker => "5(2) with 5(6)"
  | .referLawToCourt => "6(2) with 5(6)"
  | .orderReferendum => "8(1) with 5(6)"
  | .findImpediment => "14(2) with 5(6)"
  | .dissolveLocalCouncil => "35(5) with 5(6)"
  | .repealSpecialOrderDecree => "53(3), 54(6) with 5(6)"
  | .recogniseChurch => "VII(4) with 5(6)"

def Decision.passes (d : Decision) (v : Vote) : Bool := d.requires.passes v

/-- The actors of the institutional core. -/
inductive Actor
  | parliament | speaker | president | government | primeMinister | committee | mp
  | constitutionalCourt | curiaPresident | prosecutorGeneral | ombudsman
  | assetRecoveryOfficePresident  -- Nemzeti Vagyonvisszaszerzési és Vagyonvédelmi Hivatal elnöke
  | electorate
  | judge       -- a judge hearing a case (Art. 24(2)b)
  | individual  -- a person affected in a concrete case (Art. 24(2)c–d)
deriving Repr, DecidableEq

end FL
