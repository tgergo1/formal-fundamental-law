import FundamentalLaw.Amendment

/-!
# The Constitutional Court (Art. 24)

* Art. 24(2): its powers: preliminary review of adopted laws (a); concrete review on a judge's
  referral within 90 days (b); constitutional complaints against laws (c) and judicial decisions
  (d); abstract review on the petition of the Government, a quarter of the MPs, the President of
  the Kúria, the Prosecutor General, the President of the National Asset Recovery and Protection
  Office, or the Commissioner for Fundamental Rights (e); conflicts with international treaties (f).
* Art. 24(3): it annuls unconstitutional laws and judicial decisions.
* Art. 24(5): the Fundamental Law and its amendments: procedural review only.
* Art. 24(8): 15 members, elected by two-thirds of all MPs for 9 years, not re-electable;
  membership ends at 70.
-/

namespace FL.Court

open FL FL.Amendment

/-- Who may petition for abstract review (Art. 24(2)e) and for post-promulgation review of an
amendment (Art. 24(5)b). The "quarter of MPs" is handled separately. -/
def institutionalPetitioner : Actor → Bool
  | .government | .curiaPresident | .prosecutorGeneral | .assetRecoveryOfficePresident
  | .ombudsman => true
  | _ => false

/-- The President alone may refer an *unpromulgated* amendment (Art. 24(5)a). -/
def mayReferUnpromulgatedAmendment : Actor → Bool
  | .president => true
  | _ => false

/-- A group of MPs may petition for abstract review if it is at least a quarter of all MPs. -/
def mpGroupMayPetition (seats group : Nat) : Bool := decide (seats ≤ 4 * group)

/-- A bloc that votes no can block amendments if it holds more than a third (see
`blocks_twoThirdsAll_iff`). -/
def blocBlocksAmendments (seats bloc : Nat) : Bool := decide (seats < 3 * bloc)

/-- **Finding: the opposition band.** An opposition holding between a quarter and a third of the
seats (50 to 66 of 199) can send any law to the Constitutional Court, but cannot stop the majority
from writing that law into the Fundamental Law, where the Court cannot touch its substance. -/
theorem opposition_band (o : Nat) (h1 : 50 ≤ o) (h2 : o ≤ 66) :
    mpGroupMayPetition 199 o = true ∧ blocBlocksAmendments 199 o = false := by
  simp [mpGroupMayPetition, blocBlocksAmendments]; omega

/-- What the Court can do with an act that it finds unconstitutional in substance. -/
inductive ActKind | statute | judicialDecision | fundamentalLawAmendment
deriving Repr, DecidableEq

/-- Art. 24(3) vs 24(5): substantive annulment is available for statutes and judicial decisions,
not for the Fundamental Law or its amendments. -/
def canAnnulForSubstance : ActKind → Bool
  | .statute | .judicialDecision => true
  | .fundamentalLawAmendment => false

/-- **The override pattern.** For any content the Court has struck down as a statute, a
two-thirds majority can re-enact the same content as an amendment of the Fundamental Law. The
amendment then enters into force whatever the President or the petitioners do, and the Court has
no substantive power over it. -/
theorem override {C : Type} (n : Nat) (hn : 0 < n) (struckDown : C) :
    canAnnulForSubstance .statute = true ∧
    canAnnulForSubstance .fundamentalLawAmendment = false ∧
    ∃ a : Amendment C, a.content = struckDown ∧ ∀ pr pet, outcome a pr pet = .inForce := by
  obtain ⟨a, h1, _, h3⟩ := two_thirds_can_enact_anything n hn struckDown
  exact ⟨rfl, rfl, a, h1, h3⟩

/-! ## Composition (Art. 24(8)) -/

def courtSize : Nat := 15
def termYears : Nat := 9
def retirementAge : Nat := 70

/-- **Finding: the Court can be starved.** Judges are elected only by two-thirds of all MPs, and
the text sets no deadline or fallback for filling vacancies. A bloc of more than a third of the seats
that votes no can block every election of a judge. -/
theorem minority_can_block_judges (v : Vote) (hv : v.WF) (hs : v.seats = 199)
    (hbloc : v.yes + 67 ≤ v.present) :
    Decision.electConstitutionalJudge.passes v = false := by
  have := (blocks_twoThirdsAll_iff 199 67 (by decide) (by decide)).2 (by decide) v hs hv hbloc
  simpa [Decision.passes, Decision.requires] using this

/-- No member can sit for more than one 9-year term (non-renewable). Parliament's term is four
years (Art. 2(3)), so filling the whole Court through regular expiries can take three parliaments. -/
theorem judge_term_spans_parliaments : termYears > 2 * 4 := by decide

/-! ## The Court's doors (Art. 24(2)) -/

inductive Review
  | preliminary          -- 24(2)a: adopted but unpromulgated laws
  | judicialReferral     -- 24(2)b
  | complaintAgainstLaw  -- 24(2)c
  | complaintAgainstJudgment -- 24(2)d
  | abstract             -- 24(2)e
  | treatyConflict       -- 24(2)f
deriving Repr, DecidableEq

/-- Who can open each door. Preliminary review: Parliament (Art. 6(2)) or the President
(Art. 6(4)). For treaty conflicts the text names no petitioner. A quarter of the MPs is handled
by `mpGroupMayPetition`. -/
def mayTrigger : Review → Actor → Bool
  | .preliminary, .parliament | .preliminary, .president => true
  | .judicialReferral, .judge => true
  | .complaintAgainstLaw, .individual | .complaintAgainstJudgment, .individual => true
  | .abstract, a => institutionalPetitioner a
  | _, _ => false

/-- **No actio popularis.** A person can reach the Court only through a concrete case of their
own (a complaint); abstract review of a law is reserved to six institutional petitioners. -/
theorem no_actio_popularis :
    mayTrigger .abstract .individual = false ∧ mayTrigger .abstract .electorate = false ∧
    mayTrigger .complaintAgainstLaw .individual = true := by decide

/-- An MP alone, a committee and the Speaker have no access; the Government has, so a governing
majority never needs the quarter of MPs, and the quarter matters only to the opposition. -/
theorem access_of_political_actors :
    mayTrigger .abstract .mp = false ∧ mayTrigger .abstract .committee = false ∧
    mayTrigger .abstract .speaker = false ∧ mayTrigger .abstract .government = true ∧
    mpGroupMayPetition 199 49 = false ∧ mpGroupMayPetition 199 50 = true := by decide

/-- What the Court does when it finds a conflict (Art. 24(3)). -/
inductive Consequence | mustAnnul | mayAnnul | noAnnulment
deriving Repr, DecidableEq

def consequence : Review → Consequence
  | .judicialReferral | .complaintAgainstLaw | .abstract => .mustAnnul   -- 24(3)a
  | .complaintAgainstJudgment => .mustAnnul                              -- 24(3)b
  | .treatyConflict => .mayAnnul                                         -- 24(3)c
  | .preliminary => .noAnnulment    -- 6(6): Parliament re-debates the law

/-- A conflict with the Fundamental Law leads to annulment; a conflict with an international
treaty only **may** ("megsemmisítheti"). -/
theorem treaty_conflict_is_discretionary :
    consequence .treatyConflict = .mayAnnul ∧ consequence .abstract = .mustAnnul := by decide

/-! ## The transition to nine-year terms (closing points 35–36) -/

/-- Closing point 36: a member aged 70 or more when the seventeenth amendment entered into force
(1 October 2026) leaves on the first day of the second following month (1 December 2026), that
is 61 days later; a younger member in office at that date leaves on their 70th birthday.
`daysUntil70` counts from the entry into force. -/
def daysUntilExit (alreadySeventy : Bool) (daysUntil70 : Nat) : Nat :=
  if alreadySeventy then 61 else daysUntil70

/-- All members who were already 70 leave on the same day, and each seat needs two-thirds of all
MPs to refill (Art. 24(8)); nothing in the text keeps a departing member in place until a
successor is elected. -/
theorem simultaneous_exit (a b : Nat) : daysUntilExit true a = daysUntilExit true b := rfl

/-- The Court has 15 seats; the text sets no quorum for it and no minimum number of sitting
members, and leaves to the cardinal law how many members it needs in order to decide. Seats that
a blocking third keeps empty (`minority_can_block_judges`) stay empty. -/
def seatsFilled (vacant : Nat) : Nat := courtSize - vacant

theorem all_seats_can_fall_vacant : seatsFilled 15 = 0 := by decide

end FL.Court
