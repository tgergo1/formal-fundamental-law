import FundamentalLaw.Offices

/-!
# Overlaps: one function for two organs, closed lists that leak, and cheaper routes

The checker in `FL.Collisions` compares duties, bans and powers of one actor. This module
covers three other ways provisions can run into each other:

1. the same function is given to two organs, and the text does not draw the line;
2. a provision is worded as a closed list or with "only", and another provision adds to it;
3. a result protected by a high threshold can be reached, or undone, by a lower one.
-/

namespace FL.Overlaps

open FL FL.Offices

/-! ## 1. One function, two organs -/

inductive Organ
  | prosecution   -- "a legfőbb ügyész és az ügyészség"
  | assetOffice   -- Nemzeti Vagyonvisszaszerzési és Vagyonvédelmi Hivatal
  | parliament | president | government | minister | primeMinister
deriving Repr, DecidableEq

inductive Function
  /-- "mint közvádló az állam büntetőigényének érvényesítője" -/
  | publicProsecutor
  /-- "jogokat gyakorol a nyomozással összefüggésben" -/
  | investigationRights
  /-- "közvádat képvisel a bírósági eljárásban" -/
  | prosecuteInCourt
  /-- "A Magyar Honvédség irányítására … jogosult" -/
  | directDefenceForces
  /-- appointing the head of an autonomous regulatory organ -/
  | appointRegulatorHead
  /-- declaring a state of war or a state of emergency -/
  | declareWarOrEmergency
deriving Repr, DecidableEq

def Function.all : List Function :=
  [.publicProsecutor, .investigationRights, .prosecuteInCourt, .directDefenceForces,
   .appointRegulatorHead, .declareWarOrEmergency]

/-- Where the line between the holders of a shared function is drawn. -/
inductive Line
  /-- the Fundamental Law states the condition itself -/
  | inTheText
  /-- left to a cardinal Act (two-thirds of the MPs present) -/
  | cardinalAct
  /-- left to an ordinary Act ("törvényben meghatározottak szerint") -/
  | ordinaryAct
deriving Repr, DecidableEq

structure Grant where
  organ : Organ
  src : String
deriving Repr

def holders : Function → List Grant
  | .publicProsecutor     => [⟨.prosecution, "29(1)"⟩, ⟨.assetOffice, "42(2)"⟩]
  | .investigationRights  => [⟨.prosecution, "29(2)a"⟩, ⟨.assetOffice, "42(3)a"⟩]
  | .prosecuteInCourt     => [⟨.prosecution, "29(2)b"⟩, ⟨.assetOffice, "42(3)b"⟩]
  | .directDefenceForces  => [⟨.parliament, "45(2)"⟩, ⟨.president, "45(2), 9(2)"⟩,
                              ⟨.government, "45(2), 45(3)"⟩, ⟨.minister, "45(2)"⟩]
  | .appointRegulatorHead => [⟨.primeMinister, "23(2)"⟩, ⟨.president, "23(2), 9(4)c"⟩]
  | .declareWarOrEmergency => [⟨.parliament, "49(1), 50(1)"⟩, ⟨.president, "56(1)"⟩]

def line : Function → Line
  /- 29(1), 29(2)a, 42(2), 42(3): each grant ends in "törvényben meghatározottak szerint" -/
  | .publicProsecutor | .investigationRights | .prosecuteInCourt => .ordinaryAct
  /- 45(2): "az Alaptörvényben és sarkalatos törvényben meghatározott keretek között" -/
  | .directDefenceForces => .cardinalAct
  /- 23(1)–(2): the organ and its head's term are set by a cardinal Act -/
  | .appointRegulatorHead => .cardinalAct
  /- 56(1)–(2): the President only "ha az Országgyűlés … akadályoztatva van" -/
  | .declareWarOrEmergency => .inTheText

def organs (f : Function) : List Organ := (holders f).map (·.organ)

/-- **Two public prosecutors.** Art. 29 and Art. 42 give the same three functions, in the same
words, to the prosecution service and to the National Asset Recovery and Protection Office:
being "the public prosecutor, the enforcer of the State's criminal claim", rights over
investigations, and prosecuting in court. Both are "independent". Which of them acts in a given
case is left to an Act; the provisions making the grants ask only for an ordinary one. -/
theorem prosecution_is_duplicated :
    organs .publicProsecutor = [.prosecution, .assetOffice] ∧
    organs .investigationRights = [.prosecution, .assetOffice] ∧
    organs .prosecuteInCourt = [.prosecution, .assetOffice] ∧
    line .publicProsecutor = .ordinaryAct := by decide

/-- The two heads reach office by different routes: the Prosecutor General on the President's
proposal for nine years (29(4)), the head of the Office without any proposer for six (42(4)).
Both need two-thirds of all MPs. -/
theorem two_prosecutors_two_routes :
    (rules .prosecutorGeneral).proposer = .president ∧ (rules .prosecutorGeneral).termYears = some 9 ∧
    (rules .assetOfficeHead).proposer = .unspecified ∧ (rules .assetOfficeHead).termYears = some 6 ∧
    parliamentMajority .prosecutorGeneral = some .twoThirdsAll ∧
    parliamentMajority .assetOfficeHead = some .twoThirdsAll := by decide

/-- Every function in the table has at least two holders, and only one of the six lines is
drawn in the Fundamental Law itself. -/
theorem shared_functions :
    Function.all.all (fun f => decide (2 ≤ (holders f).length)) = true ∧
    Function.all.filter (fun f => decide (line f = .inTheText)) = [.declareWarOrEmergency] ∧
    Function.all.filter (fun f => decide (line f = .ordinaryAct)) =
      [.publicProsecutor, .investigationRights, .prosecuteInCourt] := by decide

/-- Four organs are entitled to direct the Defence Forces (45(2)), the Government directs their
"operation" (45(3)), and the President is commander-in-chief (9(2)). -/
theorem four_directors_of_the_defence_forces :
    organs .directDefenceForces = [.parliament, .president, .government, .minister] := by decide

/-! ## 2. Closed lists and "only" clauses that another provision extends -/

/-- How the text deals with the addition. -/
inductive Fix
  /-- a narrower provision adds to the list without referring to it -/
  | specialRule
  /-- both provisions are general: a word has to be read more broadly or narrowly than it says -/
  | needsReading
  /-- nothing: the case outside the list has no rule -/
  | gap
deriving Repr, DecidableEq

structure Leak where
  clause : String
  says : String
  other : String
  adds : String
  fix : Fix
deriving Repr

def leaks : List Leak :=
  [ ⟨"26(1)", "judges are subject only to Acts (\"csak a törvénynek\")",
     "25(3)", "the Kúria's uniformity decisions bind the courts", .needsReading⟩,
    ⟨"26(1)", "judges are subject only to Acts",
     "R(2), T(2)", "every legal rule binds everyone, and decrees are legal rules", .needsReading⟩,
    ⟨"T(1)", "generally binding rules come from the Fundamental Law and from published legal rules of the organs it names",
     "E(3)", "European Union law may lay down generally binding rules", .specialRule⟩,
    ⟨"T(1)", "generally binding rules come from the Fundamental Law and from published legal rules",
     "Q(3)", "generally recognised rules of international law are accepted without promulgation", .specialRule⟩,
    ⟨"12(3)", "seven ways in which the President's mandate ends",
     "closing point 34", "the mandate of the President in office ends the day after the 17th amendment takes effect", .specialRule⟩,
    ⟨"13(1)", "criminal proceedings against the President only after the mandate ends",
     "13(2), XXVIII(2)", "removal for \"committing an intentional crime\", which no court can have established while the mandate lasts", .needsReading⟩,
    ⟨"22(2)–(3)", "who leads the Government after each way in which a Prime Minister's mandate ends",
     "20(2)h", "the eight-year limit, which neither paragraph lists", .gap⟩ ]

/-- Seven places where a closed list or an "only" clause meets a provision that adds to it.
None of the seven additions refers back to the clause it extends. -/
theorem leaks_census :
    leaks.length = 7 ∧
    (leaks.filter fun l => decide (l.fix = .needsReading)).length = 3 ∧
    (leaks.filter fun l => decide (l.fix = .specialRule)).length = 3 ∧
    (leaks.filter fun l => decide (l.fix = .gap)).length = 1 := by decide

/-! ## 3. Who writes the rules for a two-thirds office -/

inductive LawKind | cardinal | ordinary
deriving Repr, DecidableEq

/-- The kind of Act the text names for the detailed rules of an office. -/
def detailedRules : Office → Option LawKind
  | .president => some .cardinal                                 -- 12(5)
  | .primeMinister | .minister => some .ordinary                 -- 18(5)
  | .speaker => none                                             -- standing orders, 5(7)
  | .ccMember | .ccPresident => some .cardinal                   -- 24(9)
  | .curiaPresident | .obhPresident | .judge => some .cardinal   -- 25(9)
  | .prosecutorGeneral => some .cardinal                         -- 29(7)
  | .ombudsman | .ombudsmanDeputy => some .ordinary              -- 30(5)
  | .auditOfficePresident => some .ordinary                      -- 43(4)
  | .assetOfficeHead => some .cardinal                           -- 42(7)
  | .mnbGovernor => some .ordinary                               -- 41(6)
  | .fiscalCouncilPresident => some .cardinal                    -- 44(5)
  | .regulatorHead => some .cardinal                             -- 23(1)–(2)
  | .mp => some .cardinal                                        -- 4(5)
  | .mayor => some .cardinal                                     -- 31(3)

/-- **Elected by two-thirds, regulated by a simple majority.** The Commissioner for Fundamental
Rights, the deputies and the President of the State Audit Office are elected by two-thirds of
all MPs, but the text leaves their "detailed rules" to an ordinary Act. -/
theorem two_thirds_offices_under_ordinary_acts :
    twoThirdsOffices.filter (fun o => decide (detailedRules o = some .ordinary)) =
      [.ombudsman, .ombudsmanDeputy, .auditOfficePresident] := by decide

/-- In a House of 199, 133 votes elect the Commissioner; 51 votes, with 100 MPs present, pass
the Act that sets the Commissioner's rules. -/
theorem electing_and_regulating_need_different_majorities :
    Decision.electOmbudsman.passes ⟨199, 199, 132⟩ = false ∧
    Decision.ordinaryLaw.passes ⟨199, 100, 51⟩ = true := by decide

/-! ## 4. The yardstick of the debt brake (Art. 36(4)–(5), 37(6))

Art. 36(4)–(5) forbid a budget under which state debt exceeds half of GDP, or fails to shrink
while it does. Art. 37(6): "Az államadósság és a teljes hazai össztermék számítási módját …
törvény határozza meg", an ordinary Act, passed by the same majority as the budget. -/

/-- A method of calculation: from the debt as it is to the debt as counted. -/
abbrev Method := Nat → Nat

def withinBrake (m : Method) (debt gdp : Nat) : Bool := decide (2 * m debt ≤ gdp)

/-- Whatever the debt and the GDP, some method of calculation makes the budget comply. So the
brake binds a majority only as far as something outside Art. 36–37 limits the choice of method:
the ordinary meaning of "államadósság", as the Constitutional Court would read it. -/
theorem some_method_always_complies (debt gdp : Nat) : ∃ m : Method, withinBrake m debt gdp = true :=
  ⟨fun _ => 0, by simp [withinBrake]⟩

/-- The budget and the method of calculation need the same majority. -/
theorem yardstick_set_by_the_majority_it_binds : Decision.ordinaryLaw.requires = .simple := rfl

/-! ## 5. Confidence votes (Art. 21) -/

/-- Art. 21(4): when the Prime Minister asks that the vote on a Government proposal be a
confidence vote, Parliament "expresses no confidence if it does not support the proposal".
The threshold is the proposal's own. -/
def fallsOnTiedVote (proposal : Decision) (v : Vote) : Bool := !proposal.passes v

/-- **A third can bring the Government down, if the Prime Minister ties confidence to a
two-thirds bill.** With all 199 present, 132 votes for a cardinal bill are not two-thirds, so
the Government falls, although the 67 opponents could never carry a motion of no confidence
(21(2): 100 votes). -/
theorem third_topples_government_on_tied_vote :
    fallsOnTiedVote .cardinalLaw ⟨199, 199, 132⟩ = true ∧
    fallsOnTiedVote .amendFundamentalLaw ⟨199, 199, 132⟩ = true ∧
    Decision.noConfidence.passes ⟨199, 199, 67⟩ = false := by decide

/-- Art. 21(3), word for word: no confidence if "more than half of the MPs do not support"
the Prime Minister. -/
def survivesConfidenceVote (seats support : Nat) : Bool := !decide (seats < 2 * (seats - support))

/-- Art. 16(4): election needs the votes of more than half of the MPs. -/
def electable (seats support : Nat) : Bool := decide (seats < 2 * support)

/-- In a House with an even number of seats, exactly half is enough to survive a confidence
vote and not enough to be elected. -/
theorem half_survives_but_does_not_elect (n : Nat) :
    survivesConfidenceVote (2 * n) n = true ∧ electable (2 * n) n = false := by
  simp [survivesConfidenceVote, electable]
  omega

/-- With an odd number of seats, as today, the two tests agree. -/
theorem no_difference_in_an_odd_house (n s : Nat) (h : s ≤ 2 * n + 1) :
    survivesConfidenceVote (2 * n + 1) s = electable (2 * n + 1) s := by
  by_cases hs : 2 * n + 1 < 2 * s
  · have h1 : ¬ (2 * n + 1 < 2 * (2 * n + 1 - s)) := by omega
    simp [survivesConfidenceVote, electable, hs, h1]
  · have h1 : 2 * n + 1 < 2 * (2 * n + 1 - s) := by omega
    simp [survivesConfidenceVote, electable, hs, h1]

/-! ## 6. Raising thresholds through the standing orders (Art. 5(6)–(7)) -/

/-- Art. 5(6): "A házszabályi rendelkezések egyes döntések meghozatalát minősített többséghez
köthetik." The decisions whose threshold the Fundamental Law does not fix can each be given a
qualified majority by the standing orders. -/
def thresholdCanBeRaised (d : Decision) : Bool := decide (d.requires = .simple)

/-- Nine kinds of decision are open to this, ordinary Acts and the repeal of special-order
decrees among them. The standing orders need two-thirds of the MPs present, which can be 67 of
199, and the same majority is needed to lower a threshold again. -/
theorem standing_orders_can_entrench :
    Decision.all.filter thresholdCanBeRaised =
      [.ordinaryLaw, .selfDissolution, .electSpeaker, .referLawToCourt, .orderReferendum,
       .findImpediment, .dissolveLocalCouncil, .repealSpecialOrderDecree, .recogniseChurch] ∧
    Decision.standingOrders.passes ⟨199, 100, 67⟩ = true := by decide

end FL.Overlaps
