import FundamentalLaw.Parliament
import FundamentalLaw.Government
import FundamentalLaw.SpecialOrder
import FundamentalLaw.Amendment

/-!
# Self-reference, self-defeating rules and duties that cannot be met

Collisions that are not between two rules for one actor, and so escape the checker of
`FL.Collisions`:

1. the text declares the 1949 Constitution invalid and also rests on it;
2. term limits, read as "conditions of election", end the mandate they allow;
3. a Prime Minister can outlast the eight-year limit as a caretaker;
4. a ban with no guaranteed way to obey it (Art. XXII(3));
5. duties of Parliament that no MP owes;
6. a prohibition with no forum (Art. C(2) against the amendment power);
7. a dissolved Parliament in wartime;
8. an outgoing Parliament that can stay;
9. in a state of war, a decree is bound by the Fundamental Law alone.
-/

namespace FL.Paradoxes

open FL

/-! ## 1. The 1949 Constitution: invalid, relied on, repealed, applied -/

/-- A reading settles one question: was Act XX of 1949 valid law when the Fundamental Law was
adopted in 2011? -/
structure Reading1949 where
  validIn2011 : Bool
deriving Repr, DecidableEq

/-- National Avowal: "Nem ismerjük el az 1949. évi kommunista alkotmányt … kinyilvánítjuk
érvénytelenségét." Art. R(3) makes the Avowal a guide to interpreting every provision. -/
def avowal (r : Reading1949) : Bool := !r.validIn2011

/-- Closing point 2: the Fundamental Law is adopted "on the basis of" § 19(3)a and § 24(3) of
Act XX of 1949. A legal basis has to be valid law. -/
def closing2 (r : Reading1949) : Bool := r.validIn2011

/-- Closing point 26(a): Act XX of 1949 "loses force". Only law in force can. -/
def closing26 (r : Reading1949) : Bool := r.validIn2011

/-- Closing points 19(5), 20 and 25: named sections of Act XX of 1949 "must be applied" after
1 January 2012. -/
def closing19_20_25 (r : Reading1949) : Bool := r.validIn2011

/-- **No reading makes the Avowal and closing point 2 literally true together.** Either the
1949 Constitution was invalid, and the Fundamental Law names an invalid rule as the basis of
its own adoption, or it was valid, and the declaration of invalidity has no legal effect. -/
theorem no_literal_reading (r : Reading1949) : ¬ (avowal r = true ∧ closing2 r = true) := by
  cases r with
  | mk v => cases v <;> simp [avowal, closing2]

/-- Three closing provisions stand or fall together, and all three need the reading that the
Avowal denies. -/
theorem three_provisions_against_the_avowal (r : Reading1949) :
    closing2 r = closing26 r ∧ closing26 r = closing19_20_25 r ∧ avowal r = !closing2 r :=
  ⟨rfl, rfl, rfl⟩

/-! ## 2. Term limits and "the conditions necessary for election"

Art. 4(3)e, 12(3)d and 20(2)g end a mandate "ha a megválasztásához szükséges feltételek már
nem állnak fenn". Art. XXIII(2), 10(3) and 16(3) say who "cannot be elected". -/

/-- Is a term limit one of "the conditions necessary for election"? -/
inductive LimitReading
  /-- yes, like citizenship or age -/
  | condition
  /-- no: it only bars a new election -/
  | barOnly
deriving Repr, DecidableEq

/-- Art. 4(3)e with XXIII(2): has the MP lost the conditions of election? `monthsServed` and
`electionsWon` include the current mandate. -/
def mpMandateEnds (r : LimitReading) (monthsServed electionsWon : Nat) : Bool :=
  match r with
  | .condition => !Parliament.mayStand monthsServed electionsWon
  | .barOnly => false

/-- **A third mandate ends when it is won.** With two elections behind them a candidate may
stand. Winning makes it three, and a person elected three times "cannot be elected"; if that
is a condition of election, it stopped holding on election night. -/
theorem third_mandate_ends_when_won (m : Nat) (h : m < 144) :
    Parliament.mayStand m 2 = true ∧
    mpMandateEnds .condition m 3 = true ∧
    mpMandateEnds .barOnly m 3 = false := by
  simp [Parliament.mayStand, mpMandateEnds, h]

/-- The twelve-year limb does the same in mid-term. -/
theorem twelve_years_end_a_mandate_mid_term :
    Parliament.mayStand 143 1 = true ∧ mpMandateEnds .condition 144 2 = true := by decide

/-- Art. 4(4): the loss of conditions is declared by two-thirds of the MPs present, which can
be 67 of 199. -/
theorem sixty_seven_votes_unseat : Decision.mpMandateLoss.passes ⟨199, 100, 67⟩ = true := by decide

/-- Closing point 39: Art. XXIII(2) "does not affect" the mandate an MP held on the day the
17th amendment took effect. -/
def mpMandateEndsAfter39 (r : LimitReading) (heldOn1Oct2026 : Bool) (months won : Nat) : Bool :=
  mpMandateEnds r months won && !heldOn1Oct2026

/-- Closing point 39 does something only if term limits are conditions of election, and then
it shields only the mandates that existed on 1 October 2026, not later ones. -/
theorem closing39_presupposes_the_condition_reading (held : Bool) (m w : Nat) :
    mpMandateEndsAfter39 .barOnly held m w = mpMandateEnds .barOnly m w ∧
    mpMandateEndsAfter39 .condition true 0 3 = false ∧
    mpMandateEndsAfter39 .condition false 0 3 = true := by
  simp [mpMandateEndsAfter39, mpMandateEnds, Parliament.mayStand]

/-- Art. 10(3): the President may be re-elected once. -/
def presidentMayBeElected (timesElected : Nat) : Bool := decide (timesElected < 2)

/-- Art. 12(3)d on the same reading. -/
def presidentMandateEnds (r : LimitReading) (timesElected : Nat) : Bool :=
  match r with
  | .condition => !presidentMayBeElected timesElected
  | .barOnly => false

/-- On the same reading every second presidential term ends when it is won. -/
theorem second_presidential_term_ends_when_won :
    presidentMayBeElected 1 = true ∧ presidentMandateEnds .condition 2 = true := by decide

/-- The grounds on which a Prime Minister's mandate ends once eight years are reached. -/
inductive PmGround
  /-- 20(2)g: conditions of election gone; declared by two-thirds of the MPs present (20(4)) -/
  | conditionsGone
  /-- 20(2)h: eight years served; automatic -/
  | eightYears
deriving Repr, DecidableEq

def pmGrounds (r : LimitReading) (monthsServed : Nat) : List PmGround :=
  (if r = .condition ∧ Government.mayBeElected monthsServed = false then [.conditionsGone] else []) ++
  (if 96 ≤ monthsServed then [.eightYears] else [])

/-- For the Prime Minister the text added an express ground (20(2)h). If limits are conditions
of election, the same event already falls under 20(2)g, with a different procedure. -/
theorem eight_years_one_event_two_grounds :
    pmGrounds .condition 96 = [.conditionsGone, .eightYears] ∧
    pmGrounds .barOnly 96 = [.eightYears] := by decide

/-- **Each reading leaves a provision with nothing to do.** If limits are conditions, 20(2)h
repeats 20(2)g. If they are not, closing point 39 protects mandates that were never at risk. -/
theorem no_reading_without_surplus (r : LimitReading) :
    (pmGrounds r 96).length = 2 ∨
    (∀ held m w, mpMandateEndsAfter39 r held m w = mpMandateEnds r m w) := by
  cases r
  · left; decide
  · right; intro held m w; simp [mpMandateEndsAfter39, mpMandateEnds]

/-! ## 3. The eight-year limit and the caretaker (Art. 16(3), 20(2), 22(2)) -/

/-- Time at the head of the Government: with a mandate, and after it as caretaker. Art. 22(2):
a Prime Minister who resigns, or whose mandate ends with a new Parliament, stays on "until the
new Prime Minister is elected". Art. 16(3) counts only time spent in a "miniszterelnöki
megbízatás". -/
structure Tenure where
  monthsWithMandate : Nat
  monthsAsCaretaker : Nat
deriving Repr

/-- The limit of Art. 16(3) and 20(2)h is respected. -/
def Tenure.lawful (t : Tenure) : Bool := decide (t.monthsWithMandate < 96)

def Tenure.atTheHead (t : Tenure) : Nat := t.monthsWithMandate + t.monthsAsCaretaker

/-- **The limit caps the mandate, not the time in office.** For any number of extra months
there is a lawful tenure that long: resign in month 95 and remain caretaker. The text ends the
caretaker period only by the election of a successor, which needs 100 votes (16(4)). A caretaker
may not conclude treaties, change ministers, or make decrees without statutory authority and
urgency (22(1)–(2)). -/
theorem caretaker_outlasts_the_limit (k : Nat) :
    ∃ t : Tenure, t.lawful = true ∧ 96 + k ≤ t.atTheHead :=
  ⟨⟨95, k + 1⟩, by simp [Tenure.lawful], by simp [Tenure.atTheHead]; omega⟩

/-! ## 4. A ban with no guaranteed way to obey it (Art. XXII) -/

structure Housing where
  hasHome : Bool
  shelterOffered : Bool
deriving Repr

inductive Place | home | shelter | publicSpace
deriving Repr, DecidableEq

def available (h : Housing) : Place → Bool
  | .home => h.hasHome
  | .shelter => h.shelterOffered
  | .publicSpace => true

/-- Art. XXII(3): "Tilos az életvitelszerű közterületen tartózkodás." -/
def lawful : Place → Bool
  | .publicSpace => false
  | _ => true

/-- Art. XXII(1)–(2): the State "strives" (törekszik) to secure housing, and the State and
local governments "strive" (törekszenek) to offer shelter to every homeless person. A duty to
strive is met whatever the outcome. -/
def stateDutyMet (_ : Housing) : Bool := true

/-- There is a situation in which the State has met its duty and a person has no lawful place
to live. -/
theorem ban_without_guaranteed_alternative :
    ∃ h : Housing, stateDutyMet h = true ∧ ∀ p, available h p = true → lawful p = false :=
  ⟨⟨false, false⟩, rfl, by intro p; cases p <;> simp [available, lawful]⟩

/-- The ban can be obeyed exactly when a home or a shelter place exists. -/
theorem obeyable_iff_alternative (h : Housing) :
    (∃ p, available h p = true ∧ lawful p = true) ↔ (h.hasHome = true ∨ h.shelterOffered = true) := by
  constructor
  · rintro ⟨p, ha, hl⟩
    cases p <;> simp_all [available, lawful]
  · rintro (hh | hs)
    · exact ⟨.home, by simp [available, hh], rfl⟩
    · exact ⟨.shelter, by simp [available, hs], rfl⟩

/-! ## 5. Duties of Parliament that no MP owes (Art. 4(1)) -/

/-- Art. 4(1): MPs "nem utasíthatók". Every vote of an MP is lawful for that MP, so for every
decision the text requires of Parliament there is a lawful vote in which it fails: all present,
nobody in favour. This covers the yearly budget (36(1)), the Act that carries out a binding
referendum (8(1)), electing a President in time (11(1)) and every cardinal Act the text calls
for. -/
theorem every_duty_can_fail_lawfully (d : Decision) (n : Nat) : d.passes ⟨n, n, 0⟩ = false := by
  cases h : d.requires <;> simp [Decision.passes, h, Majority.passes, quorate] <;> omega

/-- Where the duty needs two-thirds, even a majority that wants to comply cannot: 132 of 199
do not pass a cardinal Act. The text hands 59 matters to cardinal Acts
(`FL.TextAudit.cardinal_census`). -/
theorem majority_cannot_discharge_a_two_thirds_duty :
    Decision.cardinalLaw.passes ⟨199, 199, 132⟩ = false ∧
    Decision.electConstitutionalJudge.passes ⟨199, 199, 132⟩ = false := by decide

/-! ## 6. A prohibition with no forum (Art. C(2), S(2), 24(5)) -/

open Amendment in
/-- Art. C(2): "Senkinek a tevékenysége nem irányulhat a hatalom … kizárólagos birtoklására."
An amendment rule under which one MP amends everything is exclusive possession of the
constituent power. -/
def exclusivePower : Amendment.AmendRule → Bool
  | .singleMP => true
  | .parliament _ => false

open Amendment in
/-- An amendment that hands the amending power to a single MP is reachable by the procedure of
Art. S, its content is what Art. C(2) forbids, and the Constitutional Court, confined to
procedure by Art. 24(5), finds no violation. Art. C(2) asks "everyone" to resist "by lawful
means"; against an amendment the text supplies none. -/
theorem c2_has_no_forum {Body : Type} (n : Nat) (hn : 0 < n) (b : Body)
    (record : ProcRecord) (hvalid : record.valid = true) :
    Reachable n (current b) ⟨.singleMP, b⟩ ∧
    exclusivePower .singleMP = true ∧
    courtFindsViolation (⟨AmendRule.singleMP, record⟩ : Amendment AmendRule) = false := by
  refine ⟨everything_reachable n hn b _, rfl, ?_⟩
  simp [courtFindsViolation, hvalid]

/-! ## 7. A dissolved Parliament in wartime (Art. 3(1), 55(2)) -/

/-- Art. 3(1): Parliament's mandate lasts until the first sitting of the next one, so a
dissolved Parliament still holds the mandate. Can it meet? -/
inductive DissolvedReading
  /-- holding the mandate means it can sit -/
  | stillSits
  /-- it sits only if convened -/
  | dormant
deriving Repr, DecidableEq

def canMeetOnItsOwn : DissolvedReading → Bool
  | .stillSits => true
  | .dormant => false

/-- Art. 55(2): "A feloszlott vagy feloszlatott Országgyűlést hadiállapot vagy szükségállapot
idején a köztársasági elnök összehívhatja." Does that sentence change anything? -/
def art55_2_adds (r : DissolvedReading) : Bool := !canMeetOnItsOwn r

/-- Does Parliament meet in wartime if the President chooses not to convene it? -/
def meetsWithoutPresident (r : DissolvedReading) : Bool := canMeetOnItsOwn r

/-- Either Art. 55(2) is superfluous, or a dissolved Parliament meets in wartime only if the
President, who "may" convene it, chooses to. -/
theorem dissolved_parliament_dilemma (r : DissolvedReading) :
    art55_2_adds r = false ∨ meetsWithoutPresident r = false := by
  cases r
  · left; rfl
  · right; rfl

/-! ## 8. An outgoing Parliament can stay (Art. 3(1), 49, 53(4), 55(1)) -/

/-- The latest lawful day for the first sitting of a newly elected Parliament, counted from
election day. `state = some (declared, ended)`: a state of war or emergency declared on day
`declared` and ended on day `ended`. Art. 3(1): within 30 days of the election. Art. 55(1): if
the election has been held and the new Parliament has not yet sat, the President convenes it
for a day within 30 days of the end of the state. -/
def latestFirstSitting : Option (Nat × Nat) → Nat
  | none => 30
  | some (declared, ended) => if declared ≤ 30 then ended + 30 else 30

/-- **A Parliament that has lost an election stays for as long as a state of war lasts.**
The outgoing Parliament keeps its mandate until the new one sits (3(1)); with two-thirds of all
MPs it can declare a state of war (49(2)); the new Parliament is then convened only after the
state ends (55(1)); and the organ that ends it is the one that declared it (53(4)). The text
sets no time limit for a state of war. -/
theorem outgoing_parliament_can_stay (k : Nat) :
    latestFirstSitting (some (1, k)) = k + 30 ∧
    Decision.declareStateOfWar.requires = .twoThirdsAll := by
  simp [latestFirstSitting, Decision.requires]

theorem first_sitting_has_no_upper_bound (bound : Nat) :
    ∃ s, bound < latestFirstSitting s :=
  ⟨some (1, bound + 1), by simp [latestFirstSitting]; omega⟩

/-- Without a state of war or emergency the old Parliament is gone within 30 days. -/
theorem normally_thirty_days : latestFirstSitting none = 30 := rfl

/-! ## 9. In a state of war a decree is bound by the Fundamental Law alone (Art. 52–53) -/

/-- What can limit a Government decree. -/
inductive Limit
  | fundamentalLaw
  /-- the Act on the special legal order (52(5)), which defines the "extraordinary measures" -/
  | specialOrderAct
  | anyOtherAct
deriving Repr, DecidableEq

/-- Art. 52(1): the Fundamental Law cannot be suspended. Art. 53(1): a decree may suspend
"some Acts" and depart from "statutory provisions"; the text exempts no Act, and the Act of
Art. 52(5) is an ordinary one. -/
def binds (r : SpecialOrder.Regime) (authorised : Bool) : Limit → Bool
  | .fundamentalLaw => true
  | .specialOrderAct | .anyOtherAct => !SpecialOrder.decreeOverridesStatute r authorised

/-- In a state of war or emergency the only limit left on a decree is the Fundamental Law: the
non-suspendable rights (52(2)), the continued working of Parliament and the Court (52(3)–(4)),
and Parliament's power to repeal the decree (53(3)). -/
theorem war_decree_bound_only_by_the_fundamental_law (l : Limit) (h : binds .war false l = true) :
    l = .fundamentalLaw := by
  cases l <;> simp_all [binds, SpecialOrder.decreeOverridesStatute]

theorem normally_every_act_binds (l : Limit) : binds .normal false l = true := by
  cases l <;> simp [binds, SpecialOrder.decreeOverridesStatute]

end FL.Paradoxes
