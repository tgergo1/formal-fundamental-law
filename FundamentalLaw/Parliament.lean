import FundamentalLaw.Thresholds

/-!
# Parliament: elections, mandates and term limits (Art. 2–5, XXIII, closing point 39)

* Art. 2(3): general elections are held in April or May of the fourth year after the election of
  the previous Parliament (except after a dissolution).
* Art. 3(1): Parliament's mandate runs from its constituent sitting to the constituent sitting of
  the next Parliament; the President convenes the constituent sitting within 30 days of the
  election.
* Art. 3(2): Parliament may dissolve itself; 3(6): a new Parliament is elected within 90 days of
  dissolution.
* Art. 4(3): an MP's mandate ends with Parliament's mandate, on death, on incompatibility, on
  resignation, when the conditions of eligibility no longer hold, or **(f) if the MP has not
  taken part in Parliament's work for a year**. Art. 4(4): Parliament finds ineligibility,
  incompatibility and the year of absence by two-thirds of the MPs present.
* Art. XXIII(2): a person who has held an MP's mandate for a total of at least twelve years, or
  who has been elected an MP at at least three elections, may not be elected. Closing point 39:
  this does not affect mandates held when the seventeenth amendment entered into force.
-/

namespace FL.Parliament

open FL

/-! ## Continuity and the calendar -/

/-- A Parliament, by the day of its constituent sitting. Its mandate lasts until the next one's
constituent sitting (Art. 3(1)), so mandates tile the timeline with no gap. -/
def mandateHolder (sittings : List Nat) (day : Nat) : Option Nat :=
  (sittings.filter (· ≤ day)).getLast?

/-- **There is always a Parliament.** From the first constituent sitting on, on every day some
Parliament holds the mandate, including after a dissolution and until the next one convenes. -/
theorem always_a_parliament (first : Nat) (later : List Nat) (day : Nat) (h : first ≤ day) :
    (mandateHolder (first :: later) day).isSome = true := by
  unfold mandateHolder
  have hmem : first ∈ (first :: later).filter (· ≤ day) := by simp [h]
  cases hl : (first :: later).filter (· ≤ day) with
  | nil => rw [hl] at hmem; cases hmem
  | cons a t => simp [List.getLast?_cons]

/-- After a dissolution the next Parliament sits within 120 days: an election within 90 days
(Art. 3(6)) and the constituent sitting within 30 days of it (Art. 3(1)). -/
theorem new_parliament_within_120_days (dissolved election sitting : Nat)
    (h1 : election ≤ dissolved + 90) (h2 : sitting ≤ election + 30) :
    sitting ≤ dissolved + 120 := by omega

/-- Months between two regular general elections: each falls in April or May, four calendar
years apart, so the interval is 47 to 49 months. -/
theorem regular_interval (m1 m2 : Nat) (h1 : m1 = 4 ∨ m1 = 5) (h2 : m2 = 4 ∨ m2 = 5) :
    47 ≤ 48 + m2 - m1 ∧ 48 + m2 - m1 ≤ 49 := by omega

/-! ## The MP term limit (Art. XXIII(2)) -/

/-- May a person stand, having already served `monthsServed` months as an MP and won
`electionsWon` parliamentary elections? -/
def mayStand (monthsServed electionsWon : Nat) : Bool :=
  decide (monthsServed < 144) && decide (electionsWon < 3)

/-- A career as the list of months served in each mandate won, in order. It is lawful if the
person could stand at each election. -/
def careerLawful : (served won : Nat) → List Nat → Bool
  | _, _, [] => true
  | served, won, m :: rest => mayStand served won && careerLawful (served + m) (won + 1) rest

theorem career_bound (served won : Nat) (c : List Nat) (h : careerLawful served won c = true) :
    won + c.length ≤ 3 ∨ c = [] := by
  induction c generalizing served won with
  | nil => exact Or.inr rfl
  | cons m rest ih =>
    simp only [careerLawful, Bool.and_eq_true, mayStand, decide_eq_true_eq] at h
    rcases ih _ _ h.2 with h3 | h3
    · left; simp; omega
    · left; subst h3; simp; omega

/-- **Nobody can be elected an MP more than three times.** -/
theorem at_most_three_mandates (c : List Nat) (h : careerLawful 0 0 c = true) : c.length ≤ 3 := by
  rcases career_bound 0 0 c h with h | h
  · omega
  · subst h; simp

/-- **The limit counts elections, not years.** Three short Parliaments use up the limit: a person
elected three times is barred even after serving only 18 months in total. -/
theorem three_short_parliaments :
    careerLawful 0 0 [6, 6, 6] = true ∧ mayStand 18 3 = false := by decide

/-- In regular times three mandates last 141 to 147 months, so the two limbs of the rule nearly
coincide; the twelve-year limb bites first only when a Parliament's term is stretched, as Art.
55(1) allows in a state of war or emergency. -/
theorem twelve_year_limb_needs_a_long_term :
    mayStand 96 2 = true ∧ mayStand 144 2 = false := by decide

/-- A lawful career has no upper bound in time, because one mandate can be prolonged without limit
(see `FL.SpecialOrder.term_unbounded`). -/
theorem career_length_unbounded (n : Nat) : careerLawful 0 0 [n] = true := by
  simp [careerLawful, mayStand]

/-- How past elections are counted. Closing point 39 only says that mandates held at the entry
into force are unaffected; it does not say whether earlier elections count towards the three. -/
inductive Counting | countsEarlierElections | startsFromZero
deriving Repr, DecidableEq

def mayStandNext (c : Counting) (electionsWonBefore2026Oct : Nat) : Bool :=
  match c with
  | .countsEarlierElections => mayStand 0 electionsWonBefore2026Oct
  | .startsFromZero => true

/-- **Finding: the transitional rule leaves the count open.** For an MP already elected three
times before the amendment, the two readings give opposite answers at the next election. -/
theorem transitional_counting_matters :
    mayStandNext .countsEarlierElections 3 = false ∧ mayStandNext .startsFromZero 3 = true := by
  decide

/-- **Repeated dissolutions retire a whole political class.** Each general election counts. If
Parliament is dissolved and re-elected three times with the same people winning, none of them may
stand again, however short the three Parliaments were. -/
theorem three_dissolutions_bar_everyone (months : List Nat) (h : months.length = 3) :
    mayStand (months.foldr (· + ·) 0) months.length = false := by
  simp [mayStand, h]

/-! ## Losing a mandate by staying away (Art. 4(3)f, 4(4)) -/

/-- What "the Members of Parliament" means in a threshold when seats have fallen vacant. The text
does not say. How and when vacancies are refilled is left to cardinal law and is not modelled. -/
inductive SeatCount
  /-- The number of seats fixed by law. -/
  | statutorySeats
  /-- The MPs currently holding a mandate. -/
  | sittingMembers
deriving Repr, DecidableEq

def denominator (c : SeatCount) (statutory vacant : Nat) : Nat :=
  match c with
  | .statutorySeats => statutory
  | .sittingMembers => statutory - vacant

/-- **Finding: a year-long boycott is self-defeating.** Take any bloc `b` holding more than half
of `n` seats and facing a total boycott by the rest.

1. The bloc alone is a quorum and is "two-thirds of those present", so it can find that the
   boycotting MPs have not taken part in Parliament's work for a year and have lost their mandates
   (Art. 4(3)f, 4(4)).
2. If "the Members of Parliament" means the sitting members, then until the seats are refilled the
   bloc is two-thirds of all MPs and can amend the Fundamental Law.

The fact of a year's absence and the timing of by-elections are outside the model. -/
theorem boycott_trap (n b : Nat) (hmaj : n < 2 * b) (hb : b ≤ n) :
    Decision.mpMandateLoss.passes ⟨n, b, b⟩ = true ∧
    Decision.amendFundamentalLaw.passes ⟨denominator .sittingMembers n (n - b), b, b⟩ = true := by
  simp [Decision.passes, Decision.requires, denominator]
  omega

/-- With 199 seats: 120 MPs are short of two-thirds; after finding 19 absentees to have lost
their mandates, the same 120 are two-thirds of the 180 sitting members. Under the other reading
the denominator stays 199 and nothing changes. -/
theorem boycott_trap_199 :
    Decision.amendFundamentalLaw.passes ⟨199, 120, 120⟩ = false ∧
    Decision.mpMandateLoss.passes ⟨199, 120, 120⟩ = true ∧
    Decision.amendFundamentalLaw.passes ⟨denominator .sittingMembers 199 19, 120, 120⟩ = true ∧
    Decision.amendFundamentalLaw.passes ⟨denominator .statutorySeats 199 19, 120, 120⟩ = false := by
  decide

/-- If 67 of the others attend and vote no, nobody can strip a mandate. -/
theorem mandate_safe_when_present (v : Vote) (hs : v.seats = 199) (hv : v.WF)
    (hopp : v.yes + 67 ≤ v.present) : Decision.mpMandateLoss.passes v = false := by
  cases h : Decision.mpMandateLoss.passes v
  · rfl
  · simp only [Decision.passes, Decision.requires, passes_twoThirdsPresent] at h
    have := hv.2; omega

end FL.Parliament
