import FundamentalLaw.Amendment

/-!
# The national referendum (Art. 8, XXIII(9))

* Art. 8(1): on the initiative of at least 200,000 electors Parliament **orders** a national
  referendum; on the initiative of the President, the Government or 100,000 electors it **may**
  order one. The decision of a valid and successful referendum binds Parliament.
* Art. 8(2): the subject must be within Parliament's functions and powers.
* Art. 8(3): no referendum on (a) amending the Fundamental Law; (b) the budget, taxes, duties,
  contributions, customs, central conditions of local taxes; (c) the content of the election
  laws; (d) obligations under international treaties; (e) personnel and organisational matters
  within Parliament's competence; (f) the dissolution of Parliament; (g) the dissolution of a
  representative body; (h) declaring a war situation, peace, a state of war or of emergency;
  (i) participation in military operations; (j) general amnesty.
* Art. 8(4): the referendum is **valid** if more than half of all electors cast a valid vote, and
  **successful** if more than half of the valid votes give the same answer.
-/

namespace FL.Referendum

open FL

/-! ## Who can start one -/

inductive Initiator
  | electors (signatures : Nat)
  | president
  | government
  | mp   -- no right of initiative
deriving Repr, DecidableEq

inductive Duty | mustOrder | mayOrder | noInitiative
deriving Repr, DecidableEq

/-- Art. 8(1). -/
def duty : Initiator → Duty
  | .electors n => if 200000 ≤ n then .mustOrder else if 100000 ≤ n then .mayOrder
                   else .noInitiative
  | .president | .government => .mayOrder
  | .mp => .noInitiative

/-- Only electors can force a referendum; MPs, a parliamentary minority and the opposition have
no initiative, and the President and the Government depend on Parliament's majority. -/
theorem only_electors_can_force (i : Initiator) (h : duty i = .mustOrder) :
    ∃ n, i = .electors n ∧ 200000 ≤ n := by
  cases i with
  | electors n =>
    refine ⟨n, rfl, ?_⟩
    simp only [duty] at h
    split at h
    · assumption
    · split at h <;> cases h
  | president => cases h
  | government => cases h
  | mp => cases h

/-! ## What it can be about -/

inductive Subject
  | amendFundamentalLaw      -- 8(3)a
  | budgetOrTaxes            -- 8(3)b
  | electionLaws             -- 8(3)c
  | treatyObligation         -- 8(3)d
  | personnelOrOrganisation  -- 8(3)e
  | dissolveParliament       -- 8(3)f
  | dissolveLocalCouncil     -- 8(3)g
  | warPeaceSpecialOrder     -- 8(3)h
  | militaryOperations       -- 8(3)i
  | amnesty                  -- 8(3)j
  | outsideParliamentsPowers -- 8(2)
  | ordinaryLegislation      -- anything else within Parliament's powers
deriving Repr, DecidableEq

def allowed : Subject → Bool
  | .ordinaryLegislation => true
  | _ => false

/-- **The electorate cannot use a referendum to change the rules of the game.** The constitution,
the election laws, who holds office, the dissolution of Parliament and the special legal order are
all excluded. -/
theorem rules_of_the_game_excluded :
    allowed .amendFundamentalLaw = false ∧ allowed .electionLaws = false ∧
    allowed .personnelOrOrganisation = false ∧ allowed .dissolveParliament = false ∧
    allowed .warPeaceSpecialOrder = false := by decide

/-! ## Validity and result (Art. 8(4)) -/

structure Tally where
  electorate : Nat
  yes : Nat
  no : Nat
deriving Repr, DecidableEq

def Tally.WF (t : Tally) : Prop := t.yes + t.no ≤ t.electorate

/-- More than half of all electors cast a valid vote. -/
def valid (t : Tally) : Bool := decide (t.electorate < 2 * (t.yes + t.no))

inductive Result | yesBinding | noBinding | notBinding
deriving Repr, DecidableEq

def result (t : Tally) : Result :=
  if valid t && decide (t.no < t.yes) then .yesBinding
  else if valid t && decide (t.yes < t.no) then .noBinding
  else .notBinding

/-- A binding result needs the winning side to be **more than a quarter of all electors**. -/
theorem binding_needs_quarter (t : Tally) (h : result t = .yesBinding) :
    t.electorate < 4 * t.yes := by
  simp only [result, valid] at h
  split at h
  · rename_i hc; simp at hc; omega
  · split at h <;> cases h

/-- ... and a quarter plus a bit is enough, if the other side nearly matches it. -/
theorem quarter_is_tight : result ⟨8000000, 2000001, 2000000⟩ = .yesBinding := by decide

/-- **The no-show paradox.** With 40% of electors for and 15% against, the measure is carried if
the opponents vote and fails if they stay home. Opponents of a referendum question do better by
abstaining than by voting no, whenever supporters alone are short of half the electorate. -/
theorem no_show_paradox :
    result ⟨100, 40, 15⟩ = .yesBinding ∧ result ⟨100, 40, 0⟩ = .notBinding := by decide

/-- The general form: if the supporters are at most half the electorate, a boycott by all
opponents always defeats the question, however small the opposition. -/
theorem boycott_always_works (n y : Nat) (h : 2 * y ≤ n) : result ⟨n, y, 0⟩ = .notBinding := by
  simp [result, valid]; omega

/-- ... while voting no only helps the opponents if they outnumber the supporters. -/
theorem voting_no_helps_only_a_majority (n y o : Nat) (h : n < 2 * (y + o)) (ho : o < y) :
    result ⟨n, y, o⟩ = .yesBinding := by
  simp [result, valid]; omega

/-! ## How firmly does the result bind? -/

/-- The result binds Parliament (Art. 8(1)), but a two-thirds majority can write the opposite into
the Fundamental Law: an amendment cannot be put to a referendum (8(3)a), cannot be reviewed for
its content (24(5)) and enters into force whatever anyone else does. -/
theorem two_thirds_can_override_a_referendum {C : Type} (n : Nat) (hn : 0 < n) (opposite : C) :
    allowed .amendFundamentalLaw = false ∧
    ∃ a : Amendment.Amendment C, a.content = opposite ∧
      ∀ pr pet, Amendment.outcome a pr pet = .inForce := by
  obtain ⟨a, h1, _, h3⟩ := Amendment.two_thirds_can_enact_anything n hn opposite
  exact ⟨rfl, a, h1, h3⟩

end FL.Referendum
