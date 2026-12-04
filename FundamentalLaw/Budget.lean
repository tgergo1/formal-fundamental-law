import FundamentalLaw.Government
import FundamentalLaw.TextAudit

/-!
# Public finances: the debt rule and the budget (Art. 36, 37, 3(3)b)

* Art. 36(4): Parliament may not adopt a budget as a result of which state debt would exceed half
  of GDP.
* Art. 36(5): as long as state debt exceeds half of GDP, Parliament may only adopt a budget that
  reduces the ratio of state debt to GDP.
* Art. 36(6): derogation from (4) and (5) only in a special legal order, to the extent necessary
  to mitigate its consequences, or in a lasting and significant downturn of the national economy,
  to the extent necessary to restore balance.
* Art. 36(7): if no budget is adopted by the start of the calendar year, the Government may
  collect revenue and make expenditure pro rata within last year's appropriations.
* Art. 3(3)b: the President may dissolve Parliament if it has not adopted the budget for the year
  by 31 March.
* Art. 37(7): consent to EU borrowing that creates a payment obligation for Hungary needs an
  individual resolution by two-thirds of all MPs and an individual Government decision.

Debt and GDP are natural numbers in any common unit; ratios are compared by cross-multiplication.
Whether the Art. 36(6) exception applies is an uninterpreted boolean.
-/

namespace FL.Budget

open FL

structure Fiscal where
  debt : Nat
  gdp : Nat
deriving Repr, DecidableEq

/-- State debt exceeds half of GDP. -/
def over (f : Fiscal) : Bool := decide (f.gdp < 2 * f.debt)

/-- The debt-to-GDP ratio of `new` is strictly lower than that of `old`. -/
def reduces (old new : Fiscal) : Bool := decide (new.debt * old.gdp < old.debt * new.gdp)

/-- Art. 36(4), on the situation the budget produces. -/
def rule4 (new : Fiscal) : Bool := !over new

/-- Art. 36(5). -/
def rule5 (old new : Fiscal) : Bool := !over old || reduces old new

/-- Two ways to read paragraphs (4) and (5) together. -/
inductive Reading
  /-- Both apply at once, as the words say. -/
  | cumulative
  /-- (5) replaces (4) while the debt is above the limit. -/
  | lexSpecialis
deriving Repr, DecidableEq

def budgetLawful (r : Reading) (exception : Bool) (old new : Fiscal) : Bool :=
  exception ||
    match r with
    | .cumulative => rule4 new && rule5 old new
    | .lexSpecialis => if over old then reduces old new else rule4 new

/-- If the old ratio is above one half and the new one is not, the ratio fell. -/
theorem under_limit_reduces (old new : Fiscal) (hg : 0 < new.gdp) (ho : over old = true)
    (hn : over new = false) : reduces old new = true := by
  simp only [over, reduces, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at *
  have h1 : 2 * new.debt * old.gdp ≤ new.gdp * old.gdp := Nat.mul_le_mul_right _ hn
  have h2 : new.gdp * old.gdp < new.gdp * (2 * old.debt) := Nat.mul_lt_mul_of_pos_left ho hg
  have e1 : 2 * new.debt * old.gdp = 2 * (new.debt * old.gdp) := Nat.mul_assoc _ _ _
  have e2 : new.gdp * (2 * old.debt) = 2 * (old.debt * new.gdp) := by
    rw [Nat.mul_left_comm, Nat.mul_comm new.gdp]
  omega

/-- **Finding: read literally, Art. 36(5) is empty.** If both paragraphs apply at once, a budget
is lawful exactly when it leaves debt at or below half of GDP: paragraph (5) never adds or removes
anything. So with debt above the limit, the literal reading demands that one budget bring it all
the way down to 50%. -/
theorem cumulative_reading_ignores_36_5 (exception : Bool) (old new : Fiscal)
    (hg : 0 < new.gdp) :
    budgetLawful .cumulative exception old new = (exception || rule4 new) := by
  cases exception
  · simp only [budgetLawful, Bool.false_or, rule4, rule5]
    cases hn : over new
    · cases ho : over old
      · rfl
      · simp [under_limit_reduces old new hg ho hn]
    · rfl
  · rfl

/-- The two readings come apart exactly in the usual case of a country above the limit: a budget
taking debt from 73% to 72% of GDP is lawful under one and unlawful under the other. Only the
second reading gives paragraph (5) any effect. -/
theorem readings_differ :
    budgetLawful .lexSpecialis false ⟨73, 100⟩ ⟨72, 100⟩ = true ∧
    budgetLawful .cumulative false ⟨73, 100⟩ ⟨72, 100⟩ = false := by decide

/-- Below the limit the two readings agree. -/
theorem readings_agree_below_limit (exception : Bool) (old new : Fiscal)
    (h : over old = false) :
    budgetLawful .cumulative exception old new = budgetLawful .lexSpecialis exception old new := by
  simp [budgetLawful, rule5, h]

/-- Under either reading, while debt is above the limit and no exception applies, a lawful budget
must lower the debt ratio. -/
theorem must_reduce_when_over (r : Reading) (old new : Fiscal) (hg : 0 < new.gdp)
    (ho : over old = true) (h : budgetLawful r false old new = true) :
    reduces old new = true := by
  cases r
  · rw [cumulative_reading_ignores_36_5 false old new hg] at h
    simp [rule4] at h
    exact under_limit_reduces old new hg ho h
  · simpa [budgetLawful, ho] using h

/-! ## The debt rule as a dissolution trigger -/

/-- **A debt trap hands the President a dissolution right.** If debt is above the limit, no
exception applies, and none of the budgets Parliament is able to pass would lower the ratio, then
Parliament cannot lawfully adopt any of them; once 31 March passes without a budget, the
President may dissolve Parliament (Art. 3(3)b). Which budgets are politically feasible is an
arbitrary list. -/
theorem debt_trap_gives_dissolution (r : Reading) (old : Fiscal) (feasible : List Fiscal)
    (ho : over old = true) (hpos : ∀ b ∈ feasible, 0 < b.gdp)
    (hnone : ∀ b ∈ feasible, reduces old b = false) :
    (∀ b ∈ feasible, budgetLawful r false old b = false) ∧
    Government.presidentMayDissolve
      { daysSinceFirstPMProposal := none, pmElected := true,
        afterMarch31WithoutBudget := true, budgetAdopted := false,
        warOrEmergency := false } = true := by
  refine ⟨fun b hb => ?_, by decide⟩
  cases h : budgetLawful r false old b
  · rfl
  · have := must_reduce_when_over r old b (hpos b hb) ho h
    rw [hnone b hb] at this; cases this

/-! ## No shutdown -/

/-- Art. 36(7): monthly spending authority without a budget, pro rata of last year's. -/
def interimCeiling (lastYearAppropriation monthsElapsed : Nat) : Nat :=
  lastYearAppropriation * monthsElapsed / 12

/-- Without a budget the state keeps running at last year's level; there is no shutdown. -/
theorem no_shutdown (a : Nat) : interimCeiling a 12 = a := by simp [interimCeiling]

/-! ## Review of budget laws -/

/-- Paragraphs 37(4) and 37(5) are empty in the current text, so the Fundamental Law itself puts no
special limit on the Constitutional Court's review of budget and tax laws (Art. 24 applies in
full). -/
theorem no_fiscal_carve_out_in_text :
    TextAudit.live ⟨2, 37, 4, 0⟩ = false ∧ TextAudit.live ⟨2, 37, 5, 0⟩ = false ∧
    TextAudit.found ⟨2, 37, 4, 0⟩ = true := by decide +kernel

/-- The former slot for the Fiscal Council's role in adopting the budget, Art. 44(3), is empty too:
the Council "takes part in preparing" the budget (44(2)) and holds no veto in the text. -/
theorem no_fiscal_council_veto_in_text : TextAudit.live ⟨2, 44, 3, 0⟩ = false := by
  decide +kernel

end FL.Budget
