import FundamentalLaw.Offices
import FundamentalLaw.President
import FundamentalLaw.Powers

/-!
# Who controls what: a bare majority against two-thirds

This file puts the office table, the election rules and the President's powers together and asks
which offices a bloc with more than half of the seats (but less than two-thirds) can fill, either
directly or through an officeholder it can install.
-/

namespace FL.PowerMap

open FL FL.Offices

/-- Can a bloc that wins every simple- and absolute-majority vote, and every plurality, fill the
office? It elects the President in the second round (`President.plurality_elects_president`), so
everything the President does alone or with the Government's countersignature is within reach,
and so is everything its Prime Minister appoints. -/
def majorityCanFill (o : Office) : Bool :=
  match (rules o).selection with
  | .parliament d =>
      d.requires == .simple || d.requires == .absolute || o == .president
  | .presidentAlone | .presidentCountersigned | .primeMinister => true
  | .peers | .voters => false

/-- **What a bare majority can staff**: the presidency, the Government, the Speaker's chair, every
new judge, the Governor of the National Bank, the Fiscal Council's President and the heads of the
regulators. -/
theorem within_reach_of_a_majority :
    Office.all.filter majorityCanFill =
      [.president, .primeMinister, .minister, .speaker, .judge, .mnbGovernor,
       .fiscalCouncilPresident, .regulatorHead] := by decide

/-- **What it cannot staff**: the Constitutional Court, the heads of the Kúria and of court
administration, the Prosecutor General, the Commissioner for Fundamental Rights and deputies, the
State Audit Office and the Asset Recovery Office (all two-thirds of all MPs), plus the offices
filled by the Court's members or by the voters. -/
theorem out_of_reach_of_a_majority :
    Office.all.filter (fun o => !majorityCanFill o) =
      [.ccMember, .ccPresident, .curiaPresident, .obhPresident, .prosecutorGeneral, .ombudsman,
       .ombudsmanDeputy, .auditOfficePresident, .assetOfficeHead, .mp, .mayor] := by decide

/-- The dividing line is exactly the two-thirds rule: among the offices Parliament or the
executive fills, a majority can staff an office if and only if it is not a two-thirds office other
than the presidency. -/
theorem dividing_line (o : Office) (h : (rules o).selection ≠ .peers)
    (h' : (rules o).selection ≠ .voters) :
    majorityCanFill o = true ↔ (o ∉ twoThirdsOffices ∨ o = .president) := by
  cases o <;> simp_all [rules] <;> decide

/-- The President elected by that majority holds, without any countersignature, the powers that
check Parliament and the Government. -/
theorem majority_president_holds_the_checks :
    President.round2 100 99 = .firstWins ∧
    Powers.needsCountersignature .dissolveParliament = false ∧
    Powers.needsCountersignature .referOrReturnLaw = false ∧
    Powers.needsCountersignature .nominate = false ∧
    Powers.needsCountersignature .appointJudges = false := by decide

/-- A two-thirds bloc wins every election Parliament holds for an office. -/
theorem two_thirds_fills_everything (o : Office) :
    match (rules o).selection with
    | .parliament d => d.passes ⟨199, 133, 133⟩ = true
    | _ => True := by
  cases o <;> simp [rules] <;> decide

end FL.PowerMap
