import FundamentalLaw.TextAudit
import FundamentalLaw.Parliament
import FundamentalLaw.Legislation
import FundamentalLaw.Amendment
import FundamentalLaw.Referendum
import FundamentalLaw.President
import FundamentalLaw.Powers
import FundamentalLaw.Government
import FundamentalLaw.Offices
import FundamentalLaw.Court
import FundamentalLaw.Budget
import FundamentalLaw.SpecialOrder
import FundamentalLaw.Hierarchy
import FundamentalLaw.LocalGov
import FundamentalLaw.Citizenship
import FundamentalLaw.Rights
import FundamentalLaw.Duties
import FundamentalLaw.PowerMap
import FundamentalLaw.Coverage
import FundamentalLaw.Collisions
import FundamentalLaw.Overlaps
import FundamentalLaw.Paradoxes
import FundamentalLaw.Goedel

/-!
# Consistency and a worked scenario

The rules are encoded as definitions, not axioms, so the model cannot be inconsistent in the
logical sense: Lean checks below that the main results use only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) or none at all.

The more useful question is whether the rules can all be satisfied **together**, without one
forcing a violation of another. `scenario` is one parliamentary term in which a President is
elected, a Government is formed at the first attempt, a budget, a cardinal law and an amendment
pass, the President uses both interventions on a law, a referendum is held, a state of danger is
declared, extended and ended, and a Constitutional Court judge is elected. Every step is checked
against the rules.
-/

namespace FL.Consistency

open FL

structure Scenario where
  presidentEndorsements : List Nat
  presidentRound1 : Nat
  formation : List (Government.Proposal String)
  pmElection : Vote
  budgetBefore : Budget.Fiscal
  budgetAfter : Budget.Fiscal
  budgetVote : Vote
  cardinalLaw : Vote
  amendment : Amendment.Amendment String
  vetoSequence : List Legislation.PresAction
  referendum : Referendum.Tally
  specialOrder : List SpecialOrder.Period
  judgeElection : Vote
  mpCareer : List Nat

def scenario : Scenario where
  presidentEndorsements := [45, 60]
  presidentRound1 := 140
  formation := [⟨0, "nominee", true⟩]
  pmElection := ⟨199, 196, 135⟩
  budgetBefore := ⟨73, 100⟩
  budgetAfter := ⟨72, 100⟩
  budgetVote := ⟨199, 190, 120⟩
  cardinalLaw := ⟨199, 180, 131⟩
  amendment := ⟨"Article X is replaced by ...", ⟨.government, ⟨199, 190, 134⟩, true⟩⟩
  vetoSequence := [.returnToParliament, .referProcedural]
  referendum := ⟨8000000, 3300000, 1200000⟩
  specialOrder :=
    [⟨.danger, 30, true, .none⟩, ⟨.danger, 90, true, .parliament ⟨199, 150, 120⟩⟩,
     ⟨.normal, 300, false, .none⟩]
  judgeElection := ⟨199, 180, 134⟩
  mpCareer := [48, 48, 48]

theorem scenario_lawful :
    (∀ c ∈ scenario.presidentEndorsements, 199 ≤ 5 * c) ∧
    President.total scenario.presidentEndorsements ≤ 199 ∧
    President.round1Elects 199 scenario.presidentRound1 = true ∧
    Government.deadlinesKept 0 scenario.formation = true ∧
    Decision.electPrimeMinister.passes scenario.pmElection = true ∧
    Budget.budgetLawful .lexSpecialis false scenario.budgetBefore scenario.budgetAfter = true ∧
    Decision.ordinaryLaw.passes scenario.budgetVote = true ∧
    Decision.cardinalLaw.passes scenario.cardinalLaw = true ∧
    Amendment.outcome scenario.amendment true true = .inForce ∧
    Legislation.Lawful Legislation.fresh scenario.vetoSequence ∧
    Referendum.result scenario.referendum = .yesBinding ∧
    SpecialOrder.lawfulFrom .normal scenario.specialOrder = true ∧
    Decision.electConstitutionalJudge.passes scenario.judgeElection = true ∧
    Parliament.careerLawful 0 0 scenario.mpCareer = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, Legislation.two_interventions_possible, by decide, by decide, by decide,
    by decide⟩

end FL.Consistency

-- Axiom audit: none of the results depends on `sorry` or on added axioms.
#print axioms FL.Consistency.scenario_lawful
#print axioms FL.TextAudit.all_refs_resolve
#print axioms FL.TextAudit.every_phrase_is_modelled
#print axioms FL.TextAudit.every_qualified_decision_is_in_text
#print axioms FL.TextAudit.closing_23_names_abolished_regimes
#print axioms FL.thresholds_nontrivial
#print axioms FL.cardinal_min_199
#print axioms FL.blocks_twoThirdsAll_iff
#print axioms FL.tier_100_boycott
#print axioms FL.Parliament.boycott_trap
#print axioms FL.Parliament.at_most_three_mandates
#print axioms FL.Parliament.always_a_parliament
#print axioms FL.Amendment.two_thirds_can_enact_anything
#print axioms FL.Amendment.path_to_single_actor
#print axioms FL.Amendment.court_blind_to_content
#print axioms FL.Legislation.president_at_most_two_interventions
#print axioms FL.Legislation.president_and_court_delay_at_most_50_days
#print axioms FL.Referendum.boycott_always_works
#print axioms FL.Referendum.two_thirds_can_override_a_referendum
#print axioms FL.President.at_most_five_candidates
#print axioms FL.President.gap_during_removal
#print axioms FL.President.vacancy_can_persist
#print axioms FL.President.suspension_has_no_time_limit
#print axioms FL.Powers.checks_need_no_countersignature
#print axioms FL.Government.eight_year_limit_gap
#print axioms FL.Government.dissolution_only_on_triggers
#print axioms FL.Government.president_can_force_dissolution
#print axioms FL.Offices.blockable_offices_have_no_stand_in
#print axioms FL.Offices.third_blocks_two_thirds_office
#print axioms FL.Court.override
#print axioms FL.Court.opposition_band
#print axioms FL.Budget.cumulative_reading_ignores_36_5
#print axioms FL.Budget.debt_trap_gives_dissolution
#print axioms FL.SpecialOrder.war_suspends_elections_indefinitely
#print axioms FL.SpecialOrder.danger_redeclaration
#print axioms FL.SpecialOrder.president_can_declare_war
#print axioms FL.Hierarchy.hierarchy_is_strict_order
#print axioms FL.Hierarchy.unranked_pairs
#print axioms FL.Citizenship.G3_consistent_only_if_deprivation_is_permanent
#print axioms FL.Rights.dignity_never_suspended
#print axioms FL.Rights.priorities_acyclic
#print axioms FL.Rights.interpretation_decides
#print axioms FL.Duties.deadlines_without_consequence
#print axioms FL.LocalGov.council_dissolved_against_court_opinion
#print axioms FL.President.plurality_elects_president
#print axioms FL.PowerMap.within_reach_of_a_majority
#print axioms FL.PowerMap.dividing_line
#print axioms FL.Coverage.coverage
#print axioms FL.Collisions.all_collisions
#print axioms FL.Collisions.census
#print axioms FL.Collisions.open_collisions
#print axioms FL.Collisions.every_collision_has_a_situation
#print axioms FL.Overlaps.prosecution_is_duplicated
#print axioms FL.Overlaps.some_method_always_complies
#print axioms FL.Overlaps.third_topples_government_on_tied_vote
#print axioms FL.Overlaps.standing_orders_can_entrench
#print axioms FL.Paradoxes.no_literal_reading
#print axioms FL.Paradoxes.third_mandate_ends_when_won
#print axioms FL.Paradoxes.caretaker_outlasts_the_limit
#print axioms FL.Paradoxes.c2_has_no_forum
#print axioms FL.Paradoxes.outgoing_parliament_can_stay
#print axioms FL.Paradoxes.every_duty_can_fail_lawfully
#print axioms FL.Goedel.capture_reachable_iff
#print axioms FL.Goedel.lawful_capture_iff
#print axioms FL.Goedel.closed_never_captured
#print axioms FL.Goedel.hungary_one_step
#print axioms FL.Goedel.hungary_lawful_iff
#print axioms FL.Goedel.enforcement_has_a_last_line
#print axioms FL.Goedel.some_test_is_stated_by_no_clause
