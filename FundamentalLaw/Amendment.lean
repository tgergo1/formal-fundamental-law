import FundamentalLaw.Thresholds

/-!
# Adopting and amending the Fundamental Law (Art. S, 8(3)a, 9(3)i, 24(5)–(6))

* Art. S(1): proposals may come from the President, the Government, a parliamentary
  committee or an MP.
* Art. S(2): adoption needs two-thirds of all MPs.
* Art. S(3): the Speaker signs within 5 days; the President signs within 5 days, or, if they
  think the *procedural* requirements were broken, refers it to the Constitutional Court; if the
  Court finds no violation the President signs without delay. The President has no political veto
  over an amendment (contrast Art. 6(5) for ordinary laws).
* Art. 8(3)a: no national referendum may be held on amending the Fundamental Law.
* Art. 24(5): the Court may review the Fundamental Law and its amendments **only** for the
  procedural requirements of their making and promulgation; before promulgation at the request of
  the President, within 30 days after promulgation at the request of the Government, a quarter of
  the MPs, the President of the Kúria, the Prosecutor General, the President of the National Asset
  Recovery and Protection Office, or the Commissioner for Fundamental Rights.
* Art. 24(6): a procedural violation found before promulgation sends the text back to Parliament;
  found after promulgation, the Court annuls it.

The text contains no unamendable ("eternity") clause, which is why the content of an amendment is
an arbitrary value of a type parameter here.
-/

namespace FL.Amendment

open FL

/-- Art. S(1). -/
def mayPropose : Actor → Bool
  | .president | .government | .committee | .mp => true
  | _ => false

/-- Art. 8(3)a: a national referendum on amending the Fundamental Law is not allowed. -/
def referendumOnAmendmentAllowed : Bool := false

/-- **Who can amend.** Neither the electorate (no initiative, no referendum) nor any organ other
than Parliament takes part in adopting an amendment. -/
theorem only_parliament_adopts :
    mayPropose .electorate = false ∧ referendumOnAmendmentAllowed = false ∧
    Decision.amendFundamentalLaw.requires = .twoThirdsAll := by decide

/-- Everything the Constitutional Court may look at when reviewing an amendment (Art. 24(5)):
the procedural record. `otherProceduralOK` abstracts every other procedural requirement
(e.g. the Speaker's 5-day signature in Art. S(3)). -/
structure ProcRecord where
  proposer : Actor
  vote : Vote
  otherProceduralOK : Bool
deriving Repr, DecidableEq

def ProcRecord.valid (r : ProcRecord) : Bool :=
  mayPropose r.proposer && Decision.amendFundamentalLaw.passes r.vote && r.otherProceduralOK

/-- An amendment: arbitrary content plus its procedural record. -/
structure Amendment (Content : Type) where
  content : Content
  record : ProcRecord

/-- Art. 24(5): the Court's finding depends only on the procedural record. -/
def courtFindsViolation {C : Type} (a : Amendment C) : Bool := !a.record.valid

/-- **Non-interference.** Two amendments with the same procedural record get the same ruling,
whatever they say. The Court cannot reach the substance of an amendment. -/
theorem court_blind_to_content {C : Type} (a b : Amendment C) (h : a.record = b.record) :
    courtFindsViolation a = courtFindsViolation b := by
  simp [courtFindsViolation, h]

inductive Outcome
  | inForce      -- promulgated and not annulled
  | redebate     -- 24(6)a: sent back to Parliament before promulgation
  | annulled     -- 24(6)b: annulled after promulgation
deriving Repr, DecidableEq

/-- The fate of an adopted amendment, given whether the President refers it before signing
(S(3), 24(5)a) and whether an entitled petitioner challenges it within 30 days (24(5)b). -/
def outcome {C : Type} (a : Amendment C) (presidentRefers petitionWithin30Days : Bool) : Outcome :=
  if presidentRefers && courtFindsViolation a then .redebate
  else if petitionWithin30Days && courtFindsViolation a then .annulled
  else .inForce

/-- **A procedurally valid amendment cannot be stopped by anyone.** Whatever the President and the
petitioners do, it enters into force. -/
theorem valid_amendment_unstoppable {C : Type} (a : Amendment C) (h : a.record.valid = true)
    (presidentRefers petition : Bool) : outcome a presidentRefers petition = .inForce := by
  simp [outcome, courtFindsViolation, h]

/-- **A two-thirds majority can enact any content whatsoever** (there is no eternity clause):
for every possible content there is a lawful amendment that enters into force no matter what
the President or the petitioners do. -/
theorem two_thirds_can_enact_anything {C : Type} (n : Nat) (hn : 0 < n) (c : C) :
    ∃ a : Amendment C, a.content = c ∧ a.record.vote.seats = n ∧
      ∀ pr pet, outcome a pr pet = .inForce := by
  refine ⟨⟨c, ⟨.mp, ⟨n, n, n⟩, true⟩⟩, rfl, rfl, fun pr pet => ?_⟩
  apply valid_amendment_unstoppable
  simp [ProcRecord.valid, mayPropose, Decision.passes, Decision.requires]
  omega

/-- When the checks are used (a presidential referral or a petition), anything that survives
carried two-thirds of all MPs. -/
theorem checked_amendment_had_supermajority {C : Type} (a : Amendment C) (pr pet : Bool)
    (hcheck : pr = true ∨ pet = true) (h : outcome a pr pet = .inForce) :
    2 * a.record.vote.seats ≤ 3 * a.record.vote.yes := by
  have hv : a.record.valid = true := by
    cases hv : a.record.valid
    · rcases hcheck with h1 | h1 <;> cases pr <;> simp_all [outcome, courtFindsViolation]
    · rfl
  simp [ProcRecord.valid, Decision.passes, Decision.requires] at hv
  omega

/-- **Finding: procedural defects are cured by silence.** If the President signs and no entitled
body petitions within 30 days, a procedurally defective amendment stays in force; the text gives
no later remedy. -/
theorem defects_cured_by_silence :
    ∃ a : Amendment Unit, a.record.valid = false ∧ outcome a false false = .inForce :=
  ⟨⟨(), ⟨.mp, ⟨199, 199, 199⟩, false⟩⟩, by decide, by decide⟩

/-! ## The amendment rule can amend itself (Ross's paradox, Gödel's "loophole")

The amendment procedure of Art. S is itself part of the Fundamental Law and is not entrenched,
so it can be amended by the procedure it lays down. We model a constitution as an amendment
rule plus an arbitrary body. -/

/-- Possible amendment rules: one by a parliamentary majority, or a hypothetical rule under which
a single MP may amend. -/
inductive AmendRule
  | parliament (m : Majority)
  | singleMP
deriving Repr, DecidableEq

structure Constitution (Body : Type) where
  rule : AmendRule
  body : Body

/-- The current rule: two-thirds of all MPs (Art. S(2)). -/
def current {Body : Type} (b : Body) : Constitution Body := ⟨.parliament .twoThirdsAll, b⟩

def AmendRule.allows : AmendRule → Vote → Bool
  | .parliament m, v => m.passes v
  | .singleMP, v => decide (1 ≤ v.yes)

/-- Lawful amendment sequences in a Parliament of `n` seats. Each step may replace everything,
the rule included, provided the rule in force at that moment allows it. -/
inductive Reachable {Body : Type} (n : Nat) : Constitution Body → Constitution Body → Prop
  | refl (c) : Reachable n c c
  | step {c c' c''} (v : Vote) (hs : v.seats = n) (hv : v.WF) (h : c.rule.allows v = true)
      (rest : Reachable n c' c'') : Reachable n c c''

/-- Today no small group can amend: with at least 2 seats, at least two-thirds of all MPs,
and so always at least 2 people, must vote yes. -/
theorem no_single_actor_today {Body : Type} (b : Body) (v : Vote) (hs : 2 ≤ v.seats)
    (h : (current b).rule.allows v = true) : 2 * v.seats ≤ 3 * v.yes ∧ 2 ≤ v.yes := by
  simp [current, AmendRule.allows] at h
  omega

/-- From today's constitution, every constitution whatsoever is reachable in one step.

This is true almost by construction: `Reachable` lets a step replace everything, because the
text names no content an amendment may not have. The theorem records that premise; it does not
test it. `FL.Goedel` asks the sharper question of which safeguards would block the step. -/
theorem everything_reachable {Body : Type} (n : Nat) (hn : 0 < n) (b : Body)
    (target : Constitution Body) : Reachable n (current b) target :=
  .step ⟨n, n, n⟩ rfl (by constructor <;> simp) (by simp [current, AmendRule.allows]; omega)
    (.refl target)

/-- **Ross/Gödel.** Two lawful steps lead from today's rule to a constitution in which a single
MP's vote is enough to amend anything, using only the procedure of Art. S. -/
theorem path_to_single_actor {Body : Type} (n : Nat) (hn : 0 < n) (b b' : Body) :
    Reachable n (current b) ⟨.singleMP, b⟩ ∧
    Reachable n (⟨.singleMP, b⟩ : Constitution Body) ⟨.singleMP, b'⟩ ∧
    ∀ v : Vote, 1 ≤ v.yes → AmendRule.singleMP.allows v = true := by
  refine ⟨everything_reachable n hn b _, ?_, fun v h => by simp [AmendRule.allows]; omega⟩
  exact .step ⟨n, 1, 1⟩ rfl (by constructor <;> simp; omega) (by simp [AmendRule.allows]) (.refl _)

end FL.Amendment
