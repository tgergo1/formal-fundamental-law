import Lean
import FundamentalLaw

/-!
# Export the model's tables as JSON

Run with `lake env lean --run scripts/Export.lean > docs/data/model.json`.

Everything written here is computed by evaluating the definitions the theorems are about, so the
figures drawn from it (`scripts/figures.py`) show the model itself, not a retyped copy of it.
-/

open Lean FL

/-- Last component of a constructor's name. -/
def nm {α : Type} [Repr α] (a : α) : String :=
  let s := reprStr a
  let s := (s.splitOn " ").head!
  let s := s.replace "(" "" |>.replace ")" ""
  (s.splitOn ".").getLast!

def optNat : Option Nat → Json
  | some n => toJson n
  | none => Json.null

def loc (l : Census.Loc) : Json := toJson [l.part, l.art, l.para, l.point]

/-- Fewest yes votes that carry a decision in a 199-seat Parliament with `present` MPs there. -/
def minYes (d : Decision) (present : Nat) : Option Nat :=
  (List.range (present + 1)).find? fun y => d.passes ⟨199, present, y⟩

def decisions : Json := Json.arr <| (Decision.all.map fun d => Json.mkObj [
  ("name", nm d), ("source", d.source), ("majority", nm d.requires), ("loc", loc d.loc),
  ("minYesHalfHouse", optNat (minYes d 100)), ("minYesFullHouse", optNat (minYes d 199)),
  ("passesWith100Alone", toJson (d.passes ⟨199, 100, 100⟩)),
  ("passesWith100FullHouse", toJson (d.passes ⟨199, 199, 100⟩))]).toArray

open Offices in
def offices : Json := Json.arr <| (Office.all.map fun o =>
  let r := rules o
  let (kind, dec) : String × Json := match r.selection with
    | .parliament d => ("parliament", toJson (nm d))
    | .presidentAlone => ("presidentAlone", Json.null)
    | .presidentCountersigned => ("presidentCountersigned", Json.null)
    | .primeMinister => ("primeMinister", Json.null)
    | .peers => ("peers", Json.null)
    | .voters => ("voters", Json.null)
  Json.mkObj [
    ("name", nm o), ("selection", kind), ("decision", dec),
    ("majority", match parliamentMajority o with | some m => toJson (nm m) | none => Json.null),
    ("proposer", nm r.proposer), ("termYears", optNat r.termYears), ("renewal", nm r.renewal),
    ("minAge", optNat r.minAge), ("maxAge", optNat r.maxAge), ("standIn", nm r.standIn),
    ("majorityCanFill", toJson (PowerMap.majorityCanFill o))]).toArray

open Duties in
def duties : Json := Json.arr <| (Duty.all.map fun d => Json.mkObj [
  ("name", nm d), ("owedBy", nm (owedBy d)), ("days", optNat (deadlineDays d)),
  ("ifMissed", nm (ifMissed d))]).toArray

open Hierarchy in
def hierarchy : Json := Json.mkObj [
  ("norms", toJson (Norm.all.map nm)),
  ("below", toJson ((Norm.all.flatMap fun a => Norm.all.map fun b => (a, b)).filter
      (fun p => below p.1 p.2) |>.map fun p => [nm p.1, nm p.2])),
  ("unranked", toJson (unranked.map fun p => [nm p.1, nm p.2]))]

def coverage : Json := toJson <| (List.range 4).map fun part =>
  (TextAudit.articles part).map fun a => Json.mkObj [
    ("art", toJson a), ("status", toJson (nm (Coverage.status part a)))]

def census : Json := Json.mkObj [
  ("provisions", toJson Census.provisions.length),
  ("repealed", toJson ((Census.provisions.filter (·.repealed)).map fun p => loc p.loc)),
  ("refs", toJson (Census.refs.map fun r => [loc r.src, loc r.tgt])),
  ("thresholdPhrases", toJson (Census.thresholdPhrases.map fun t =>
      Json.mkObj [("loc", loc t.loc), ("kind", toJson t.kind)])),
  ("cardinalMentions", toJson (Census.cardinalMentions.map loc))]

open Rights in
def rights : Json := Json.mkObj [
  ("rights", toJson (Right.all.map fun r => Json.mkObj [
      ("name", toJson (nm r)), ("suspendable", toJson (suspendable r)),
      ("level", toJson (level r))])),
  ("precedes", toJson ((Right.all.flatMap fun a => Right.all.map fun b => (a, b)).filter
      (fun p => precedes p.1 p.2) |>.map fun p => [nm p.1, nm p.2]))]

open Powers in
def powers : Json := toJson <| Power.all.map fun p => Json.mkObj [
  ("name", toJson (nm p)), ("countersign", toJson (needsCountersignature p)),
  ("mayRefuse", toJson (presidentMayRefuse p))]

/-- Referendum outcome for every split of 100 electors: row = yes votes, column = no votes. -/
def referendum : Json := toJson <| (List.range 101).map fun y =>
  String.mk <| (List.range (101 - y)).map fun n =>
    match Referendum.result ⟨100, y, n⟩ with
    | .yesBinding => 'Y' | .noBinding => 'N' | .notBinding => '-'

open Legislation in
def legislation : Json :=
  let acts : List PresAction := [.referSubstantive, .returnToParliament, .referProcedural]
  let seqs : List (List PresAction) :=
    [[]] ++ acts.map (fun a => [a]) ++ (acts.flatMap fun a => acts.map fun b => [a, b]) ++
    (acts.flatMap fun a => acts.flatMap fun b => acts.map fun c => [a, b, c])
  let show_ (start : BillState) := toJson <| (seqs.filter (lawfulB start)).map fun l =>
    Json.mkObj [("actions", toJson (l.map nm)), ("days", toJson (delay l))]
  Json.mkObj [("fresh", show_ fresh), ("afterParliamentReview", show_ afterParliamentReview)]

open President in
def succession : Json :=
  let bs := [true, false]
  toJson <| bs.flatMap fun a => bs.flatMap fun b => bs.flatMap fun c => bs.map fun d =>
    let s : HeadState := ⟨a, b, c, d⟩
    let who (r : Reading) : Json := match actingHead r s with
      | some x => toJson (nm x) | none => Json.null
    Json.mkObj [("inOffice", toJson a), ("impeded", toJson b), ("suspended", toJson c),
      ("speakerAvailable", toJson d), ("literal", who .literal),
      ("generous", who .suspensionCountsAsImpediment)]

open SpecialOrder in
def specialOrder : Json := toJson <| [Regime.normal, .war, .emergency, .danger].map fun r =>
  Json.mkObj [("regime", toJson (nm r)), ("electionsAllowed", toJson (electionsAllowed r)),
    ("decreesOverrideWithoutVote", toJson (decreeOverridesStatute r false)),
    ("decreesOverrideWithVote", toJson (decreeOverridesStatute r true))]

open Collisions Deontic in
def collisionsJ : Json :=
  let rule (r : Rule) : Json :=
    let s := spec r
    Json.mkObj [("name", nm r), ("src", s.src), ("who", nm s.who), ("mode", nm s.mode),
      ("acts", toJson (s.acts.map nm)),
      ("cond", toJson (s.cond.map fun l => Json.mkObj [("fact", nm l.fact), ("holds", toJson l.holds)]))]
  Json.mkObj [("rules", toJson (Rule.all.map rule)),
    ("pairsChecked", toJson (pairs Rule.all).length),
    ("found", toJson (found.map fun f => Json.mkObj [("first", nm f.first), ("second", nm f.second),
      ("kind", nm f.kind), ("settled", nm f.settled)]))]

def overlapsJ : Json := Json.mkObj [
  ("functions", toJson (Overlaps.Function.all.map fun f => Json.mkObj [("name", nm f),
    ("line", nm (Overlaps.line f)),
    ("holders", toJson ((Overlaps.holders f).map fun g =>
      Json.mkObj [("organ", nm g.organ), ("src", g.src)]))])),
  ("leaks", toJson (Overlaps.leaks.map fun l => Json.mkObj [("clause", l.clause), ("says", l.says),
    ("other", l.other), ("adds", l.adds), ("fix", nm l.fix)])),
  ("twoThirdsUnderOrdinaryActs", toJson ((Offices.twoThirdsOffices.filter fun o =>
    decide (Overlaps.detailedRules o = some .ordinary)).map nm)),
  ("raisableThresholds", toJson ((Decision.all.filter Overlaps.thresholdCanBeRaised).map nm)),
  ("latestFirstSitting", toJson ([0, 90, 365, 1000].map fun k =>
    Json.mkObj [("stateLasts", toJson k), ("day", toJson (Paradoxes.latestFirstSitting (some (1, k))))])),
  ("latestFirstSittingNormal", toJson (Paradoxes.latestFirstSitting none))]

def goedelJ : Json :=
  let bools := [false, true]
  Json.mkObj [
    ("designs", toJson ((bools.flatMap fun k => bools.flatMap fun f => bools.map fun l => (l, f, k)).map
      fun (l, f, k) => Json.mkObj [("limit", toJson l), ("forum", toJson f), ("lock", toJson k),
        ("steps", toJson (Goedel.stepsToCapture ⟨false, l, f, k⟩)),
        ("oneStepLawful", toJson (Goedel.lawfulStep ⟨false, l, f, k⟩ (Goedel.capture ⟨false, l, f, k⟩))),
        ("lawfulRoute", toJson (!(l && k)))])),
    ("hungary", toJson ([Goedel.C2Reading.bindsAmendments, .conductOnly].map fun r =>
      let s := Goedel.hungary r
      Json.mkObj [("reading", nm r), ("limit", toJson s.limit), ("forum", toJson s.forum),
        ("lock", toJson s.lock), ("steps", toJson (Goedel.stepsToCapture s)),
        ("lawful", toJson (Goedel.lawfulStep s (Goedel.capture s)))]))]

def main : IO Unit :=
  IO.println <| (Json.mkObj [
    ("seats", toJson (199 : Nat)), ("decisions", decisions), ("offices", offices),
    ("duties", duties), ("hierarchy", hierarchy), ("coverage", coverage), ("census", census),
    ("rights", rights), ("powers", powers), ("referendum", referendum),
    ("legislation", legislation), ("succession", succession),
    ("specialOrder", specialOrder),
    ("collisions", collisionsJ), ("overlaps", overlapsJ), ("goedel", goedelJ)]).pretty 100
