import FundamentalLaw.Deontic

/-!
# Collisions between provisions of the Fundamental Law

Fifty rules read from the text, each as "who must / must not / may do what, in which
situation", and every pair of them run through the checker of `FL.Deontic`.

How the rules were chosen: every provision of the text that imposes a duty, a ban or a power on
a state organ and whose act is also addressed by some other provision. A rule that no other rule
touches cannot collide, so leaving it out changes nothing. The selection and the encoding are
a reading of the text, and the result is exact only relative to them.

How `names` was filled in: a rule names another when its wording refers to it by number
(Art. 9(6) to 9(4), Art. 52(2) to I(3)), restricts it in the same sentence ("azonban" in
Art. 22), or states the substitute rule for the overlap in so many words (Art. 55(1): "nem
oszlatható fel", "ilyen esetben … kilencven napon belül").
-/

namespace FL.Collisions

open FL.Deontic

inductive Subject
  | parliament | speaker | president | government | primeMinister
  /-- the State as such, where the text speaks in the passive or of "Magyarország" -/
  | state
deriving Repr, DecidableEq

inductive Act
  | signLaw
  | referToCourt             -- send an adopted law or amendment to the Constitutional Court
  | dissolve                 -- dissolve Parliament
  | holdGeneralElection
  | conveneOnTime            -- convene the new Parliament within 30 days of the election
  | conveneAfterStateEnds    -- convene it only after the state of war or emergency ends
  | appointMinister
  | proposeMinister
  | decreeWithoutStatute     -- make a decree that rests on no authorisation in an Act
  | decreeAgainstStatute     -- make a decree that departs from an Act
  | decreeOnRights           -- lay down rules on fundamental rights in a decree
  | adoptBudget
  | enactLaw                 -- pass one particular Act
  | conscriptBySex
  | pensionBySex
  | compensateDetention      -- compensate a person unlawfully deprived of liberty
  | disclosePersonalData
  | takeCitizenship
  | banUnion
  | amendCardinalBySimpleMajority
  | electForFiveYears
  | electForShorterTerm
deriving Repr, DecidableEq

inductive Fact
  | beforeCourtOnParliamentsMotion  -- Art. 6(2): Parliament sent the law to the Court, no ruling yet
  | presidentDoubtsLaw              -- the President thinks the law conflicts with the Fundamental Law
  | presidentDoubtsProcedure        -- the President thinks an amendment was adopted irregularly
  | removalPending                  -- Art. 13(4)
  | caretaker                       -- Art. 22: the Government's mandate has ended
  | warOrEmergency                  -- a state of war or a state of emergency is in force
  | stateOfWar
  | specialOrder                    -- any special legal order is in force
  | declarationInitiated            -- Art. 54(1): the Government has asked for a declaration
  | dissolutionTrigger              -- Art. 3(3)a or b
  | dissolved
  | termEnding
  | electedNotConvened              -- a general election was held, the new Parliament has not sat
  | conditionsMissing               -- Art. 9(6)
  | notRegulatedByAct
  | noDebtReducingBudget            -- debt above half of GDP and no feasible budget lowers the ratio
  | referendumRequiresIt
  | treatyRequiresIt
  | conflictsWithFundamentalLaw
  | professionalSoldier
  | digitalAdministration
  | pension
  | before1990
  | communistPowerHolder
  | dualCitizen
  | designatesMinistry
  | firstElectionAfter17thAmendment
deriving Repr, DecidableEq

inductive Rule
  -- signing
  | speakerSigns5 | speakerWaits | presidentSigns5 | presidentMustRefer | amendmentMustRefer
  | presidentMayRefer | presidentSuspended
  -- dissolution, elections, first sitting
  | parliamentMayDissolveItself | presidentMayDissolve | noSelfDissolutionInWar
  | noDissolutionInWar | electionAfterTerm | electionAfterDissolution | noElectionInWar
  | presidentConvenes | presidentConvenesAfter
  -- ministers
  | presidentAppoints | presidentRefuses | pmProposes | caretakerPmNoProposal
  -- decrees
  | originalDecree | caretakerDecrees | specialOrderDecree | preDeclarationDecree
  | decreeBelowStatute | directDecreePowers
  -- Parliament's legislation
  | budgetEveryYear | debtBrake | noLawAgainstFundamentalLaw | referendumBinds | treatyHarmony
  | cardinalNeedsTwoThirds | ministryByOrdinaryAct | termFiveYears | termUntilNewConstitution
  -- rights
  | rightsByAct | soldiersByDecree | digitalByDecree | specialOrderRights
  | equalTreatment | menOnlyService | womenPension
  | compensateDetention | noNewCompensation | protectData | discloseCommunistData
  | noDeprivation | suspension | unionsFree | noSoldierUnions
deriving Repr, DecidableEq

def Rule.all : List Rule :=
  [.speakerSigns5, .speakerWaits, .presidentSigns5, .presidentMustRefer, .amendmentMustRefer,
   .presidentMayRefer, .presidentSuspended,
   .parliamentMayDissolveItself, .presidentMayDissolve, .noSelfDissolutionInWar,
   .noDissolutionInWar, .electionAfterTerm, .electionAfterDissolution, .noElectionInWar,
   .presidentConvenes, .presidentConvenesAfter,
   .presidentAppoints, .presidentRefuses, .pmProposes, .caretakerPmNoProposal,
   .originalDecree, .caretakerDecrees, .specialOrderDecree, .preDeclarationDecree,
   .decreeBelowStatute, .directDecreePowers,
   .budgetEveryYear, .debtBrake, .noLawAgainstFundamentalLaw, .referendumBinds, .treatyHarmony,
   .cardinalNeedsTwoThirds, .ministryByOrdinaryAct, .termFiveYears, .termUntilNewConstitution,
   .rightsByAct, .soldiersByDecree, .digitalByDecree, .specialOrderRights,
   .equalTreatment, .menOnlyService, .womenPension,
   .compensateDetention, .noNewCompensation, .protectData, .discloseCommunistData,
   .noDeprivation, .suspension, .unionsFree, .noSoldierUnions]

theorem Rule.all_complete (r : Rule) : r ∈ Rule.all := by cases r <;> decide

theorem rules_count : Rule.all.length = 50 := rfl

abbrev S := Spec Rule Subject Act Fact

/-- The rules. `src` is the provision; the comment gives its words. -/
def spec : Rule → S
  /- "Az elfogadott törvényt az Országgyűlés elnöke öt napon belül aláírja" -/
  | .speakerSigns5 => {
      src := "6(3), 1st sentence", who := .speaker, acts := [.signLaw], mode := .must }
  /- "csak akkor írhatja azt alá … ha az Alkotmánybíróság nem állapított meg
     alaptörvény-ellenességet" -/
  | .speakerWaits => {
      src := "6(3), 3rd sentence", who := .speaker, acts := [.signLaw], mode := .mustNot,
      cond := [⟨.beforeCourtOnParliamentsMotion, true⟩], names := [.speakerSigns5] }
  /- "A köztársasági elnök a megküldött törvényt öt napon belül aláírja" (also S(3)) -/
  | .presidentSigns5 => {
      src := "6(3), 2nd sentence; S(3)", who := .president, acts := [.signLaw], mode := .must }
  /- "Ha … ellentétesnek tartja – és a (2) bekezdés szerinti vizsgálatra nem került sor –, …
     megküldi"; 6(7) then says when to sign -/
  | .presidentMustRefer => {
      src := "6(4)", who := .president, acts := [.referToCourt], mode := .must,
      cond := [⟨.presidentDoubtsLaw, true⟩, ⟨.beforeCourtOnParliamentsMotion, false⟩],
      names := [.presidentSigns5] }
  /- "Ha … úgy ítéli meg, hogy … eljárási követelményeket nem tartották meg, ennek vizsgálatát
     kéri" -/
  | .amendmentMustRefer => {
      src := "S(3)", who := .president, acts := [.referToCourt], mode := .must,
      cond := [⟨.presidentDoubtsProcedure, true⟩], names := [.presidentSigns5] }
  /- "megküldheti az Alkotmánybíróságnak" -/
  | .presidentMayRefer => {
      src := "9(3)i", who := .president, acts := [.referToCourt], mode := .may }
  /- "a megfosztási eljárás befejezéséig a köztársasági elnök nem gyakorolhatja hatásköreit":
     the word "hatásköreit" covers every power of the President -/
  | .presidentSuspended => {
      src := "13(4)", who := .president, mode := .mustNot,
      acts := [.signLaw, .referToCourt, .dissolve, .conveneOnTime, .conveneAfterStateEnds, .appointMinister],
      cond := [⟨.removalPending, true⟩],
      names := [.presidentSigns5, .presidentMustRefer, .amendmentMustRefer, .presidentMayRefer,
                .presidentMayDissolve, .presidentConvenes, .presidentConvenesAfter, .presidentAppoints] }
  /- "Az Országgyűlés kimondhatja feloszlását" -/
  | .parliamentMayDissolveItself => {
      src := "3(2)", who := .parliament, acts := [.dissolve], mode := .may }
  /- "A köztársasági elnök … feloszlathatja az Országgyűlést, ha …" -/
  | .presidentMayDissolve => {
      src := "3(3)", who := .president, acts := [.dissolve], mode := .may,
      cond := [⟨.dissolutionTrigger, true⟩] }
  /- "Hadiállapot vagy szükségállapot idején az Országgyűlés nem mondhatja ki feloszlását" -/
  | .noSelfDissolutionInWar => {
      src := "55(1)", who := .parliament, acts := [.dissolve], mode := .mustNot,
      cond := [⟨.warOrEmergency, true⟩], names := [.parliamentMayDissolveItself] }
  /- "… és nem oszlatható fel" -/
  | .noDissolutionInWar => {
      src := "55(1)", who := .president, acts := [.dissolve], mode := .mustNot,
      cond := [⟨.warOrEmergency, true⟩], names := [.presidentMayDissolve] }
  /- "a negyedik év április vagy május hónapjában kell megtartani" -/
  | .electionAfterTerm => {
      src := "2(3)", who := .state, acts := [.holdGeneralElection], mode := .must,
      cond := [⟨.termEnding, true⟩] }
  /- "kilencven napon belül új Országgyűlést kell választani" -/
  | .electionAfterDissolution => {
      src := "3(6)", who := .state, acts := [.holdGeneralElection], mode := .must,
      cond := [⟨.dissolved, true⟩] }
  /- "nem lehet kitűzni és nem lehet megtartani, ilyen esetben a … megszűnésétől számított
     kilencven napon belül új Országgyűlést kell választani" -/
  | .noElectionInWar => {
      src := "55(1)", who := .state, acts := [.holdGeneralElection], mode := .mustNot,
      cond := [⟨.warOrEmergency, true⟩], names := [.electionAfterTerm, .electionAfterDissolution] }
  /- "Az alakuló ülést – a választást követő harminc napon belüli időpontra – a köztársasági
     elnök hívja össze" -/
  | .presidentConvenes => {
      src := "3(1)", who := .president, acts := [.conveneOnTime], mode := .must,
      cond := [⟨.electedNotConvened, true⟩] }
  /- "Ha … már megtartották, de az új Országgyűlés még nem alakult meg, a köztársasági elnök az
     alakuló ülést a hadiállapot vagy a szükségállapot megszűnésétől számított harminc napon
     belüli időpontra hívja össze" -/
  | .presidentConvenesAfter => {
      src := "55(1)", who := .president, acts := [.conveneAfterStateEnds], mode := .must,
      cond := [⟨.electedNotConvened, true⟩, ⟨.warOrEmergency, true⟩], names := [.presidentConvenes] }
  /- "A minisztert a miniszterelnök javaslatára a köztársasági elnök nevezi ki" -/
  | .presidentAppoints => {
      src := "16(7), 9(4)c", who := .president, acts := [.appointMinister], mode := .must }
  /- "a (4) bekezdés b)–e) pontjában foglaltak teljesítését megtagadja, ha a jogszabályi
     feltételek hiányoznak" -/
  | .presidentRefuses => {
      src := "9(6)", who := .president, acts := [.appointMinister], mode := .mustNot,
      cond := [⟨.conditionsMissing, true⟩], names := [.presidentAppoints] }
  | .pmProposes => {
      src := "16(7)", who := .primeMinister, acts := [.proposeMinister], mode := .may }
  /- "miniszter felmentésére vagy új miniszter kinevezésére azonban javaslatot nem tehet" -/
  | .caretakerPmNoProposal => {
      src := "22(2)", who := .primeMinister, acts := [.proposeMinister], mode := .mustNot,
      cond := [⟨.caretaker, true⟩], names := [.pmProposes] }
  /- "törvényben nem szabályozott tárgykörben … rendeletet alkot" -/
  | .originalDecree => {
      src := "15(3)", who := .government, acts := [.decreeWithoutStatute], mode := .may,
      cond := [⟨.notRegulatedByAct, true⟩] }
  /- "gyakorolja hatáskörét, … rendeletet csak törvény felhatalmazása alapján, halaszthatatlan
     esetben alkothat" -/
  | .caretakerDecrees => {
      src := "22(1)", who := .government, acts := [.decreeWithoutStatute], mode := .mustNot,
      cond := [⟨.caretaker, true⟩], names := [.originalDecree] }
  /- "A Kormány különleges jogrendben rendeletet alkothat … hadiállapotban és szükségállapotban
     az Országgyűlés külön felhatalmazása nélkül egyes törvények alkalmazását felfüggesztheti,
     törvényi rendelkezésektől eltérhet" -/
  | .specialOrderDecree => {
      src := "53(1)a", who := .government,
      acts := [.decreeWithoutStatute, .decreeAgainstStatute], mode := .may,
      cond := [⟨.warOrEmergency, true⟩], names := [.decreeBelowStatute] }
  /- "kihirdetésének Kormány általi kezdeményezését követően a Kormány rendeletet alkothat,
     amellyel … törvényi rendelkezésektől eltérhet" -/
  | .preDeclarationDecree => {
      src := "54(1)", who := .government,
      acts := [.decreeWithoutStatute, .decreeAgainstStatute], mode := .may,
      cond := [⟨.declarationInitiated, true⟩], names := [.decreeBelowStatute] }
  /- "A Kormány rendelete törvénnyel nem lehet ellentétes" -/
  | .decreeBelowStatute => {
      src := "15(4)", who := .government, acts := [.decreeAgainstStatute], mode := .mustNot }
  /- decree powers given by the Fundamental Law itself: the status of professional soldiers
     (45(6)), the data handled for digital administration (XXVI(2)) -/
  | .directDecreePowers => {
      src := "45(6), XXVI(2)", who := .government, acts := [.decreeWithoutStatute], mode := .may }
  /- "Az Országgyűlés minden évre vonatkozóan törvényt alkot a központi költségvetésről" -/
  | .budgetEveryYear => {
      src := "36(1)", who := .parliament, acts := [.adoptBudget], mode := .must }
  /- "csak olyan központi költségvetésről szóló törvényt fogadhat el, amely az államadósság …
     arányának csökkentését tartalmazza" -/
  | .debtBrake => {
      src := "36(5)", who := .parliament, acts := [.adoptBudget], mode := .mustNot,
      cond := [⟨.noDebtReducingBudget, true⟩] }
  /- "Jogszabály nem lehet ellentétes az Alaptörvénnyel" -/
  | .noLawAgainstFundamentalLaw => {
      src := "T(3)", who := .parliament, acts := [.enactLaw], mode := .mustNot,
      cond := [⟨.conflictsWithFundamentalLaw, true⟩] }
  /- "Az érvényes és eredményes népszavazáson hozott döntés az Országgyűlésre kötelező" -/
  | .referendumBinds => {
      src := "8(1)", who := .parliament, acts := [.enactLaw], mode := .must,
      cond := [⟨.referendumRequiresIt, true⟩] }
  /- "Magyarország nemzetközi jogi kötelezettségeinek teljesítése érdekében biztosítja a
     nemzetközi jog és a magyar jog összhangját" (the duty falls on Parliament where an Act is
     needed) -/
  | .treatyHarmony => {
      src := "Q(2)", who := .parliament, acts := [.enactLaw], mode := .must,
      cond := [⟨.treatyRequiresIt, true⟩] }
  /- "A sarkalatos törvény olyan törvény, amelynek elfogadásához és módosításához a jelen lévő
     országgyűlési képviselők kétharmadának szavazata szükséges" -/
  | .cardinalNeedsTwoThirds => {
      src := "T(4)", who := .parliament, acts := [.amendCardinalBySimpleMajority], mode := .mustNot }
  /- "Sarkalatos törvény minisztérium, miniszter vagy közigazgatási szerv megjelölésére
     vonatkozó rendelkezését törvény módosíthatja" -/
  | .ministryByOrdinaryAct => {
      src := "17(4)", who := .parliament, acts := [.amendCardinalBySimpleMajority], mode := .may,
      cond := [⟨.designatesMinistry, true⟩], names := [.cardinalNeedsTwoThirds] }
  /- "A köztársasági elnököt az Országgyűlés öt évre választja" -/
  | .termFiveYears => {
      src := "10(1)", who := .parliament, acts := [.electForFiveYears], mode := .must }
  /- "az új Alkotmány hatálybalépéséig, de legfeljebb öt évig tartó időtartamra köztársasági
     elnököt választ" -/
  | .termUntilNewConstitution => {
      src := "closing point 34", who := .parliament, acts := [.electForShorterTerm], mode := .must,
      cond := [⟨.firstElectionAfter17thAmendment, true⟩] }
  /- "Az alapvető jogokra és kötelezettségekre vonatkozó szabályokat törvény állapítja meg" -/
  | .rightsByAct => {
      src := "I(3)", who := .government, acts := [.decreeOnRights], mode := .mustNot }
  /- "a jogállásukkal összefüggő alapvető jogaira és kötelezettségeire vonatkozó szabályok a
     (6) bekezdés szerinti kormányrendeletben is megállapíthatóak" -/
  | .soldiersByDecree => {
      src := "45(7)", who := .government, acts := [.decreeOnRights], mode := .may,
      cond := [⟨.professionalSoldier, true⟩] }
  /- "Az állam – a Kormány rendeletében meghatározott módon és körben – kezeli azokat az
     adatokat" (personal data are protected by VI(3)) -/
  | .digitalByDecree => {
      src := "XXVI(2)", who := .government, acts := [.decreeOnRights], mode := .may,
      cond := [⟨.digitalAdministration, true⟩] }
  /- "felfüggeszthető vagy az I. cikk (3) bekezdése szerinti mértéken túl korlátozható" -/
  | .specialOrderRights => {
      src := "52(2), 53(1)", who := .government, acts := [.decreeOnRights], mode := .may,
      cond := [⟨.specialOrder, true⟩], names := [.rightsByAct] }
  /- "A nők és a férfiak egyenjogúak"; no distinction "nem … szerint" -/
  | .equalTreatment => {
      src := "XV(2)–(3)", who := .state, acts := [.conscriptBySex, .pensionBySex], mode := .mustNot }
  /- "Hadiállapot idején a magyarországi lakóhellyel rendelkező, nagykorú, magyar
     állampolgárságú férfiak katonai szolgálatot teljesítenek" -/
  | .menOnlyService => {
      src := "XXXI(3)", who := .state, acts := [.conscriptBySex], mode := .must,
      cond := [⟨.stateOfWar, true⟩] }
  /- "Törvény az állami nyugdíjra való jogosultság feltételeit a nők fokozott védelmének
     követelményére tekintettel is megállapíthatja" -/
  | .womenPension => {
      src := "XIX(4)", who := .state, acts := [.pensionBySex], mode := .may,
      cond := [⟨.pension, true⟩] }
  /- "Akinek szabadságát alaptalanul vagy törvénysértően korlátozták, kárának megtérítésére
     jogosult" -/
  | .compensateDetention => {
      src := "IV(4)", who := .state, acts := [.compensateDetention], mode := .must }
  /- "Az 1990. május 2-át megelőzően az életüktől vagy szabadságuktól politikai okból
     jogtalanul megfosztottak … számára … új kárpótlási jogcím jogszabályban nem állapítható
     meg" -/
  | .noNewCompensation => {
      src := "U(9)", who := .state, acts := [.compensateDetention], mode := .mustNot,
      cond := [⟨.before1990, true⟩] }
  /- "Mindenkinek joga van személyes adatai védelméhez" -/
  | .protectData => {
      src := "VI(3)", who := .state, acts := [.disclosePersonalData], mode := .mustNot }
  /- "az e szerepükkel és cselekményeikkel összefüggő személyes adataik nyilvánosságra
     hozhatók" -/
  | .discloseCommunistData => {
      src := "U(4)", who := .state, acts := [.disclosePersonalData], mode := .may,
      cond := [⟨.communistPowerHolder, true⟩] }
  /- "Senkit nem lehet … magyar állampolgárságától megfosztani" -/
  | .noDeprivation => {
      src := "G(3), 1st sentence", who := .state, acts := [.takeCitizenship], mode := .mustNot }
  /- "határozott időre felfüggeszthető. A felfüggesztéssel érintett személy a felfüggesztés
     idejére elveszíti a magyar állampolgárságát" -/
  | .suspension => {
      src := "G(3), 2nd–3rd sentence", who := .state, acts := [.takeCitizenship], mode := .may,
      cond := [⟨.dualCitizen, true⟩] }
  /- "Szakszervezetek … szabadon alakulhatnak és tevékenykedhetnek" -/
  | .unionsFree => {
      src := "VIII(5)", who := .state, acts := [.banUnion], mode := .mustNot }
  /- "A Magyar Honvédség hivatásos állományú tagja jogállásával összefüggésben szakszervezet
     nem alakulhat és tevékenykedhet" -/
  | .noSoldierUnions => {
      src := "45(8)", who := .state, acts := [.banUnion], mode := .must,
      cond := [⟨.professionalSoldier, true⟩] }

/-- Acts that cannot both be carried out. -/
def excl : Act → Act → Bool
  | .signLaw, .referToCourt => true                 -- sign within five days, or send to the Court
  | .conveneOnTime, .conveneAfterStateEnds => true  -- two different dates for the first sitting
  | .electForFiveYears, .electForShorterTerm => true
  | _, _ => false

/-- Every collision among the fifty rules. -/
def found : List (Found Rule) := collisions spec excl Rule.all

/-- **The result of the search.** 1,225 pairs of rules; 40 of them collide. -/
theorem all_collisions : found =
    [ ⟨.speakerSigns5, .speakerWaits, .contradiction, .byTheText⟩,
      ⟨.presidentSigns5, .presidentMustRefer, .contradiction, .byTheText⟩,
      ⟨.presidentSigns5, .amendmentMustRefer, .contradiction, .byTheText⟩,
      ⟨.presidentSigns5, .presidentSuspended, .contradiction, .byTheText⟩,
      ⟨.presidentMustRefer, .presidentMayRefer, .dutyVsDiscretion, .bySpecialty⟩,
      ⟨.presidentMustRefer, .presidentSuspended, .contradiction, .byTheText⟩,
      ⟨.amendmentMustRefer, .presidentMayRefer, .dutyVsDiscretion, .bySpecialty⟩,
      ⟨.amendmentMustRefer, .presidentSuspended, .contradiction, .byTheText⟩,
      ⟨.presidentMayRefer, .presidentSuspended, .powerVsBan, .byTheText⟩,
      ⟨.presidentSuspended, .presidentMayDissolve, .powerVsBan, .byTheText⟩,
      ⟨.presidentSuspended, .presidentConvenes, .contradiction, .byTheText⟩,
      ⟨.presidentSuspended, .presidentConvenesAfter, .contradiction, .byTheText⟩,
      ⟨.presidentSuspended, .presidentAppoints, .contradiction, .byTheText⟩,
      ⟨.parliamentMayDissolveItself, .noSelfDissolutionInWar, .powerVsBan, .byTheText⟩,
      ⟨.presidentMayDissolve, .noDissolutionInWar, .powerVsBan, .byTheText⟩,
      ⟨.electionAfterTerm, .noElectionInWar, .contradiction, .byTheText⟩,
      ⟨.electionAfterDissolution, .noElectionInWar, .contradiction, .byTheText⟩,
      ⟨.presidentConvenes, .presidentConvenesAfter, .contradiction, .byTheText⟩,
      ⟨.presidentAppoints, .presidentRefuses, .contradiction, .byTheText⟩,
      ⟨.pmProposes, .caretakerPmNoProposal, .powerVsBan, .byTheText⟩,
      ⟨.originalDecree, .caretakerDecrees, .powerVsBan, .byTheText⟩,
      ⟨.caretakerDecrees, .specialOrderDecree, .powerVsBan, .open_⟩,
      ⟨.caretakerDecrees, .preDeclarationDecree, .powerVsBan, .open_⟩,
      ⟨.caretakerDecrees, .directDecreePowers, .powerVsBan, .bySpecialty⟩,
      ⟨.specialOrderDecree, .decreeBelowStatute, .powerVsBan, .byTheText⟩,
      ⟨.preDeclarationDecree, .decreeBelowStatute, .powerVsBan, .byTheText⟩,
      ⟨.budgetEveryYear, .debtBrake, .contradiction, .bySpecialty⟩,
      ⟨.noLawAgainstFundamentalLaw, .referendumBinds, .contradiction, .open_⟩,
      ⟨.noLawAgainstFundamentalLaw, .treatyHarmony, .contradiction, .open_⟩,
      ⟨.cardinalNeedsTwoThirds, .ministryByOrdinaryAct, .powerVsBan, .byTheText⟩,
      ⟨.termFiveYears, .termUntilNewConstitution, .contradiction, .bySpecialty⟩,
      ⟨.rightsByAct, .soldiersByDecree, .powerVsBan, .bySpecialty⟩,
      ⟨.rightsByAct, .digitalByDecree, .powerVsBan, .bySpecialty⟩,
      ⟨.rightsByAct, .specialOrderRights, .powerVsBan, .byTheText⟩,
      ⟨.equalTreatment, .menOnlyService, .contradiction, .bySpecialty⟩,
      ⟨.equalTreatment, .womenPension, .powerVsBan, .bySpecialty⟩,
      ⟨.compensateDetention, .noNewCompensation, .contradiction, .bySpecialty⟩,
      ⟨.protectData, .discloseCommunistData, .powerVsBan, .bySpecialty⟩,
      ⟨.noDeprivation, .suspension, .powerVsBan, .bySpecialty⟩,
      ⟨.unionsFree, .noSoldierUnions, .contradiction, .bySpecialty⟩ ] := by
  decide +kernel

def settledAs (s : Settled) : List (Found Rule) := found.filter fun f => decide (f.settled = s)

/-- 1,225 pairs were checked. 40 collide: the text itself settles 23, a narrower rule settles
13 by specialty, and 4 are left open. -/
theorem census :
    (pairs Rule.all).length = 1225 ∧ found.length = 40 ∧
    (settledAs .byTheText).length = 23 ∧ (settledAs .bySpecialty).length = 13 ∧
    (settledAs .open_).length = 4 := by
  decide +kernel

/-- **The four collisions the text leaves open.**

* A caretaker Government may make decrees only on the authorisation of an Act (22(1)); in a
  state of war or emergency, and once it has initiated one, the Government may make decrees
  "without Parliament's authorisation" (53(1)a, 54(1)). Neither provision mentions the other,
  and a Government is a caretaker for weeks after every election.
* Parliament must carry out a binding referendum (8(1)) and must bring domestic law into line
  with a treaty (Q(2)), and may not pass an Act that conflicts with the Fundamental Law (T(3)).
  The text says what gives way only for European Union law (E(2)). -/
theorem open_collisions : settledAs .open_ =
    [ ⟨.caretakerDecrees, .specialOrderDecree, .powerVsBan, .open_⟩,
      ⟨.caretakerDecrees, .preDeclarationDecree, .powerVsBan, .open_⟩,
      ⟨.noLawAgainstFundamentalLaw, .referendumBinds, .contradiction, .open_⟩,
      ⟨.noLawAgainstFundamentalLaw, .treatyHarmony, .contradiction, .open_⟩ ] := by
  decide +kernel

/-- Each reported collision is real in this sense: there is a situation in which both rules
apply at once. -/
theorem every_collision_has_a_situation :
    found.all (fun f =>
      let c := (spec f.first).cond
      let d := (spec f.second).cond
      holdsIn (witness c d) c && holdsIn (witness c d) d) = true := by
  decide +kernel

/-- The verdict on a pair does not depend on the order in which the two rules are given. -/
theorem order_does_not_matter :
    Rule.all.all (fun r => Rule.all.all fun q =>
      decide (kind excl (spec r) (spec q) = kind excl (spec q) (spec r)) &&
      decide (settled spec r q = settled spec q r)) = true := by
  decide +kernel

/-- Of the 40 collisions, 20 are outright contradictions (a duty against a ban, or two duties
that exclude each other), 18 set a power against a ban, and 2 set a duty against discretion. -/
theorem kinds_census :
    (found.filter fun f => decide (f.kind = .contradiction)).length = 20 ∧
    (found.filter fun f => decide (f.kind = .powerVsBan)).length = 18 ∧
    (found.filter fun f => decide (f.kind = .dutyVsDiscretion)).length = 2 := by
  decide +kernel

/-! ## The Speaker's five days (Art. 6(3), 6(6))

The text settles that the Speaker waits for the Court. It does not move the deadline: the
Court has up to thirty days, the Speaker five, and no later provision gives the Speaker a new
one (contrast Art. 6(7), which tells the President to sign "haladéktalanul"). -/

def speakerDeadline : Nat := 5    -- 6(3)
def courtDeadline : Nat := 30     -- 6(6)

/-- The Speaker may sign on `day` only once the Court has ruled (on `rulingDay`). -/
def speakerMaySign (rulingDay day : Nat) : Bool := decide (rulingDay ≤ day)

/-- If the Court uses more than five of its thirty days, the Speaker has no lawful day on
which to meet the five-day deadline. -/
theorem speaker_deadline_cannot_be_kept (rulingDay : Nat) (h : speakerDeadline < rulingDay) :
    ∀ day, day ≤ speakerDeadline → speakerMaySign rulingDay day = false := by
  intro day hd
  simp [speakerMaySign, speakerDeadline] at *
  omega

theorem court_may_take_longer : speakerDeadline < courtDeadline := by decide

end FL.Collisions
