# Hungary's Fundamental Law, formalised in Lean 4

A machine-checked model of *Magyarország Alaptörvénye*: who can decide what, with how many
votes, within what deadline, and what happens when the text gives no answer.

The rules of the constitution are written as Lean definitions, each citing its article. Claims
about them are stated as theorems, and the Lean kernel checks every proof. The model follows the
consolidated text in force from 1 October 2026 (Nemzeti Jogszabálytár, `2011-4301-02-00`).

![The model at a glance: 147 articles, 763 provisions, 141 cross-references, 28 threshold phrases, 267 theorems, no sorry and no added axioms](docs/figures/overview.svg)

**Contents**

- [How much weight a finding bears](#how-much-weight-a-finding-bears)
- [How it works](#how-it-works)
- [Build and regenerate](#build-and-regenerate)
- [What the model shows](#what-the-model-shows)
  - [Votes and thresholds](#votes-and-thresholds)
  - [Who fills which office](#who-fills-which-office)
  - [Amending the Fundamental Law](#amending-the-fundamental-law)
  - [Making a law](#making-a-law)
  - [The President](#the-president)
  - [Forming a Government](#forming-a-government)
  - [The special legal order](#the-special-legal-order)
  - [The hierarchy of legal rules](#the-hierarchy-of-legal-rules)
  - [The referendum](#the-referendum)
  - [Rights](#rights)
  - [Deadlines](#deadlines)
  - [Parliament, the Court, the budget, citizenship](#parliament-the-court-the-budget-citizenship)
  - [The text itself](#the-text-itself)
- [Collisions and structural issues](#collisions-and-structural-issues)
- [Gödel's loophole](#gödels-loophole)
- [Repository layout](#repository-layout)
- [Modelling choices](#modelling-choices)
- [Limits](#limits)

All 89 findings, each linked to the theorem that proves it and graded by what it rests on, are
in [docs/FINDINGS.md](docs/FINDINGS.md). The search for collisions between provisions is written
up in [docs/COLLISIONS.md](docs/COLLISIONS.md). A critical look at the whole project, including
Gödel's loophole and whether Gödel's theorems apply, is in
[docs/REEVALUATION.md](docs/REEVALUATION.md).

## How much weight a finding bears

A proof shows that a statement follows from the model. It does not show that the model reads the
text correctly. Lean checks the model against the text only for the voting thresholds, the
cross-references and the structure; everything else was read and encoded by hand. So the number
of theorems says little, and each finding is graded by what carries its weight.

![The 89 findings by basis: 4 counted from the text, 10 threshold arithmetic, 30 consequences of encoded procedures, 30 restatements of the encoding, 13 on a stated reading, 2 general facts](docs/figures/evidence.svg)

No lawyer has reviewed the encodings, and cardinal Acts and case law are outside the model. Read
the findings as precise questions put to the text, not as legal conclusions.

## How it works

![Pipeline: the official text is parsed into a Lean index, Lean proves the index and the model agree, and the figures are drawn from tables exported by evaluating the same definitions](docs/figures/pipeline.svg)

Three things keep the model honest.

1. **The text is indexed mechanically.** `scripts/extract.py` parses the official text into
   `FundamentalLaw/Generated/Census.lean`: every article, paragraph and point, every internal
   cross-reference, every voting-threshold phrase.
2. **Lean checks the model against that index.** `TextAudit.lean` proves that every threshold
   phrase in the text has a matching decision in the model, and that every qualified majority in
   the model has a matching phrase in the text. A missing or invented two-thirds rule breaks the
   build.
3. **Rules are definitions, not axioms.** Nothing is assumed. `Consistency.lean` prints the axioms
   behind the main results: only Lean's standard `propext`, `Quot.sound` and `Classical.choice`,
   or none.

None of the three checks that a definition reads its article correctly. That part is human
work, and `scripts/quotes.py` covers only the phrases the sources quote verbatim.

The figures on this page are generated too. `scripts/Export.lean` evaluates the Lean definitions
and writes `docs/data/model.json`; `scripts/figures.py` draws from that file and stops with an
error if a table no longer matches what a figure says.

## Build and regenerate

```sh
# Lean 4.25.0 (see lean-toolchain); no Mathlib, no other dependencies
lake build
```

To regenerate everything derived from the text and the model:

```sh
python3 scripts/extract.py                                    # text  -> Generated/Census.lean
lake build                                                    # check all proofs
lake env lean --run scripts/Export.lean > docs/data/model.json   # model -> tables
python3 scripts/figures.py                                    # tables -> docs/figures/*.svg
python3 scripts/findings.py                                   # docs/FINDINGS.md
python3 scripts/collisions.py                                 # docs/COLLISIONS.md
python3 scripts/audit.py --json                               # theorems by kind of proof
python3 scripts/quotes.py                                     # quotations against the text
```

The Python scripts use only the standard library.

## What the model shows

Theorem names are given in `code`. Numbers are for a Parliament of 199 seats, the current size;
the general theorems hold for any size.

### Votes and thresholds

The text uses four kinds of majority. Two of them depend on how many MPs are in the chamber, so
"two-thirds" can mean 67 votes or 133.

![Fewest yes votes for each of the four majority types, and the 36 modelled decisions under each](docs/figures/thresholds.svg)

- A cardinal law can pass with **67 of 199** votes, fewer than it takes to elect a Prime
  Minister. `cardinal_min_199`, `cardinal_without_absolute_majority`
- All 28 voting-threshold phrases in the text match the model one to one.
  `every_phrase_is_modelled`, `every_qualified_decision_is_in_text`

![What a bloc of 40, 50, 51, 67, 100 or 133 MPs can do on its own](docs/figures/blocs.svg)

- A blocking third must **attend and vote no**. Staying away blocks nothing, and only a bloc of
  half the seats can deny a quorum. `blocks_twoThirdsAll_iff`, `quorum_denial`
- If the other 99 stay away, 100 MPs carry everything except the decisions that need two-thirds
  of all MPs. `tier_100_boycott`
- **A year-long boycott defeats itself.** The majority alone can find that absent MPs lost their
  mandates (Art. 4(3)f, 4(4)). On one reading it then holds two-thirds of the sitting members.
  `boycott_trap_199`

### Who fills which office

The two-thirds rules protect fewer offices than they seem to, because the President is elected by
plurality in the second round.

![Diagram: 100 votes elect the Speaker, the Prime Minister and the President, and through them reach judges, ministers, the central bank governor and regulators; 133 votes are needed for eight other offices](docs/figures/powermap.svg)

- A bare majority can staff the presidency, the Government, every new judgeship, the National
  Bank and the regulators. `within_reach_of_a_majority`, `plurality_elects_president`
- Eight offices need two-thirds of all MPs and have **no stand-in named in the text**, so 67 MPs
  voting no can leave them empty. `blockable_offices_have_no_stand_in`,
  `third_blocks_two_thirds_office`
- For five offices Parliament can vote only on the President's nominee. `president_gatekeeps`

![Table of 19 offices: who chooses, who nominates, term, re-election, and who steps in when the office is empty](docs/figures/offices.svg)

- Every fixed term granted by two-thirds outlasts the Parliament that granted it.
  `every_fixed_term_outlasts_parliament`
- The text is silent on re-election for five of the two-thirds offices, including the Prosecutor
  General. `silent_on_reelection`

### Amending the Fundamental Law

![Flow of an amendment: proposal, a vote of 133, signatures, a procedural-only review, and two consequences: the override pattern and self-amendment](docs/figures/amendment.svg)

- Only Parliament amends. The electorate can neither propose nor vote on an amendment.
  `only_parliament_adopts`
- Two-thirds can enact **any content**, and a procedurally valid amendment enters into force
  whatever anyone else does. `two_thirds_can_enact_anything`, `valid_amendment_unstoppable`
- The Court's ruling on an amendment depends only on the procedural record.
  `court_blind_to_content`
- A statute the Court struck down, or the result of a binding referendum, can be re-enacted as an
  amendment. `override`, `two_thirds_can_override_a_referendum`
- The amendment rule can amend itself: two lawful steps lead to a rule under which one MP amends
  everything. `path_to_single_actor`

### Making a law

![Four lawful paths for a law on the President's desk, taking 10, 40, 20 and 50 days](docs/figures/legislation.svg)

- The President has exactly four lawful courses of action and at most two interventions.
  `lawful_sequences`, `president_at_most_two_interventions`
- The Speaker's, the President's and the Court's deadlines add up to at most **50 days**.
  `president_and_court_delay_at_most_50_days`
- A referral on substance that the Court rejects uses up the political veto.
  `referral_forecloses_veto`

### The President

![Election of the President in two rounds, and a table of who holds the President's powers in four situations](docs/figures/president.svg)

- One valid vote can win the second round, and a tie restarts the process with no limit.
  `round2_single_vote`, `round2_tie_fails`
- If the Speaker cannot act, nobody holds the President's powers. Read literally, nobody holds
  them during removal proceedings either, and those have no time limit.
  `gap_speaker_unavailable`, `gap_during_removal`, `suspension_has_no_time_limit`
- A simple majority can move the President's powers to the Speaker by finding a "temporary
  impediment". Removal needs 133 votes and the Court. `impediment_cheaper_than_removal`
- The Government cannot block the President's checks: 15 of the 27 powers in Art. 9 need no
  countersignature. `checks_need_no_countersignature`, `countersignature_census`

### Forming a Government

![Timeline: three rejected nominees on days 0, 15 and 30 give the President the right to dissolve Parliament on day 41](docs/figures/formation.svg)

- Parliament can only elect the President's nominee. `prime_minister_is_a_nominee`
- A President can force a new election after any election. `president_can_force_dissolution`
- The President has no discretionary power to dissolve. `dissolution_only_on_triggers`
- The eight-year limit on Prime Ministers has no interim rule and no nomination deadline, and it
  can fall in mid-term. `eight_year_limit_gap`, `limit_can_fall_mid_term`

### The special legal order

![Timelines for a state of war, a state of emergency and a state of danger, showing when Parliament votes](docs/figures/special-order.svg)

- One vote of 133 MPs declaring a state of war suspends general elections for any length of
  time. Parliament's term then has no upper bound. `war_suspends_elections_indefinitely`,
  `term_unbounded`
- A state of danger needs **one** authorisation, which 67 MPs can give, for any length.
  `danger_one_authorisation`
- Nothing stops the Government from declaring a new state of danger the day after one lapses.
  `danger_redeclaration`
- By asking for a state of war or emergency, the Government gets statute-overriding decrees for up
  to 60 days without a vote. `initiation_gives_sixty_days`
- Under Art. 56 four officeholders can declare a state of war without Parliament, and three if
  the presidency is vacant. `president_can_declare_war`, `three_people_when_presidency_vacant`

### The hierarchy of legal rules

![Hasse diagram of eight kinds of legal rule, with two unranked pairs](docs/figures/hierarchy.svg)

- Six separate articles rank the legal rules, and together they form a consistent strict order.
  `hierarchy_is_strict_order`
- Two pairs are left unranked. `unranked_pairs`
- A cardinal law has no higher rank than an ordinary statute. `cardinal_has_no_higher_rank`

### The referendum

![Every split of the electorate into yes, no and abstain, coloured by whether the referendum result is binding](docs/figures/referendum.svg)

- A binding result needs more than a quarter of all electors on the winning side.
  `binding_needs_quarter`
- Opponents do better by staying home than by voting no. `no_show_paradox`,
  `boycott_always_works`
- Only 200,000 electors can force a referendum. `only_electors_can_force`

### Rights

Rights clauses are kept as uninterpreted predicates: the model does not say what "dignity" or
"proportionate" means, and the theorems hold for every reading.

![The rights that cannot be suspended, and the priorities the text states between rights](docs/figures/rights.svg)

- Under every interpretation, dignity, the torture ban and the core of criminal process keep
  their protection even in a state of war. `dignity_never_suspended`
- The priorities the text states never run in a circle. `priorities_acyclic`
- Read literally, the child's right to protection outranks human dignity, yet it can be suspended
  while the torture ban cannot. `child_protection_outranks_dignity`,
  `top_ranked_right_is_suspendable`
- The text alone does not decide rights cases. `interpretation_decides`

### Deadlines

![Twenty deadlines, with who owes the act, the time allowed, and what the text says if it is missed](docs/figures/deadlines.svg)

- 13 of 20 deadlines have no consequence in the text. `deadlines_without_consequence`
- If the President does not sign a law, the remedies are removal or a finding of "temporary
  impediment". `pocket_veto_cures`
- Only the President can convene a new Parliament's first sitting. `constituent_sitting_has_no_fallback`

### Parliament, the Court, the budget, citizenship

- There is always a Parliament, including after dissolution. `always_a_parliament`
- Nobody can be elected an MP more than three times. The limit counts elections, not years, and
  the transitional rule leaves open whether earlier elections count. `at_most_three_mandates`,
  `three_short_parliaments`, `transitional_counting_matters`
- Individuals reach the Constitutional Court only through their own case. `no_actio_popularis`
- Court members aged 70 or more on 1 October 2026 all leave on the same day. `simultaneous_exit`
- Read literally, Art. 36(5) adds nothing to Art. 36(4). `cumulative_reading_ignores_36_5`,
  `readings_differ`
- If no feasible budget lowers the debt ratio, Parliament cannot lawfully pass one, and the
  President gains a dissolution trigger. `debt_trap_gives_dissolution`
- Only dual citizens can have their citizenship suspended. Art. G(3) is consistent with itself
  only if "deprived" means permanent loss. `sole_citizens_cannot_be_suspended`,
  `G3_consistent_only_if_deprivation_is_permanent`
- A local council can be dissolved by simple majority against the Court's opinion.
  `council_dissolved_against_court_opinion`

### The text itself

![Arc diagram of the 141 internal cross-references between the 147 articles](docs/figures/crossrefs.svg)

- Every cross-reference resolves. `all_refs_resolve`
- Closing point 23 refers to three special legal orders that the body of the text no longer
  contains. `closing_23_names_abolished_regimes`
- Closing point 3 says the transitional rules are points 8 to 26; they now run to point 39.
  `closing_points_beyond_declared_range`
- Closing point 34 is the only place that mentions "a new Constitution".
  `new_constitution_mentioned_once`

![Grid of all 147 articles, coloured by whether they are modelled, kept abstract, or covered by structural checks only](docs/figures/coverage.svg)

## Collisions and structural issues

A separate search asks where provisions pull against each other. Fifty rules were read from the
text as "who must, must not or may do what, and when", and a checker written in Lean compared
all 1,225 pairs. The full report, with every collision and every rule, is
[docs/COLLISIONS.md](docs/COLLISIONS.md).

![Collisions between provisions: 1,225 pairs checked, 40 collisions, 23 settled by the text, 13 only by specialty, 4 left open](docs/figures/collisions.svg)

- 40 pairs collide. Most are ordinary exceptions and not defects. The text itself marks 23: one
  provision names the other or states the substitute rule. `census`, `all_collisions`
- 13 are exceptions the text does not mark. The maxim that the narrower rule prevails settles
  them, as it does in any legal text; the Fundamental Law never states that maxim.
- 4 are left open. A caretaker Government needs an Act's authorisation for every decree
  (22(1)), and in a state of war or emergency the Government needs none (53(1)a, 54(1)).
  Parliament must carry out a binding referendum (8(1)) and bring domestic law into line with
  treaties (Q(2)), and may not pass an Act that conflicts with the Fundamental Law (T(3)).
  `open_collisions`. "Open" means open on the wording: the second pair would very likely be
  settled in favour of the Fundamental Law by systematic interpretation.
- Every reported collision has a situation in which both rules apply, and the verdict does not
  depend on the order of the rules. `every_collision_has_a_situation`, `order_does_not_matter`
- The Speaker must sign within five days and must wait for the Court, which has thirty.
  `speaker_deadline_cannot_be_kept`

Some issues are not collisions between two rules. They come from self-reference, from rules
that defeat themselves, from one function given to two organs, and from results that a lower
threshold can reach.

![Fourteen structural issues, each with its articles and the theorem that proves it](docs/figures/issues.svg)

- No reading makes the Avowal, which declares the 1949 Constitution invalid, and closing
  point 2, which adopts the Fundamental Law on its basis, literally true together.
  `no_literal_reading`
- If term limits are "conditions of election", a third mandate ends when it is won, and each
  reading of the limits leaves one provision with nothing to do. `third_mandate_ends_when_won`,
  `no_reading_without_surplus`
- A Parliament that has lost an election can declare a state of war before the new one sits,
  and then stays until 30 days after the state ends. `outgoing_parliament_can_stay`,
  `first_sitting_has_no_upper_bound`
- The eight-year limit caps the Prime Minister's mandate, not the time in office as caretaker.
  `caretaker_outlasts_the_limit`
- Art. 29 and Art. 42 give the same prosecutorial functions to two organs, and an ordinary Act
  draws the line. `prosecution_is_duplicated`
- 67 of 199 MPs can bring the Government down if confidence is tied to a two-thirds bill; a
  motion of no confidence needs 100. `third_topples_government_on_tied_vote`
- The debt brake's method of calculation is set by the majority it binds.
  `some_method_always_complies`
- In a state of war or emergency a decree may suspend any Act.
  `war_decree_bound_only_by_the_fundamental_law`
- Living in public spaces is forbidden while the State only "strives" to offer shelter.
  `ban_without_guaranteed_alternative`
- Art. C(2) forbids the exclusive possession of power, and no forum can apply it to an
  amendment. `c2_has_no_forum`
- Offices filled by two-thirds have their detailed rules set by an ordinary Act.
  `two_thirds_offices_under_ordinary_acts`
- MPs cannot be instructed, so every duty of Parliament can fail lawfully.
  `every_duty_can_fail_lawfully`
- The standing orders can raise the threshold for nine kinds of decision.
  `standing_orders_can_entrench`
- Seven closed lists or "only" clauses are extended elsewhere without a reference back.
  `leaks_census`

## Gödel's loophole

At his citizenship hearing in 1947 Kurt Gödel began to explain that the United States
Constitution allowed a lawful route to dictatorship. He never wrote the argument down; the
usual reconstruction is that the amendment article can amend itself. `Goedel.lean` tests that
against the Hungarian text by asking which safeguards stand between the amending majority and
content a constitution is meant to rule out: a limit on content, a forum that may apply it, and
a lock that keeps both.

![Eight designs from no safeguard to all three, with the number of amendments each leaves before protected content can be enacted; the Fundamental Law is one of the first two rows](docs/figures/goedel.svg)

- The content can be enacted exactly when one of the three safeguards is missing.
  `capture_reachable_iff`, `closed_never_captured`
- A limit and a forum without a lock cost one extra amendment. `two_steps`, `not_in_one_step`
- The Fundamental Law has no forum (24(5)) and no lock, and a limit only if Art. C(2) binds
  amendments. One amendment by 133 of 199 MPs is enough on either reading. `hungary_one_step`
- That amendment is lawful exactly when C(2) does not bind amendments. Otherwise it is unlawful
  and still takes effect. `hungary_lawful_iff`, `hungary_lawful_route`
- No single addition closes the loophole, and the Court that would be the forum is elected by
  the majority that amends. `hungary_missing`, `guardian_elected_by_the_amending_majority`

Gödel's incompleteness theorems are a different matter and do not apply to this model: its
questions are finite checks and simple arithmetic, all decidable. Two results in the same spirit
are proved instead. Every enforcement scheme has a last line that nothing enforces
(`enforcement_has_a_last_line`), and no text states every test of its own clauses
(`some_test_is_stated_by_no_clause`). [docs/REEVALUATION.md](docs/REEVALUATION.md) explains
what this does and does not mean.

## Repository layout

```
FundamentalLaw/            the model and its theorems (Lean 4)
  Generated/Census.lean    index of the text, generated by scripts/extract.py
FundamentalLaw.lean        root file; imports every module
source/                    plain text of the Fundamental Law as indexed
scripts/extract.py         text -> Census.lean
scripts/Export.lean        model -> docs/data/model.json
scripts/figures.py         model.json -> docs/figures/*.svg   (figlib.py: drawing helpers)
scripts/findings.py        docs/data/findings.json -> docs/FINDINGS.md
scripts/collisions.py      model.json, collision_notes.json -> docs/COLLISIONS.md
docs/FINDINGS.md           all findings with links to their theorems
docs/COLLISIONS.md         the collision search and the structural issues in full
docs/REEVALUATION.md       what the project establishes and what it does not; Gödel
scripts/audit.py           every theorem, by how it is proved -> docs/data/audit.json
scripts/quotes.py          checks quoted Hungarian phrases against the official text
docs/figures/              the figures on this page
docs/data/                 exported tables and the list of findings
```

![Number of theorems in each Lean file](docs/figures/proofmap.svg)

| File | Articles | Content |
|---|---|---|
| `Generated/Census.lean` | all | Generated index of the text |
| `TextAudit.lean` | all | Structure, cross-references, thresholds against the model |
| `Coverage.lean` | all | Which articles are modelled |
| `Basic.lean` | 5(5)–(6), T(4), S(2), … | Votes, quorum, four majority types, 36 decision types |
| `Thresholds.lean` | 5, T, S | Hierarchy of majorities, winning and blocking coalitions |
| `Parliament.lean` | 2–5, XXIII(2) | Continuity, calendar, MP term limit, losing a mandate by absence |
| `Legislation.lean` | 6 | Bill procedure, the President's interventions, maximum delay |
| `Amendment.lean` | S, 8(3)a, 24(5)–(6) | Amendment procedure, procedural-only review, self-amendment |
| `Referendum.lean` | 8 | Initiative, excluded subjects, validity and result |
| `President.lean` | 10–14, closing 34 | Election, removal, succession, transitional term |
| `Powers.lean` | 9 | The President's powers and the countersignature |
| `Government.lean` | 3(3), 16, 20–22 | PM election, eight-year limit, no-confidence, formation, dissolution |
| `Offices.lean` | 5, 10–11, 16, 23–26, 29–30, 41–44 | 19 offices: selection, proposer, term, renewal, age, stand-in |
| `PowerMap.lean` | | What a bare majority can staff, and what needs two-thirds |
| `Court.lean` | 24, closing 35–36 | Petitioners, review types, composition, override pattern |
| `Budget.lean` | 36–37, 44 | Debt rule, budget deadline, interim spending |
| `SpecialOrder.lean` | 48–56 | State of war, emergency and danger; decrees; elections |
| `Hierarchy.lean` | T, 15, 18, 23, 32, 41 | Hierarchy of legal rules |
| `LocalGov.lean` | 32, 35 | Substitute decrees, dissolution of councils |
| `Citizenship.lean` | G, XIV, XXIII | Suspension of citizenship and its effects |
| `Rights.lean` | I–XXXI, 52 | Rights as uninterpreted predicates; suspension; stated priorities |
| `Duties.lean` | | Twenty deadlines and what the text says if they are missed |
| `Deontic.lean` | | Generic collision checker for rules: must, must not, may |
| `Collisions.lean` | 50 rules across the text | The rules, all 40 collisions and how far the text settles each |
| `Overlaps.lean` | 5, 21, 29–30, 36–37, 42–43, 45 | Shared functions, closed lists that leak, cheaper routes to a protected result |
| `Paradoxes.lean` | Avowal, C, XXII, XXIII, 3–4, 20, 22, 52–55, closing 2, 39 | Self-reference, self-defeating rules, duties without an addressee |
| `Goedel.lean` | C(2), S, 24(5) | Gödel's loophole as three safeguards; a regress; the diagonal argument |
| `Consistency.lean` | | A full lawful scenario checked against all the rules; axiom audit |

## Modelling choices

- **Parameters, not guesses.** The number of MPs is a parameter (a cardinal law sets it; examples
  use 199). Factual conditions such as "danger of war" or "temporarily impeded" are plain
  booleans. The content of an amendment is an arbitrary type.
- **Two readings where the text allows two.** Ambiguous passages are modelled as an explicit
  `Reading` type, and a theorem shows where the readings differ.
- **Rights stay abstract.** Theorems about rights quantify over every interpretation.
- **Every definition cites its article**, in the numbering of the official text.

## Limits

- The model encodes what the Fundamental Law itself says. Cardinal laws and the standing orders
  add detail: how vacancies are refilled, who stands in for an officeholder, the Court's quorum.
  Several findings about gaps would change once those are added.
- Most findings rest on encodings that no lawyer has reviewed. The grading in
  [docs/FINDINGS.md](docs/FINDINGS.md) says which.
- The collision search covers the 50 rules it was given. It shows collisions; it does not prove
  that there are no others. "Open" means the wording gives no answer, not that no court could.
- A finding is a property of the text as modelled. It is not a claim about how the institutions
  behave or how the Constitutional Court would read the text, and it is not legal advice.
- Time is coarse: days and months, no calendar.
- The parser reads this one text. Its output for the cross-references and thresholds was checked
  by hand against the source.

## Source

The text in `source/` is the consolidated Fundamental Law as published by the Nemzeti
Jogszabálytár (njt.hu), identifier `2011-4301-02-00`, in force from 1 October 2026.
