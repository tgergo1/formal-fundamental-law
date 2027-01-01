# Re-evaluation: what this formalisation establishes, and what it does not

1 January 2027. A critical second look at the whole project: the model, its 89 findings, and the
idea of formalising a constitution at all. It also tests Gödel's loophole against the text and
asks whether Gödel's theorems have anything to say here.

## Verdict

- **The idea is sound for the machinery of a constitution and weak for its values.** Who decides
  what, with how many votes, by which deadline and in which order can be written down exactly,
  and consequences can be proved. Rights and principles cannot, and the model rightly leaves
  them abstract.
- **A proof here guarantees less than the earlier headline numbers suggested.** Lean shows that
  a statement follows from the model. It shows that the model matches the text only for the
  voting thresholds, the cross-references and the structure. Everything else is a reading by
  hand. Of the 89 findings, 14 rest on machine-checked links to the text, 30 are real
  consequences of hand-written procedures, 30 only restate what was encoded, 13 depend on a
  named reading, and 2 are general facts.
- **Gödel's loophole is in the text in its plainest form.** One amendment by two-thirds of all
  MPs can enact any content. Closing the loophole takes three safeguards together, and the text
  has none of them for certain.
- **Gödel's incompleteness theorems do not apply to this model**, and it would be wrong to
  dress the findings in them. Two results in the same spirit do carry over, and both are now
  proved: a regress and the diagonal argument.

![What the findings rest on](figures/evidence.svg)

## 1. What a proof means here

Between the official text and a finding there are two steps.

1. **From the text to the model.** Somebody reads an article and writes a definition.
2. **From the model to the theorem.** Lean checks the proof.

Lean closes the second step completely. It closes the first only where `TextAudit.lean` reaches:
every threshold phrase in the text has a matching decision in the model and the reverse, every
cross-reference resolves, and the structure is counted by a script. For the rest, a theorem is
exactly as good as the reading behind it.

Each finding in [FINDINGS.md](FINDINGS.md) now carries a **basis**, graded by hand:

| Basis | Findings | What carries the weight |
|---|---|---|
| counted from the text | 4 | the script and the text; nothing is read by hand |
| arithmetic of the thresholds | 10 | arithmetic, on majorities that Lean checks against the text |
| consequence of an encoded procedure | 30 | a real proof, on an encoding that Lean cannot check |
| restates the encoding | 30 | the article cited; Lean confirms only that the model says so |
| holds on a stated reading | 13 | the reading it names |
| true of any system of rules | 2 | logic alone |

The count of theorems says little. Of 267 theorems, 121 have no variables: Lean computes a table
lookup or a fixed example and compares. 138 are general statements and 8 need induction. The
earlier README led with the total; it now leads with the grading.

## 2. What the audit found

- **One misquote.** Of 62 Hungarian phrases quoted in the sources, one (Art. 2(3)) was not
  verbatim. It is fixed, and `scripts/quotes.py` now checks every quotation against the official
  text on each run. Most definitions cite an article without quoting it, so this check covers
  little of the model so far.
- **Findings that are true by construction.**
  - Finding 8 (the amendment rule can amend itself): the model lets an amendment replace
    anything, so the theorem records that premise and does not test it. Findings 83 to 86
    replace it with a classification that can fail.
  - Finding 69 (some method of counting always satisfies the debt brake): the model allows any
    method at all. The real limit is the ordinary meaning of "államadósság", which the model
    does not capture.
  - Finding 7 (the Court is blind to content) is Art. 24(5) as encoded.
- **The collision search overstated its result.** "40 collisions" reads like 40 defects. 23 are
  exceptions that the text itself marks. 13 are exceptions it does not mark, which any lawyer
  resolves with the specialty canon without a second thought. Of the 4 left open, the two that
  set Art. T(3) against a referendum or a treaty would very likely be settled in favour of the
  Fundamental Law by systematic interpretation. Only the caretaker Government's decree power in
  a state of war or emergency looks open in substance, and I have not checked whether a cardinal
  Act or case law settles it.
- **"Consistency" claimed too much.** Finding 57 shows one scenario that passes the modelled
  checks. That is weaker than freedom from conflict. The model cannot be logically inconsistent
  in any case, because its rules are definitions.
- **"13 of 20 deadlines have no consequence" needs context.** Some unsanctioned duty is
  unavoidable in any scheme (section 5), and the general remedies of Art. 13 and Art. 21 remain.
- **The word "paradox" was used loosely.** Most entries in `Paradoxes.lean` are tensions that
  appear on one reading. Finding 73 shows that the literal reading of the Avowal fails; the
  usual reading treats that sentence as a political declaration.

What was never done, and still limits every finding:

- No lawyer has reviewed the encodings.
- Cardinal Acts, the standing orders and the case law of the Constitutional Court are outside
  the model. A "gap in the Fundamental Law" is often filled there.
- The model has not been tested against real events, such as a presidential resignation or an
  actual amendment.
- The text is the version in force from 1 October 2026. The official site cannot be reached from
  the build environment, so later changes are not reflected.
- 54 of 147 articles are modelled. The findings are about procedure, not about rights.

## 3. What holds up best

These rest on the text through a machine-checked link, or on short procedures that are easy to
compare with the articles:

- The arithmetic of majorities: "two-thirds of those present" can be 67 of 199; a blocking third
  must attend; only half of the seats can deny a quorum (findings 11 to 13).
- The text audit: closing point 23 refers to legal orders that no longer exist, and closing
  point 3 gives a range of transitional points that is out of date (findings 2 and 3).
- The President and the Court can delay a law by at most 50 days, in exactly four lawful
  sequences (findings 19 and 20).
- What a bare majority can staff and what needs two-thirds (finding 35).
- The amending power has no limit of content and the Court reviews procedure only (findings 6,
  10, 83 to 86).
- A state of war suspends general elections with no upper bound (finding 18).

## 4. Gödel's loophole

**The story, and how much of it is known.** At his citizenship hearing in December 1947 Kurt
Gödel started to explain that the United States Constitution allowed a lawful route to
dictatorship. The judge moved on, and Gödel never wrote the argument down. It is known only from
Oskar Morgenstern's account. The usual reconstruction, by F. E. Guerra-Pujol (2013), is that the
amendment article can be used to amend itself, its own limits included. Alf Ross raised the same
puzzle for the Danish constitution in 1969. So "Gödel's loophole" is a conjecture about what
Gödel meant, and it has nothing to do with his theorems beyond self-reference.

**The test.** `Goedel.lean` asks which safeguards stand between the amending majority and
content the constitution is meant to rule out:

- a **limit**: a clause that forbids the content, also by amendment;
- a **forum**: a body that may refuse effect to an amendment for what it says;
- a **lock**: the limit, the forum and the lock itself may not be repealed.

![Gödel's loophole as a question of three safeguards](figures/goedel.svg)

**Results.**

- The content can be enacted by some sequence of amendments exactly when one of the three is
  missing (`capture_reachable_iff`). With all three, no sequence of any length does it
  (`closed_never_captured`).
- A limit and a forum without a lock cost one extra amendment: repeal first, then enact
  (`two_steps`, `not_in_one_step`).
- **The Fundamental Law has no forum and no lock.** Art. 24(5) confines the Court to procedural
  requirements, and Art. S, C(2) and 24(5) can be amended like anything else. It has a limit
  only if Art. C(2), which forbids aiming at the exclusive possession of power, binds
  amendments. On either reading one amendment by 133 of 199 MPs is enough (`hungary_one_step`).
- That amendment is lawful exactly when C(2) does not bind amendments. If it does, the amendment
  is unlawful and takes effect anyway, and two lawful amendments achieve the same
  (`hungary_lawful_iff`, `hungary_lawful_route`).
- No single addition closes the loophole (`hungary_missing`). Review of content by the Court
  would buy one amendment, and the Court's members are elected by the same majority that amends
  (`guardian_elected_by_the_amending_majority`).

**Limits of this result.** The model takes "protected content" as given and does not say what
it should be. It treats adopting a new constitution like an amendment, as Art. S(2) does. It
leaves out everything beyond the text that may restrain an amending majority: European Union
law, international courts, elections, and the refusal of officials to comply. The closed design
is closed only inside the rules. Someone still has to apply the lock, which is the point of the
next section.

## 5. Do Gödel's incompleteness theorems apply?

**No.** The first theorem says that a consistent formal theory, if it can express the
arithmetic of addition and multiplication, leaves some true statements unprovable. The second
says that such a theory cannot prove its own consistency. Neither describes this model.

- **The model is far too weak to be incomplete in that sense.** Its questions are finite checks
  or arithmetic of the form "twice the seats against three times the votes", where unknowns are
  added and multiplied by fixed numbers only. That fragment (Presburger arithmetic) is complete
  and decidable. `captureDecidable` makes the point for the loophole: the question has a
  decision procedure. One place does multiply two unknowns, the comparison of debt ratios in
  `Budget.lean`, and the statements proved there are elementary.
- **A gap in the law is not Gödelian incompleteness.** When the text does not say who leads the
  Government after the eight-year limit, a rule can be added. Gödel's incompleteness survives
  every addition. Calling legal gaps "incompleteness in Gödel's sense" is a pun.
- **Conflict between rules is not inconsistency in Gödel's sense.** Two rules that pull apart
  are a problem of interpretation. A formal theory that proves a contradiction proves
  everything.
- **Where the second theorem does touch the project** is underneath it. Lean cannot prove its
  own consistency, so "no `sorry`, no added axioms" is the strongest guarantee available. Every
  theorem here is true if Lean's logic is sound.

What carries over is the method, not the theorems.

- **Self-reference.** Art. S amends Art. S. The Avowal declares invalid the constitution under
  whose amendment rule the Fundamental Law was adopted (finding 73). These are the legal
  cousins of a sentence that speaks about itself.
- **A regress** (`enforcement_has_a_last_line`). If every duty is backed by a further duty, the
  backing runs in a circle or never ends. So every workable scheme has a last line that nothing
  enforces. In the text no missed deadline makes a further duty fall due
  (`every_deadline_is_a_last_line`). The useful question about finding 55 is therefore which
  duties were left on the last line, not how many.
- **The diagonal argument** (`some_test_is_stated_by_no_clause`). Read each clause as a test of
  clauses; some test is stated by no clause. The test of validity cannot come entirely from
  inside the text. Jurists know this as the problem of the basic norm. It is an analogy with
  incompleteness, and the repository says so.

Undecidability could enter a legal system that let rules depend on arbitrary computations, or
in a game of unlimited self-amendment such as Peter Suber's Nomic. It does not enter here, and
for an unflattering reason: the question "can this constitution lawfully become X?" is trivial
when the answer is yes for every X in one step.

## 6. Is the idea worth pursuing?

Yes, as an audit tool for procedure, with the grading kept in view.

- **What it is good for.** Forcing every ambiguity into the open as an explicit choice of
  reading. Exhausting finite case tables that nobody checks by hand. Arithmetic that holds for
  every size of Parliament. Catching stale references whenever the text changes. Running a
  draft text through the same checks before it is adopted.
- **What it is not.** It is not legal interpretation, and it cannot tell which reading a court
  would take. It is not a measure of quality: a text could pass every check here and be a bad
  constitution.
- **It is not new.** Statutes have been encoded as logic programs since the British Nationality
  Act (Sergot and others, 1986), tax law is compiled from a legal specification language in
  Catala (2021), and self-amendment was studied at book length by Peter Suber (1990). The
  critics have been equally consistent: the hard part of law is the open texture of its terms
  (Hart), which no encoding removes. This project sits inside that debate and does not settle
  it. What it adds is a mechanical link from the official text to the model for the part of the
  text that is arithmetic.

What would make the findings sounder, in order of value:

1. Review of the 30 encoded procedures by a constitutional lawyer.
2. A verbatim quotation from the text beside every definition, so that `quotes.py` covers the
   whole model and not 62 phrases.
3. The cardinal Acts on Parliament, the Constitutional Court and the officeholders.
4. Real events replayed as tests.
5. A build check on every change.

## 7. What changed in this revision

- `FundamentalLaw/Goedel.lean`: the three-safeguard classification, the Hungarian instance, the
  regress and the diagonal argument (19 theorems).
- Every finding graded by basis; seven new findings (83 to 89); notes on nine earlier ones.
- `scripts/audit.py` classifies every theorem by how it is proved; `scripts/quotes.py` checks
  quotations against the text.
- Two new figures: what the findings rest on, and Gödel's loophole.
- The README and the collision report state the limits up front.

## Sources

- Gödel's hearing and the reconstructions of his argument:
  [Gödel's Loophole](https://en.wikipedia.org/wiki/G%C3%B6del%27s_Loophole) (Wikipedia);
  F. E. Guerra-Pujol, "Gödel's Loophole", *Capital University Law Review* 41 (2013).
- Alf Ross, "On Self-Reference and a Puzzle in Constitutional Law", *Mind* 78 (1969).
- Peter Suber, *The Paradox of Self-Amendment* (1990).
- M. Sergot and others, "The British Nationality Act as a Logic Program", *Communications of
  the ACM* 29 (1986).
- D. Merigoux, N. Chataing, J. Protzenko, "Catala: A Programming Language for the Law", ICFP
  2021.
- H. L. A. Hart, *The Concept of Law* (1961), on open texture and the rule of recognition.

The bibliographic details of the last five entries are given from memory and were not
re-checked for this revision.
