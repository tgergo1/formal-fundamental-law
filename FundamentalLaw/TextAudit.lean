import FundamentalLaw.Basic

/-!
# Machine audit of the model against the text

`FL.Census` is generated from the official text by `scripts/extract.py`. It lists every
article, paragraph and point, every internal cross-reference, every voting-threshold phrase
and every mention of a cardinal law. This file checks, inside Lean:

* the structure of the text (how many articles, which slots are empty);
* that every cross-reference points at a provision that exists;
* that the model's voting thresholds and the text's threshold phrases match one to one, so the
  model neither misses a qualified majority nor invents one;
* that the closing provisions refer to special legal orders the body no longer defines.
-/

namespace FL.TextAudit

open FL FL.Census

def found (l : Loc) : Bool := provisions.any (fun p => p.loc == l)
def live (l : Loc) : Bool := provisions.any (fun p => p.loc == l && !p.repealed)

/-- Article headers of one part of the text. -/
def articles (part : Nat) : List Nat :=
  (provisions.filter (fun p => p.loc.part == part && p.loc.para == 0 && p.loc.point == 0)).map
    (·.loc.art)

/-! ## Structure -/

/-- The text has 21 articles in the Foundation (A–U), 31 in Freedom and Responsibility
(I–XXXI), 56 in The State and 39 closing points, each numbered without gaps. -/
theorem structure_of_text :
    articles 0 = List.range' 1 21 ∧ articles 1 = List.range' 1 31 ∧
    articles 2 = List.range' 1 56 ∧ articles 3 = List.range' 1 39 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Nine slots are empty (repealed): Art. 5(9), 9(4)g, 27(4), 37(4), 37(5), 38(6), 39(3), 44(3)
and closing point 15. -/
theorem repealed_slots :
    (provisions.filter (·.repealed)).map (·.loc) =
      [⟨2, 5, 9, 0⟩, ⟨2, 9, 4, 7⟩, ⟨2, 27, 4, 0⟩, ⟨2, 37, 4, 0⟩, ⟨2, 37, 5, 0⟩, ⟨2, 38, 6, 0⟩,
       ⟨2, 39, 3, 0⟩, ⟨2, 44, 3, 0⟩, ⟨3, 15, 0, 0⟩] := by decide +kernel

/-! ## Cross-references -/

/-- **Every internal cross-reference resolves**: all 141 references to an article, paragraph or
point name a provision that exists in the text. -/
theorem all_refs_resolve : refs.all (fun r => found r.tgt) = true := by decide +kernel

theorem refs_count : refs.length = 141 := by decide +kernel

/-- The only references to an empty provision are the two ranges in closing points 3
("points 8–26") and 11 ("points 12–18"), which span the repealed closing point 15. -/
theorem refs_to_repealed :
    (refs.filter (fun r => !live r.tgt)).map (fun r => (r.src, r.tgt)) =
      [(⟨3, 3, 0, 0⟩, ⟨3, 15, 0, 0⟩), (⟨3, 11, 0, 0⟩, ⟨3, 15, 0, 0⟩)] := by decide +kernel

/-- Closing point 3 says the transitional provisions are in points 8–26; the text now runs to
point 39, and points 27–39 are transitional rules too. -/
theorem closing_points_beyond_declared_range :
    (articles 3).filter (fun n => 26 < n) = List.range' 27 13 := by decide +kernel

/-! ## Voting thresholds: text against model -/

theorem decisions_complete (d : Decision) : d ∈ Decision.all := by
  cases d <;> decide

/-- The text contains 24 two-thirds phrases (17 of all MPs, 7 of those present), 3 "more than half of all MPs" phrases and the
default rule of Art. 5(6). -/
theorem threshold_phrase_counts :
    (thresholdPhrases.filter (·.kind == 3)).length = 17 ∧
    (thresholdPhrases.filter (·.kind == 2)).length = 7 ∧
    (thresholdPhrases.filter (·.kind == 1)).length = 3 ∧
    (thresholdPhrases.filter (·.kind == 0)).map (·.loc) = [⟨2, 5, 6, 0⟩] := by decide +kernel

/-- **The model misses no qualified majority.** For every threshold phrase in the text there is a
modelled decision at the same place requiring the same majority. -/
theorem every_phrase_is_modelled :
    thresholdPhrases.all (fun t => t.kind == 0 ||
      Decision.all.any (fun d => d.loc == t.loc && d.requires.code == t.kind)) = true := by decide +kernel

/-- **The model invents no qualified majority.** Every modelled decision that requires more than a
simple majority has a matching phrase in the text at the place it cites. -/
theorem every_qualified_decision_is_in_text :
    Decision.all.all (fun d => d.requires == .simple ||
      thresholdPhrases.any (fun t => t.loc == d.loc && t.kind == d.requires.code)) = true := by
  decide +kernel

/-- Decisions modelled with the default simple majority cite a provision that exists and that
carries no threshold phrase of its own, so Art. 5(6) applies. -/
theorem default_rule_decisions :
    Decision.all.all (fun d => d.requires != .simple ||
      (found d.loc && !thresholdPhrases.any (fun t => t.loc == d.loc))) = true := by decide +kernel

/-! ## Special legal orders named in the closing provisions -/

/-- **Dangling references.** Closing point 23 tells the reader to apply "the Fundamental Law's
provisions on" a state of national crisis (rendkívüli állapot), a state of preventive defence
(megelőző védelmi helyzet) and an unexpected attack (váratlan támadás). None of these names
occurs anywhere in the body of the text any more: Art. 48 now knows only the state of war, the
state of emergency and the state of danger. -/
theorem closing_23_names_abolished_regimes :
    (regimeNames.filter (fun r => r.2.1 == 0 && r.2.2 != 0)).map (·.1) = [3, 4, 5] ∧
    (regimeNames.filter (fun r => r.2.1 != 0)).map (·.1) = [0, 1, 2] := by decide +kernel

/-! ## Cardinal laws -/

/-- 59 paragraphs reserve a matter to a cardinal law or mention one: 7 in the Foundation,
13 in Freedom and Responsibility, 35 in The State, 4 in the closing provisions. -/
theorem cardinal_census :
    cardinalMentions.length = 59 ∧
    (cardinalMentions.filter (·.part == 0)).length = 7 ∧
    (cardinalMentions.filter (·.part == 1)).length = 13 ∧
    (cardinalMentions.filter (·.part == 2)).length = 35 ∧
    (cardinalMentions.filter (·.part == 3)).length = 4 := by decide +kernel

end FL.TextAudit
