import FundamentalLaw.TextAudit

/-!
# Coverage: which articles the model reaches

Every article of the text gets one of three labels:

* `modelled`: its rules are encoded as definitions and used in theorems;
* `abstract`: a rights clause, represented by an uninterpreted predicate (Art. I(3) and Art.
  XXIII are modelled exactly; the rest of "Freedom and Responsibility" is kept abstract);
* `structureOnly`: declaratory, programmatic, historical or spent transitional text, or matters
  the text delegates to statute. These are covered only by the structural checks of
  `FL.TextAudit` (existence, cross-references, thresholds).

Numbering as in `FL.Census`.
-/

namespace FL.Coverage

open FL FL.Census

inductive Status | modelled | abstract | structureOnly
deriving Repr, DecidableEq

/-- Articles whose rules are modelled. Foundation: E, G, S, T. Freedom and Responsibility: I,
XXIII. The State: see the list. Closing provisions: points 23, 34, 35, 36, 39. -/
def modelledArticles : List (Nat × Nat) :=
  [(0, 5), (0, 7), (0, 19), (0, 20), (1, 1), (1, 23)] ++
  ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29,
    30, 32, 35, 36, 37, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56].map fun a => (2, a)) ++
  [(3, 23), (3, 34), (3, 35), (3, 36), (3, 39)]

def status (part art : Nat) : Status :=
  if modelledArticles.contains (part, art) then .modelled
  else if part == 1 then .abstract
  else .structureOnly

def count (s : Status) (part : Nat) : Nat :=
  ((TextAudit.articles part).filter fun a => status part a == s).length

/-- Every modelled article exists in the text. -/
theorem modelled_articles_exist :
    modelledArticles.all (fun p => TextAudit.found ⟨p.1, p.2, 0, 0⟩) = true := by decide +kernel

/-- **Coverage of the 147 articles**: 54 modelled, 29 kept as abstract rights, 64 covered by the
structural checks only. The State part, the institutional core, is modelled in 43 of its 56
articles; the 13 left out are Art. 7, 19, 27, 28, 31, 33, 34, 38, 39, 40, 45, 46 and 47. -/
theorem coverage :
    (count .modelled 0, count .modelled 1, count .modelled 2, count .modelled 3) = (4, 2, 43, 5) ∧
    (count .abstract 0, count .abstract 1, count .abstract 2, count .abstract 3) = (0, 29, 0, 0) ∧
    (count .structureOnly 0, count .structureOnly 1, count .structureOnly 2,
      count .structureOnly 3) = (17, 0, 13, 34) ∧
    (TextAudit.articles 2).filter (fun a => status 2 a == .structureOnly) =
      [7, 19, 27, 28, 31, 33, 34, 38, 39, 40, 45, 46, 47] := by decide +kernel

end FL.Coverage
