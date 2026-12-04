import FundamentalLaw.Hierarchy

/-!
# Local governments (Art. 31–35)

* Art. 32(3): a local decree may not conflict with any other legal rule.
* Art. 32(4): the capital or county government office may ask a court to review a local decree.
* Art. 32(5): if a local government fails to adopt a decree or decision it is bound by statute to
  adopt, and still fails after the date set by a court, the court orders the head of the
  government office to adopt it in the local government's name.
* Art. 35(2): local elections every five years, together with the European Parliament election.
* Art. 35(3): the council's mandate lasts until the day of the next general local election; the
  mayor's until the new mayor is elected.
* Art. 35(5): Parliament dissolves a council that operates in breach of the Fundamental Law, on
  the Government's motion, submitted after asking the Constitutional Court's opinion.
* Art. 35(6): dissolution also ends the mayor's mandate.
-/

namespace FL.LocalGov

open FL

/-- The steps before the Government's appointee may legislate in a municipality's name
(Art. 32(5)). -/
structure Omission where
  statutoryDuty : Bool
  courtFoundOmission : Bool
  courtDeadlinePassed : Bool
  courtOrderedSubstitution : Bool
deriving Repr, DecidableEq

def substituteDecreeAllowed (o : Omission) : Bool :=
  o.statutoryDuty && o.courtFoundOmission && o.courtDeadlinePassed && o.courtOrderedSubstitution

/-- The central government can legislate for a municipality only through a court, twice. -/
theorem substitution_needs_two_court_decisions (o : Omission)
    (h : substituteDecreeAllowed o = true) :
    o.courtFoundOmission = true ∧ o.courtOrderedSubstitution = true := by
  simp [substituteDecreeAllowed] at h; exact ⟨h.1.1.2, h.2⟩

/-- Dissolving a council (Art. 35(5)). The Constitutional Court's opinion must be asked for; the
text does not make it binding. -/
structure Dissolution where
  governmentMotion : Bool
  courtOpinionRequested : Bool
  courtOpinionFavourable : Bool
  vote : Vote
deriving Repr, DecidableEq

def dissolutionLawful (d : Dissolution) : Bool :=
  d.governmentMotion && d.courtOpinionRequested && Decision.dissolveLocalCouncil.passes d.vote

/-- **Finding: a simple majority can dissolve any local council against the Court's opinion.**
The opinion is a step in the procedure, not a condition, and the vote needs no special majority:
51 of 100 MPs present suffice. Dissolution also removes the directly elected mayor
(Art. 35(6)), and the text names nobody to run the municipality until the by-election. -/
theorem council_dissolved_against_court_opinion :
    dissolutionLawful ⟨true, true, false, ⟨199, 100, 51⟩⟩ = true := by decide

/-- Only the Government can start it: Parliament cannot dissolve a council of its own motion. -/
theorem dissolution_needs_government_motion (d : Dissolution) (h : dissolutionLawful d = true) :
    d.governmentMotion = true ∧ d.courtOpinionRequested = true := by
  simp [dissolutionLawful] at h; exact ⟨h.1.1, h.1.2⟩

/-- Local and parliamentary cycles: five years against four, so the two elections coincide in
the same year only every twenty years. -/
theorem cycles_align_every_twenty_years (k : Nat) (h : 0 < k) (h4 : k % 4 = 0) (h5 : k % 5 = 0) :
    20 ≤ k := by omega

/-- A local decree is at the bottom of the hierarchy of legal rules. -/
theorem local_decree_lowest (n : Hierarchy.Norm) (h : n ≠ .localDecree) :
    Hierarchy.below .localDecree n = true := (Hierarchy.top_and_bottom n).2 h

end FL.LocalGov
