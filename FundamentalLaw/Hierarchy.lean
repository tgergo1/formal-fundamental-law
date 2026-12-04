import FundamentalLaw.SpecialOrder

/-!
# The hierarchy of legal rules (Art. T, 15(4), 18(3), 23(4), 32(3), 41(5), 53(1))

* Art. T(2): the legal rules (jogszabály) are the statute, the Government decree, the Prime
  Minister's decree, the ministerial decree, the decree of the Governor of the National Bank, the
  decree of the head of an autonomous regulatory organ, and the local government decree.
* Art. T(3): no legal rule may conflict with the Fundamental Law.
* Art. 15(4): a Government decree may not conflict with a statute.
* Art. 18(3): a decree of a member of the Government (the Prime Minister or a minister) may not
  conflict with a statute, a Government decree or a decree of the Governor of the National Bank.
* Art. 23(4): a regulator's decree may not conflict with a statute, a Government decree, a Prime
  Minister's decree, a ministerial decree or a decree of the Governor of the National Bank.
* Art. 41(5): a decree of the Governor of the National Bank may not conflict with a statute.
* Art. 32(3): a local government decree may not conflict with any other legal rule.
* Art. T(4): a cardinal law is a statute adopted by a special majority; the text gives it no
  higher rank than other statutes.
-/

namespace FL.Hierarchy

open FL FL.SpecialOrder

inductive Norm
  | fundamentalLaw | statute | govDecree | mnbDecree | pmDecree | ministerDecree
  | regulatorDecree | localDecree
deriving Repr, DecidableEq

def Norm.all : List Norm :=
  [.fundamentalLaw, .statute, .govDecree, .mnbDecree, .pmDecree, .ministerDecree,
   .regulatorDecree, .localDecree]

theorem Norm.all_complete (n : Norm) : n ∈ Norm.all := by cases n <;> decide

/-- `below a b`: the text says that `a` may not conflict with `b`. Only what the text states. -/
def below : Norm → Norm → Bool
  | .fundamentalLaw, _ => false
  | _, .fundamentalLaw => true                                   -- T(3)
  | .govDecree, .statute => true                                 -- 15(4)
  | .mnbDecree, .statute => true                                 -- 41(5)
  | .pmDecree, .statute | .pmDecree, .govDecree | .pmDecree, .mnbDecree => true        -- 18(3)
  | .ministerDecree, .statute | .ministerDecree, .govDecree
  | .ministerDecree, .mnbDecree => true                          -- 18(3)
  | .regulatorDecree, .statute | .regulatorDecree, .govDecree | .regulatorDecree, .pmDecree
  | .regulatorDecree, .ministerDecree | .regulatorDecree, .mnbDecree => true           -- 23(4)
  | .localDecree, .localDecree => false
  | .localDecree, _ => true                                      -- 32(3)
  | _, _ => false

/-- **The hierarchy is coherent**: "may not conflict with" is irreflexive, asymmetric and
transitive, so the rules stated in six different articles never order two kinds of legal rule in
a circle. -/
theorem hierarchy_is_strict_order :
    (∀ a, below a a = false) ∧
    (∀ a b, below a b = true → below b a = false) ∧
    (∀ a b c, below a b = true → below b c = true → below a c = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> decide
  · intro a b c; cases a <;> cases b <;> cases c <;> decide

/-- The Fundamental Law is on top and a local decree at the bottom. -/
theorem top_and_bottom (n : Norm) :
    (n ≠ .fundamentalLaw → below n .fundamentalLaw = true) ∧
    (n ≠ .localDecree → below .localDecree n = true) := by
  cases n <;> decide

/-- Pairs of different kinds of legal rule that the text leaves unranked. -/
def unranked : List (Norm × Norm) :=
  (Norm.all.flatMap fun a => Norm.all.map fun b => (a, b)).filter
    fun p => p.1 ≠ p.2 && !below p.1 p.2 && !below p.2 p.1

/-- **Finding: two pairs are left unranked.** The text does not say whether a Government decree
or a decree of the National Bank's Governor prevails, nor whether a Prime Minister's decree or a
ministerial decree does. Every other pair is ordered. -/
theorem unranked_pairs :
    unranked = [(.govDecree, .mnbDecree), (.mnbDecree, .govDecree),
                (.pmDecree, .ministerDecree), (.ministerDecree, .pmDecree)] := by decide

/-- Art. 18(3) even makes the gap visible: a minister's decree must yield to both a Government
decree and a National Bank decree, which may themselves disagree. -/
theorem minister_below_two_unranked :
    below .ministerDecree .govDecree = true ∧ below .ministerDecree .mnbDecree = true ∧
    below .govDecree .mnbDecree = false ∧ below .mnbDecree .govDecree = false := by decide

/-! ## Cardinal laws -/

/-- A cardinal law differs from an ordinary statute only in how it is voted (Art. T(4)); both are
"statute" in the hierarchy. A Government decree is below both, and neither is below the other. -/
inductive StatuteKind | ordinary | cardinal
deriving Repr, DecidableEq

def StatuteKind.rank (_ : StatuteKind) : Norm := .statute

theorem cardinal_has_no_higher_rank (a b : StatuteKind) : below a.rank b.rank = false := rfl

/-- Art. 17(4): an ordinary statute may amend the provision of a cardinal law that designates a
ministry, a minister or an administrative organ. -/
def ordinaryStatuteMayAmend (designatesMinistryOrOrgan : Bool) : StatuteKind → Bool
  | .ordinary => true
  | .cardinal => designatesMinistryOrOrgan

/-! ## The special legal order inverts one step of the ladder -/

/-- In a special legal order a Government decree may suspend or deviate from statutes
(Art. 53(1)), so it is no longer below them. -/
def belowIn (r : Regime) (authorised : Bool) (a b : Norm) : Bool :=
  if a = .govDecree ∧ b = .statute ∧ decreeOverridesStatute r authorised then false
  else below a b

/-- Whatever the regime, the Fundamental Law stays on top (Art. 52(1), T(3)). -/
theorem fundamental_law_stays_on_top (r : Regime) (auth : Bool) (n : Norm)
    (h : n ≠ .fundamentalLaw) : belowIn r auth n .fundamentalLaw = true := by
  cases n <;> simp_all [belowIn, below]

/-- In a state of war or emergency the Government's decree and Parliament's statute are unranked;
in normal times the decree yields. -/
theorem special_order_unranks_decree_and_statute :
    belowIn .normal false .govDecree .statute = true ∧
    belowIn .war false .govDecree .statute = false ∧
    belowIn .war false .statute .govDecree = false ∧
    belowIn .danger false .govDecree .statute = true ∧
    belowIn .danger true .govDecree .statute = false := by decide

end FL.Hierarchy
