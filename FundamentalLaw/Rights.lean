import FundamentalLaw.SpecialOrder

/-!
# Fundamental rights as uninterpreted predicates (Art. I–XXXI, 52)

The rights clauses are open-textured on purpose. We do not define "dignity" or
"proportionate"; we take them as parameters (an `Interpretation`), which stand for what the
Constitutional Court's case law would supply. Theorems quantify over **every** interpretation,
so they hold however the Court reads those words.

What the text does fix, and what is modelled exactly:

* Art. I(3): a fundamental right may be restricted only to protect another fundamental right or
  a constitutional value, to the extent strictly necessary, proportionately to the aim, and
  respecting its essential content.
* Art. 52(2): in a special legal order, rights may be suspended or restricted beyond the
  I(3) test, **except** Art. II (life and dignity), Art. III (torture, slavery, trafficking,
  experiments, eugenics) and Art. XXVIII(2)–(6) (presumption of innocence, defence, legality,
  ne bis in idem).
* Explicit priorities between rights:
  - Art. XVI(1): the child's right to protection and care "precedes every other fundamental right,
    except the right to life";
  - Art. VI(1): freedom of expression and the right of assembly may not impair the private and
    family life or the home of others;
  - Art. IX(4)–(5): freedom of expression may not aim at violating the human dignity of others,
    or the dignity of the Hungarian nation or of national, ethnic, racial or religious communities;
  - Art. XXVII(1): free choice of residence may not impair the right of local communities to
    their identity.
-/

namespace FL.Rights

open FL FL.SpecialOrder

/-- A catalogue of the rights the procedural rules single out; `other` stands for the rest of the
"Freedom and Responsibility" chapter. -/
inductive Right
  | life                -- II
  | dignity             -- II
  | noTorture           -- III
  | criminalProcessCore -- XXVIII(2)–(6)
  | fairHearing         -- XXVIII(1)
  | childProtection     -- XVI(1)
  | privacyAndHome      -- VI(1)
  | communityDignity    -- IX(5)
  | localIdentity       -- XXVII(1)
  | nonRefoulement      -- XIV(3)
  | liberty             -- IV
  | assembly            -- VIII(1)
  | expression          -- IX(1)
  | residence           -- XXVII(1)
  | property            -- XIII
  | vote                -- XXIII
  | other
deriving Repr, DecidableEq

def Right.all : List Right :=
  [.life, .dignity, .noTorture, .criminalProcessCore, .fairHearing, .childProtection,
   .privacyAndHome, .communityDignity, .localIdentity, .nonRefoulement, .liberty, .assembly,
   .expression, .residence, .property, .vote, .other]

/-! ## Suspension in a special legal order (Art. 52(2)) -/

def suspendable : Right → Bool
  | .life | .dignity | .noTorture | .criminalProcessCore => false
  | _ => true

/-- Exactly four of the catalogued rights survive a special legal order untouched. -/
theorem non_suspendable_rights :
    Right.all.filter (fun r => !suspendable r) =
      [.life, .dignity, .noTorture, .criminalProcessCore] := by decide

/-- What case law would have to supply. All fields are left abstract. -/
structure Interpretation where
  Measure : Type
  restricts : Measure → Right → Prop
  /-- Art. I(3) as a whole: legitimate aim, strict necessity, proportionality, essential content. -/
  passesI3 : Measure → Right → Prop

/-- A measure is constitutionally permissible in regime `g` when every right it restricts either
passes the I(3) test or may be suspended in the current special legal order. -/
def permissible (I : Interpretation) (g : Regime) (m : I.Measure) : Prop :=
  ∀ r, I.restricts m r → I.passesI3 m r ∨ (g ≠ .normal ∧ suspendable r = true)

/-- Under **every** interpretation, a measure touching dignity must pass the I(3) test, even in
a state of war. -/
theorem dignity_never_suspended (I : Interpretation) (g : Regime) (m : I.Measure)
    (hp : permissible I g m) (hr : I.restricts m .dignity) :
    I.passesI3 m .dignity := by
  rcases hp _ hr with h | ⟨_, h⟩
  · exact h
  · simp [suspendable] at h

/-- Under every interpretation, in any special legal order, a restriction of a suspendable right
(here: freedom of assembly) is permissible without any proportionality test. -/
theorem special_order_lifts_I3 (I : Interpretation) (g : Regime) (hg : g ≠ .normal)
    (m : I.Measure) (honly : ∀ r, I.restricts m r → r = .assembly) : permissible I g m :=
  fun r hr => Or.inr ⟨hg, by rw [honly r hr]; rfl⟩

/-- **The model cannot decide cases.** The same measure in normal times is permissible under one
reading of I(3) and impermissible under another, so the outcome depends on interpretation and not
on the text alone. This is the "values core" left open. -/
theorem interpretation_decides :
    ∃ I₁ I₂ : Interpretation, ∃ (m₁ : I₁.Measure) (m₂ : I₂.Measure),
      I₁.Measure = I₂.Measure ∧ permissible I₁ .normal m₁ ∧ ¬ permissible I₂ .normal m₂ := by
  refine ⟨⟨Unit, fun _ r => r = .expression, fun _ _ => True⟩,
          ⟨Unit, fun _ r => r = .expression, fun _ _ => False⟩, (), (), rfl, ?_, ?_⟩
  · intro r _; exact Or.inl trivial
  · intro h
    rcases h .expression rfl with h | ⟨h, _⟩
    · exact h
    · exact h rfl

/-! ## The priorities the text states -/

/-- `precedes a b`: the text says that right `a` prevails over right `b`. -/
def precedes : Right → Right → Bool
  | .childProtection, .life => false             -- XVI(1): "except the right to life"
  | .childProtection, .childProtection => false
  | .childProtection, _ => true                  -- XVI(1): "precedes every other fundamental right"
  | .privacyAndHome, .expression | .privacyAndHome, .assembly => true   -- VI(1)
  | .dignity, .expression => true                -- IX(4)
  | .communityDignity, .expression => true       -- IX(5)
  | .localIdentity, .residence => true           -- XXVII(1)
  | _, _ => false

/-- A level for each right, used only to show that the priorities never run in a circle. -/
def level : Right → Nat
  | .childProtection => 2
  | .expression | .assembly | .residence => 0
  | _ => 1

/-- **The stated priorities are coherent**: every priority goes from a higher level to a lower
one, so no chain of priorities leads back to where it started. -/
theorem priorities_acyclic (a b : Right) (h : precedes a b = true) : level b < level a := by
  cases a <;> cases b <;> simp_all [precedes, level]

theorem no_priority_cycle_of_two (a b : Right) (h : precedes a b = true) :
    precedes b a = false := by
  cases a <;> cases b <;> simp_all [precedes]

theorem priorities_transitive (a b c : Right) (h1 : precedes a b = true)
    (h2 : precedes b c = true) : precedes a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [precedes]

/-- Nothing precedes the child's right to protection, and it precedes everything but life. -/
theorem child_protection_is_top (r : Right) :
    precedes r .childProtection = false ∧
    (r ≠ .life → r ≠ .childProtection → precedes .childProtection r = true) := by
  cases r <;> simp [precedes]

/-- **Tension 1.** Read literally, Art. XVI(1) ranks the child's right to protection above human
dignity, which Art. II calls inviolable and Art. 52(2) refuses to suspend even in war. -/
theorem child_protection_outranks_dignity :
    precedes .childProtection .dignity = true ∧ suspendable .dignity = false := by decide

/-- **Tension 2.** The right the text ranks above almost all others is not among those protected
in a special legal order: it can be suspended, while lower-ranked rights (the ban on torture, the
criminal-process core) cannot. Rank and protection from suspension are two unrelated scales. -/
theorem top_ranked_right_is_suspendable :
    suspendable .childProtection = true ∧
    precedes .childProtection .noTorture = true ∧ suspendable .noTorture = false := by decide

/-- The right to life and the child's right are the only pair involving the top right that the
text leaves unranked. -/
theorem life_and_child_protection_unranked :
    precedes .life .childProtection = false ∧ precedes .childProtection .life = false := by decide

/-- Art. XIV(3) (no expulsion to torture or death) is not on the non-suspendable list, although
the torture ban itself (Art. III) is. -/
theorem non_refoulement_suspendable :
    suspendable .nonRefoulement = true ∧ suspendable .noTorture = false := by decide

/-! ## Using a priority under an interpretation -/

/-- An interpretation respects the stated priorities if a measure that protects a higher-ranked
right always counts as pursuing a legitimate aim against a lower-ranked one. The remaining parts
of the I(3) test (necessity, proportionality, essential content) stay open. -/
structure PriorityRespecting (I : Interpretation) where
  protects : I.Measure → Right → Prop
  legitimateAim : I.Measure → Right → Prop
  respects : ∀ m a b, protects m a → I.restricts m b → precedes a b = true → legitimateAim m b

/-- Under every priority-respecting interpretation, a measure protecting children has a
legitimate aim against freedom of expression. Whether it is also necessary and proportionate is
not settled by the text. -/
theorem child_protection_is_a_legitimate_aim (I : Interpretation) (P : PriorityRespecting I)
    (m : I.Measure) (h1 : P.protects m .childProtection) (h2 : I.restricts m .expression) :
    P.legitimateAim m .expression :=
  P.respects m _ _ h1 h2 rfl

end FL.Rights
