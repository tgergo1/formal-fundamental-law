import FundamentalLaw.Amendment
import FundamentalLaw.Duties

/-!
# Gödel's loophole, and what Gödel's theorems do and do not say here

**The story.** At his citizenship hearing in December 1947 Kurt Gödel began to explain that the
Constitution of the United States allowed a lawful route to dictatorship. The judge cut him
short, and Gödel never wrote the argument down; it is known only from Oskar Morgenstern's
recollection. The usual reconstruction (F. E. Guerra-Pujol, *Gödel's Loophole*, 2013) is that
the amendment article can be used to amend itself. Alf Ross raised the same puzzle for the
Danish constitution in 1969.

**What this file does.**

1. It tests the loophole against the Hungarian text, as a question about safeguards: which
   combinations of a *limit*, a *forum* and a *lock* close it, and which of them the text has.
   `FL.Amendment.path_to_single_actor` already showed that a route exists. That theorem is true
   almost by construction, because the model lets an amendment replace anything. The
   classification below is the result that carries information.
2. It proves two general results that use the same kind of argument as Gödel's proofs: a
   regress (every enforcement scheme has a last line that nothing enforces) and the diagonal
   argument (no text states every test of its own clauses).
3. It does **not** apply the incompleteness theorems to the Fundamental Law, because they do not
   apply. They concern formal theories that can express the arithmetic of addition and
   multiplication. This model is a finite transition system with some linear arithmetic, and
   its questions are decided by computation (`captureDecidable`). `docs/REEVALUATION.md` gives
   the full account.
-/

namespace FL.Goedel

open FL

/-! ## 1. The loophole as a question about safeguards -/

/-- The part of a constitution that matters for the loophole. "Protected content" stands for
whatever the loophole is about: exclusive power for one actor, the end of elections, an
amendment rule in the hands of one person. -/
structure State where
  /-- the protected content has been enacted -/
  captured : Bool
  /-- **limit**: a clause forbids enacting protected content, also by amendment -/
  limit : Bool
  /-- **forum**: some body may refuse effect to an amendment because of what it says -/
  forum : Bool
  /-- **lock**: the limit, the forum and the lock itself may not be removed by amendment -/
  lock : Bool
deriving Repr, DecidableEq

/-- Is the amendment that turns `s` into `t` against the rules in force in `s`? -/
def unlawful (s t : State) : Bool :=
  (s.limit && !s.captured && t.captured) ||
  (s.lock && ((s.limit && !t.limit) || (s.forum && !t.forum) || !t.lock))

/-- An amendment adopted with the required majority takes effect unless a forum exists and the
amendment is unlawful. Without a forum an unlawful amendment is in force like any other. -/
def takesEffect (s t : State) : Bool := !(s.forum && unlawful s t)

def lawfulStep (s t : State) : Bool := !unlawful s t

/-- A sequence of amendments, each allowed by `step` under the rules in force when it is
adopted. -/
inductive Reach (step : State → State → Bool) : State → State → Prop
  | refl (s : State) : Reach step s s
  | step {s t u : State} : step s t = true → Reach step t u → Reach step s u

/-- All three safeguards are present. -/
def closed (s : State) : Bool := s.limit && s.forum && s.lock

theorem closed_is_kept (s t : State) (hs : closed s = true) (hc : s.captured = false)
    (h : takesEffect s t = true) : closed t = true ∧ t.captured = false := by
  rcases s with ⟨sc, sl, sf, sk⟩
  rcases t with ⟨tc, tl, tf, tk⟩
  cases sc <;> cases sl <;> cases sf <;> cases sk <;> cases tc <;> cases tl <;> cases tf <;>
    cases tk <;> simp_all [closed, takesEffect, unlawful]

/-- With a limit, a forum and a lock, no sequence of amendments of any length enacts the
protected content. -/
theorem closed_never_captured {s t : State} (h : Reach takesEffect s t)
    (hs : closed s = true) (hc : s.captured = false) : t.captured = false := by
  induction h with
  | refl s => exact hc
  | step hst _ ih =>
      have k := closed_is_kept _ _ hs hc hst
      exact ih k.1 k.2

/-- Enacting the protected content and changing nothing else. -/
def capture (s : State) : State := { s with captured := true }

/-- Without a limit, or without a forum, one amendment is enough. -/
theorem one_step (s : State) (h : s.limit = false ∨ s.forum = false) :
    takesEffect s (capture s) = true := by
  rcases s with ⟨sc, sl, sf, sk⟩
  cases sc <;> cases sl <;> cases sf <;> cases sk <;> simp_all [takesEffect, unlawful, capture]

/-- With a limit and a forum, one amendment is never enough. -/
theorem not_in_one_step (s t : State) (hl : s.limit = true) (hf : s.forum = true)
    (hc : s.captured = false) (h : takesEffect s t = true) : t.captured = false := by
  rcases s with ⟨sc, sl, sf, sk⟩
  rcases t with ⟨tc, tl, tf, tk⟩
  cases tc <;> simp_all [takesEffect, unlawful]

/-- **A limit that does not protect itself costs one extra amendment.** First repeal the limit,
which nothing forbids; then enact what it forbade. -/
theorem two_steps (s : State) (hk : s.lock = false) (hc : s.captured = false) :
    Reach takesEffect s ⟨true, false, s.forum, false⟩ := by
  refine .step (t := ⟨false, false, s.forum, false⟩) ?_ (.step (t := ⟨true, false, s.forum, false⟩) ?_
    (.refl _))
  · rcases s with ⟨sc, sl, sf, sk⟩
    cases sl <;> cases sf <;> simp_all [takesEffect, unlawful]
  · cases hf : s.forum <;> simp [takesEffect, unlawful]

/-- **Classification.** The protected content can be enacted by some sequence of amendments
exactly when one of the three safeguards is missing. -/
theorem capture_reachable_iff (s : State) (hc : s.captured = false) :
    (∃ t, Reach takesEffect s t ∧ t.captured = true) ↔ closed s = false := by
  constructor
  · intro ⟨t, hr, ht⟩
    cases hcl : closed s
    · rfl
    · have := closed_never_captured hr hcl hc
      simp_all
  · intro hcl
    cases hk : s.lock
    · exact ⟨_, two_steps s hk hc, rfl⟩
    · have h : s.limit = false ∨ s.forum = false := by
        cases hl : s.limit <;> cases hf : s.forum <;> simp_all [closed]
      exact ⟨capture s, .step (one_step s h) (.refl _), rfl⟩

theorem locked_limit_is_kept (s t : State) (hs : (s.limit && s.lock) = true)
    (hc : s.captured = false) (h : lawfulStep s t = true) :
    (t.limit && t.lock) = true ∧ t.captured = false := by
  rcases s with ⟨sc, sl, sf, sk⟩
  rcases t with ⟨tc, tl, tf, tk⟩
  cases sc <;> cases sl <;> cases sf <;> cases sk <;> cases tc <;> cases tl <;> cases tf <;>
    cases tk <;> simp_all [lawfulStep, unlawful]

theorem locked_limit_never_lawfully_captured {s t : State} (h : Reach lawfulStep s t)
    (hs : (s.limit && s.lock) = true) (hc : s.captured = false) : t.captured = false := by
  induction h with
  | refl s => exact hc
  | step hst _ ih =>
      have k := locked_limit_is_kept _ _ hs hc hst
      exact ih k.1 k.2

/-- The same question for amendments that are *lawful*, whether or not anyone could stop an
unlawful one: the protected content is lawfully reachable exactly when the limit is missing or
does not protect itself. -/
theorem lawful_capture_iff (s : State) (hc : s.captured = false) :
    (∃ t, Reach lawfulStep s t ∧ t.captured = true) ↔ (s.limit && s.lock) = false := by
  constructor
  · intro ⟨t, hr, ht⟩
    cases hcl : (s.limit && s.lock)
    · rfl
    · have := locked_limit_never_lawfully_captured hr hcl hc
      simp_all
  · intro h
    cases hl : s.limit
    · refine ⟨capture s, .step ?_ (.refl _), rfl⟩
      rcases s with ⟨sc, sl, sf, sk⟩
      cases sc <;> cases sf <;> cases sk <;> simp_all [lawfulStep, unlawful, capture]
    · have hk : s.lock = false := by simp_all
      refine ⟨⟨true, false, s.forum, false⟩,
        .step (t := ⟨false, false, s.forum, false⟩) ?_ (.step ?_ (.refl _)), rfl⟩
      · rcases s with ⟨sc, sl, sf, sk⟩
        cases sf <;> simp_all [lawfulStep, unlawful]
      · cases hf : s.forum <;> simp [lawfulStep, unlawful]

/-- The number of amendments needed, or `none` when no number is enough. -/
def stepsToCapture (s : State) : Option Nat :=
  if closed s then none else if s.limit && s.forum then some 2 else some 1

/-- The eight designs, from no safeguard to all three, with the number of amendments each one
leaves between the majority of Art. S(2) and the protected content. Only the last is closed. -/
theorem designs :
    ([(false, false, false), (true, false, false), (false, true, false), (false, false, true),
      (true, true, false), (true, false, true), (false, true, true), (true, true, true)].map
        fun (l, f, k) => stepsToCapture ⟨false, l, f, k⟩) =
    [some 1, some 1, some 1, some 1, some 2, some 1, some 1, none] := by decide

/-! ### The Hungarian text -/

/-- Art. C(2): "Senkinek a tevékenysége nem irányulhat a hatalom … kizárólagos birtoklására."
Does this bind the amending power, or only political conduct? The text does not say. -/
inductive C2Reading
  | bindsAmendments
  | conductOnly
deriving Repr, DecidableEq

/-- The Fundamental Law as a design.

* limit: only Art. C(2), if it is read as binding amendments. No provision is declared
  unamendable. (Art. E(2) calls a right of disposal "elidegeníthetetlen", but as a limit on
  the powers shared with the European Union, not on Art. S.)
* forum: none. Art. 24(5) confines the Constitutional Court to "eljárási követelmények".
* lock: none. Art. S, Art. C(2) and Art. 24(5) can each be amended like any other provision. -/
def hungary (r : C2Reading) : State := ⟨false, r == .bindsAmendments, false, false⟩

/-- **On either reading one amendment is enough**, adopted by two-thirds of all MPs. -/
theorem hungary_one_step (r : C2Reading) :
    takesEffect (hungary r) (capture (hungary r)) = true ∧
    stepsToCapture (hungary r) = some 1 ∧
    Decision.amendFundamentalLaw.passes ⟨199, 199, 133⟩ = true ∧
    Decision.amendFundamentalLaw.passes ⟨199, 199, 132⟩ = false := by
  cases r <;> decide

/-- **Lawful, or unlawful with nobody to say so.** The one amendment is lawful exactly when
Art. C(2) does not bind amendments. If it does, the amendment is unlawful and still takes
effect, because no forum may look at its content. -/
theorem hungary_lawful_iff (r : C2Reading) :
    lawfulStep (hungary r) (capture (hungary r)) = true ↔ r = .conductOnly := by
  cases r <;> decide

/-- **And a lawful route exists on either reading.** If Art. C(2) binds amendments, two lawful
amendments do what one unlawful amendment does: repeal C(2), then enact what it forbade. -/
theorem hungary_lawful_route (r : C2Reading) :
    ∃ t, Reach lawfulStep (hungary r) t ∧ t.captured = true :=
  (lawful_capture_iff (hungary r) (by cases r <;> rfl)).mpr (by cases r <;> decide)

/-- How many of the three safeguards would have to be added to close the loophole. -/
def missing (s : State) : Nat :=
  (if s.limit then 0 else 1) + (if s.forum then 0 else 1) + (if s.lock then 0 else 1)

/-- No single addition closes it: the text lacks at least two of the three. -/
theorem hungary_missing : missing (hungary .bindsAmendments) = 2 ∧ missing (hungary .conductOnly) = 3 := by
  decide

/-- Adding only a forum (substantive review by the Court) and a limit, without a lock, buys one
amendment: the first amendment repeals the review. -/
theorem review_without_lock_buys_one_step :
    stepsToCapture ⟨false, true, true, false⟩ = some 2 := by decide

/-- **The guardian is chosen by the majority it would guard against.** A forum would be the
Constitutional Court, whose members are elected by two-thirds of all MPs (24(8)): the same
majority that amends (S(2)). -/
theorem guardian_elected_by_the_amending_majority :
    Decision.electConstitutionalJudge.requires = Decision.amendFundamentalLaw.requires := by decide

/-! ## 2. These questions are decidable

Gödel's first theorem is about theories in which some true statements cannot be proved. Nothing
of the kind happens in this model: whether a design can be captured is settled by a finite
check. -/

/-- A decision procedure for "can the protected content be enacted from `s`?". -/
def captureDecidable (s : State) (hc : s.captured = false) :
    Decidable (∃ t, Reach takesEffect s t ∧ t.captured = true) :=
  decidable_of_iff _ (capture_reachable_iff s hc).symm

/-! ## 3. A regress: every enforcement scheme has a last line

This is the structure of Gödel's second theorem turned into a fact about rules. A theory
cannot prove its own consistency; adding that as an axiom gives a new theory with the same
problem. In the same way a duty can be backed by a further duty, and that one by another, but
not for ever. -/

/-- If every duty were backed by a further duty, the backing would run in a circle or never
end. So in any scheme whose backing relation is well-founded, some duty is backed by nothing.
`backedBy d = some e` means: if `d` is not performed, `e` becomes due. -/
theorem enforcement_has_a_last_line {D : Type} (backedBy : D → Option D)
    (wf : WellFounded fun e d => backedBy d = some e) (d : D) : ∃ e, backedBy e = none :=
  wf.induction (C := fun _ => ∃ e, backedBy e = none) d fun x ih => by
    cases h : backedBy x with
    | none => exact ⟨x, h⟩
    | some y => exact ih y h

/-- In the text, no missed deadline makes a further *duty* fall due. Where the text answers at
all, it lets the effect lapse, names a stand-in, or hands someone a power to be used or not. So
each of the twenty chains has length one, and `FL.Duties.deadlines_without_consequence` counts
the last lines. Some last line is unavoidable; which duties are left there is a choice. -/
theorem every_deadline_is_a_last_line :
    Duties.Duty.all.all (fun d =>
      Duties.ifMissed d == .nothing || Duties.ifMissed d == .lapsesAutomatically ||
      Duties.ifMissed d == .textProvidesAnswer) = true := by decide

/-! ## 4. The diagonal argument

The engine of Gödel's proof, in its barest form (Cantor's). Read each clause of a text as a
test that accepts or rejects clauses of the same text. Then one test is stated by no clause:
"accept exactly the clauses that do not accept themselves".

This holds for every text and is not a defect of this one. What it says about law is modest:
the test of which clauses are valid cannot be supplied in full by the clauses themselves.
Jurists know this as the problem of the basic norm or the rule of recognition. It is an
analogy with incompleteness, not an instance of it. -/

theorem some_test_is_stated_by_no_clause {Clause : Type} (accepts : Clause → Clause → Bool) :
    ∃ test : Clause → Bool, ∀ c, accepts c ≠ test :=
  ⟨fun c => !accepts c c, fun c h => by
    have := congrFun h c
    cases hc : accepts c c <;> simp [hc] at this⟩

end FL.Goedel
