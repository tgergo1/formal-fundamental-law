import FundamentalLaw.Thresholds

/-!
# The special legal order (Art. 48–56) and elections

* Art. 48: the special legal orders are the state of war (hadiállapot), the state of emergency
  (szükségállapot) and the state of danger (veszélyhelyzet).
* Art. 49: Parliament may declare a state of war by two-thirds of all MPs, on grounds such as a
  declared war situation **or danger of war**. No time limit is set.
* Art. 50: state of emergency: two-thirds of all MPs, for 30 days; extendable **by 30 days**
  at a time by two-thirds of all MPs, while the grounds persist.
* Art. 51: state of danger: the **Government** declares it, for 30 days; it may extend it on
  Parliament's authorisation, given by two-thirds of the MPs **present**. Unlike Art. 50(3), the
  text sets **no length** for the extension.
* Art. 53(1): in a special legal order the Government may by decree suspend the application of
  statutes and deviate from them: (a) in a state of war or emergency without further
  authorisation; (b) in a state of danger with Parliament's authorisation (two-thirds of those
  present, for a definite time).
* Art. 53(3): Parliament may repeal such a decree; 53(4): the declaring body ends the special legal
  order when its conditions cease; 53(5): the decrees lapse with it.
* Art. 54(1),(3): once the Government has **initiated** the declaration of a state of war or
  emergency, it may issue statute-overriding decrees until Parliament decides, for at most 60 days.
* Art. 55(1): during a state of war or emergency Parliament cannot dissolve itself or be
  dissolved, and **general elections can be neither called nor held**; a new Parliament is
  elected within 90 days after it ends.
* Art. 56: if Parliament is impeded, the **President** may declare a state of war, declare or
  extend a state of emergency, and give the authorisations for a state of danger. The Speaker, the
  President of the Constitutional Court and the Prime Minister **jointly** find that Parliament is
  impeded. Parliament reviews the decision at its first sitting afterwards.

Whether the factual grounds exist (danger of war, an armed conflict in a neighbouring country,
Parliament being unable to meet, ...) is an uninterpreted boolean throughout.
-/

namespace FL.SpecialOrder

open FL

inductive Regime | normal | war | emergency | danger
deriving Repr, DecidableEq

/-- Art. 55(1). -/
def electionsAllowed : Regime → Bool
  | .war | .emergency => false
  | .normal | .danger => true

/-- Art. 55(1): Parliament can neither dissolve itself nor be dissolved. -/
def dissolutionAllowed : Regime → Bool := electionsAllowed

/-- The legal basis offered for a period of special legal order. -/
inductive Basis
  /-- No decision of Parliament or of the President (e.g. the Government acting alone). -/
  | none
  /-- A vote of Parliament. -/
  | parliament (v : Vote)
  /-- Art. 56: a decision of the President, with the findings of the Speaker, the President of the
  Constitutional Court and the Prime Minister on whether Parliament is impeded. -/
  | president (speaker ccPresident primeMinister : Bool)
deriving Repr, DecidableEq

/-- Does the basis amount to the given decision? A presidential decision counts only if all three
officeholders found Parliament impeded (Art. 56(2)). -/
def Basis.gives (d : Decision) : Basis → Bool
  | .none => false
  | .parliament v => d.passes v
  | .president s c p => s && c && p

/-- A stretch of time under one regime. -/
structure Period where
  regime : Regime
  days : Nat
  /-- The factual conditions for the regime hold throughout (Art. 49(1), 50(1), 51(1), 53(4)). -/
  ground : Bool
  basis : Basis
deriving Repr, DecidableEq

/-- Is a period lawful, coming after a period under regime `prev`? -/
def periodLawful (prev : Regime) (p : Period) : Bool :=
  match p.regime with
  | .normal => true
  | .war => p.ground && (prev == .war || p.basis.gives .declareStateOfWar)
  | .emergency => p.ground && decide (p.days ≤ 30) &&
      p.basis.gives (if prev == .emergency then .extendStateOfEmergency
                     else .declareStateOfEmergency)
  | .danger => p.ground &&
      (if prev == .danger then p.basis.gives .authoriseDangerExtension else decide (p.days ≤ 30))

/-- A lawful history. -/
def lawfulFrom : Regime → List Period → Bool
  | _, [] => true
  | prev, p :: rest => periodLawful prev p && lawfulFrom p.regime rest

def noElections (l : List Period) : Bool := l.all (fun p => !electionsAllowed p.regime)
def totalDays (l : List Period) : Nat := (l.map (·.days)).foldr (· + ·) 0
def votesTaken (l : List Period) : Nat :=
  (l.filter (fun p => match p.basis with | .parliament _ => true | _ => false)).length

/-! ## State of war: one vote, no time limit -/

/-- **One vote can suspend elections for as long as the ground is said to persist.** After a single
vote of 133 of 199 MPs declaring a state of war (which can rest on a mere *danger of war*,
Art. 49(1)a), a state of war of any length is lawful, and no general election may be called or held
during it (Art. 55(1)). The only limit is the factual ground, which the text leaves to the
declaring body itself (Art. 53(4)). -/
theorem war_suspends_elections_indefinitely (days : Nat) :
    let h := [Period.mk .war days true (.parliament ⟨199, 133, 133⟩)]
    lawfulFrom .normal h = true ∧ noElections h = true ∧ totalDays h = days ∧
      votesTaken h = 1 := by
  refine ⟨?_, by simp [noElections, electionsAllowed], by simp [totalDays],
    by simp [votesTaken]⟩
  simp [lawfulFrom, periodLawful, Basis.gives]; decide

/-- So Parliament's own term has no upper bound either (Art. 3(1), 55(1)). -/
theorem term_unbounded (bound : Nat) :
    ∃ h, lawfulFrom .normal h = true ∧ noElections h = true ∧ bound < totalDays h :=
  ⟨_, (war_suspends_elections_indefinitely (bound + 1)).1,
    (war_suspends_elections_indefinitely (bound + 1)).2.1, by simp [totalDays]⟩

/-! ## State of emergency: a fresh two-thirds vote every 30 days -/

/-- Every lawful period of a state of emergency lasts at most 30 days and rests on its own
decision; when Parliament takes it, two-thirds of all MPs voted for it. -/
theorem emergency_period_bounded (prev : Regime) (p : Period) (hr : p.regime = .emergency)
    (h : periodLawful prev p = true) :
    p.days ≤ 30 ∧ p.basis ≠ .none ∧
      ∀ v, p.basis = .parliament v → 2 * v.seats ≤ 3 * v.yes := by
  obtain ⟨r, d, g, b⟩ := p
  subst hr
  simp only [periodLawful, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.2, ?_, ?_⟩
  · intro hb; subst hb; simp [Basis.gives] at h
  · intro v hb; subst hb
    have := h.2
    cases hprev : (prev == Regime.emergency) <;>
      simp [hprev, Basis.gives, Decision.passes, Decision.requires] at this <;> omega

/-! ## State of danger: the Government alone, then one cheap authorisation -/

/-- **An open-ended state of danger needs one vote of 67 MPs.** The Government declares it alone
for 30 days. A single authorisation by two-thirds of those present (67 of 199 can suffice) then
covers an extension of any length, because Art. 51(3) sets none. -/
theorem danger_one_authorisation (days : Nat) :
    lawfulFrom .normal
      [⟨.danger, 30, true, .none⟩, ⟨.danger, days, true, .parliament ⟨199, 100, 67⟩⟩] = true := by
  simp [lawfulFrom, periodLawful, Basis.gives]; decide

/-- **Re-declaration.** The authorisation of Art. 51(3)–(4) is needed only to *extend* a state of
danger. Nothing in the text stops the Government from declaring a new one the day after the old
one lapses, as long as a ground exists. A chain of `k` thirty-day states of danger separated by
single normal days is lawful with no vote of Parliament at all. -/
def redeclared : Nat → List Period
  | 0 => []
  | k + 1 => ⟨.danger, 30, true, .none⟩ :: ⟨.normal, 1, true, .none⟩ :: redeclared k

theorem danger_redeclaration (k : Nat) :
    lawfulFrom .normal (redeclared k) = true ∧ votesTaken (redeclared k) = 0 ∧
      totalDays (redeclared k) = 31 * k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp [redeclared, lawfulFrom, periodLawful, h1]
    · simpa [redeclared, votesTaken] using h2
    · simp only [totalDays] at h3
      simp [redeclared, totalDays, h3]; omega

/-- A state of danger never suspends elections. -/
theorem danger_keeps_elections : electionsAllowed .danger = true := rfl

/-- Every special legal order must end when its grounds cease (Art. 53(4)). -/
theorem ground_required (prev : Regime) (p : Period) (h : p.regime ≠ .normal)
    (hg : p.ground = false) : periodLawful prev p = false := by
  obtain ⟨r, d, g, b⟩ := p
  cases r <;> simp_all [periodLawful]

/-! ## Art. 56: the President acting for an impeded Parliament -/

/-- **Four officeholders can do it without Parliament.** If the Speaker, the President of the
Constitutional Court and the Prime Minister agree that Parliament is impeded, the President's
decision declares a state of war, and elections stop, with no vote of Parliament. -/
theorem president_can_declare_war (days : Nat) :
    let h := [Period.mk .war days true (.president true true true)]
    lawfulFrom .normal h = true ∧ noElections h = true ∧ votesTaken h = 0 := by
  refine ⟨by simp [lawfulFrom, periodLawful, Basis.gives],
    by simp [noElections, electionsAllowed], by simp [votesTaken]⟩

/-- Each of the three has a veto over that route (Art. 56(2): "egybehangzóan"). -/
theorem each_of_three_can_stop_it (prev : Regime) (hprev : prev ≠ .war) (days : Nat) (s c p : Bool)
    (h : periodLawful prev ⟨.war, days, true, .president s c p⟩ = true) :
    s = true ∧ c = true ∧ p = true := by
  cases prev <;> simp_all [periodLawful, Basis.gives]

/-- When the presidency is vacant or the President is impeded, the Speaker exercises the
President's powers (Art. 14(1)), so the same person finds Parliament impeded and makes the
decision: **three people suffice** (Speaker, President of the Constitutional Court, Prime
Minister). -/
def personsNeededForArt56 (speakerActsAsPresident : Bool) : Nat :=
  if speakerActsAsPresident then 3 else 4

theorem three_people_when_presidency_vacant : personsNeededForArt56 true = 3 := rfl

/-! ## Decrees that override statutes (Art. 53(1), 54) -/

/-- May a Government decree suspend or deviate from statutes? `authorised`: Parliament's
authorisation under Art. 53(1)b is in force. -/
def decreeOverridesStatute (r : Regime) (authorised : Bool) : Bool :=
  match r with
  | .normal => false        -- Art. 15(4)
  | .war | .emergency => true -- Art. 53(1)a
  | .danger => authorised   -- Art. 53(1)b

/-- Art. 54(1),(3): after the Government *initiates* the declaration of a state of war or
emergency, its decrees may override statutes until Parliament decides, for at most 60 days. -/
def preDeclarationOverride (daysSinceInitiation : Nat) (parliamentDecided : Bool) : Bool :=
  !parliamentDecided && decide (daysSinceInitiation ≤ 60)

/-- **Finding: initiating is enough.** In a state of danger the Government needs Parliament's
authorisation to override statutes. By merely *initiating* the declaration of a state of war or
emergency, it gets that power at once and keeps it for up to 60 days if Parliament does not
decide. Parliament can end it earlier by deciding on the initiative or by repealing the decrees
with a simple majority (Art. 54(3),(6)). -/
theorem initiation_gives_sixty_days :
    decreeOverridesStatute .danger false = false ∧
    (∀ d, d ≤ 60 → preDeclarationOverride d false = true) ∧
    preDeclarationOverride 61 false = false ∧
    (∀ d, preDeclarationOverride d true = false) ∧
    Decision.repealSpecialOrderDecree.requires = .simple := by
  refine ⟨rfl, fun d hd => by simp [preDeclarationOverride, hd], by decide,
    fun d => by simp [preDeclarationOverride], rfl⟩

/-- In a state of war or emergency no authorisation is needed at all (Art. 53(1)a). -/
theorem war_and_emergency_decrees_need_no_vote :
    decreeOverridesStatute .war false = true ∧ decreeOverridesStatute .emergency false = true :=
  ⟨rfl, rfl⟩

/-- Art. 52(1): the application of the Fundamental Law itself cannot be suspended in any regime;
Art. 52(4): the Constitutional Court's operation cannot be restricted. -/
def fundamentalLawSuspendable (_ : Regime) : Bool := false

theorem fundamental_law_always_applies (r : Regime) : fundamentalLawSuspendable r = false := rfl

end FL.SpecialOrder
