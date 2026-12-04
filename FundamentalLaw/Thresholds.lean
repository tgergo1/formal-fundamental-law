import FundamentalLaw.Basic

/-!
# Properties of the voting thresholds

Findings proved here:

* The majorities form a hierarchy: two-thirds of all ⇒ two-thirds of those present ⇒ simple,
  and two-thirds of all ⇒ absolute ⇒ simple.
* Two-thirds of those present does **not** imply an absolute majority: a cardinal law
  (Art. T(4)) can pass with fewer votes than it takes to elect a Prime Minister (Art. 16(4)).
* Because of the quorum rule (Art. 5(5)), "two-thirds of those present" can be met by just over
  one third of all MPs. In a 199-seat Parliament, 67 votes suffice for a cardinal law, a
  standing-orders change, or authorising an extension of a state of danger, and this bound is tight.
* Amending the Fundamental Law needs at least 133 of 199 MPs (Art. S(2)), whoever is present.
-/

namespace FL

@[simp] theorem passes_simple (v : Vote) :
    Majority.simple.passes v = true ↔ v.seats < 2 * v.present ∧ v.present < 2 * v.yes := by
  simp [Majority.passes, quorate]

@[simp] theorem passes_absolute (v : Vote) :
    Majority.absolute.passes v = true ↔ v.seats < 2 * v.present ∧ v.seats < 2 * v.yes := by
  simp [Majority.passes, quorate]

@[simp] theorem passes_twoThirdsPresent (v : Vote) :
    Majority.twoThirdsPresent.passes v = true ↔
      v.seats < 2 * v.present ∧ 2 * v.present ≤ 3 * v.yes := by
  simp [Majority.passes, quorate]

@[simp] theorem passes_twoThirdsAll (v : Vote) :
    Majority.twoThirdsAll.passes v = true ↔
      v.seats < 2 * v.present ∧ 2 * v.seats ≤ 3 * v.yes := by
  simp [Majority.passes, quorate]

/-! ## The hierarchy -/

theorem twoThirdsAll_imp_twoThirdsPresent {v : Vote} (hv : v.WF)
    (h : Majority.twoThirdsAll.passes v = true) : Majority.twoThirdsPresent.passes v = true := by
  simp only [passes_twoThirdsAll, passes_twoThirdsPresent] at *
  have := hv.2; omega

theorem twoThirdsPresent_imp_simple {v : Vote}
    (h : Majority.twoThirdsPresent.passes v = true) : Majority.simple.passes v = true := by
  simp only [passes_twoThirdsPresent, passes_simple] at *
  omega

theorem twoThirdsAll_imp_absolute {v : Vote} (hv : v.WF)
    (h : Majority.twoThirdsAll.passes v = true) : Majority.absolute.passes v = true := by
  simp only [passes_twoThirdsAll, passes_absolute] at *
  have := hv.2; omega

theorem absolute_imp_simple {v : Vote} (hv : v.WF)
    (h : Majority.absolute.passes v = true) : Majority.simple.passes v = true := by
  simp only [passes_absolute, passes_simple] at *
  have := hv.2; omega

/-- **Finding.** A cardinal law can pass in a vote that would not be enough to elect a
Prime Minister: 67 yes votes out of 100 present in a 199-seat Parliament. -/
theorem cardinal_without_absolute_majority :
    Decision.cardinalLaw.passes ⟨199, 100, 67⟩ = true ∧
    Decision.electPrimeMinister.passes ⟨199, 100, 67⟩ = false := by decide

/-! ## Minimal winning coalitions -/

/-- Any vote meeting "two-thirds of those present" has **more than a third of all MPs** voting yes. -/
theorem twoThirdsPresent_needs_third {v : Vote}
    (h : Majority.twoThirdsPresent.passes v = true) : v.seats < 3 * v.yes := by
  simp only [passes_twoThirdsPresent] at h; omega

/-- ... and that bound is tight: for any Parliament size, one more than a third of the seats
(up to rounding) can be enough, if just over half the MPs turn up. -/
theorem twoThirdsPresent_third_tight (n : Nat) (hn : 0 < n) :
    ∃ v : Vote, v.seats = n ∧ v.WF ∧ Majority.twoThirdsPresent.passes v = true ∧
      v.yes ≤ n / 3 + 2 := by
  refine ⟨⟨n, n / 2 + 1, (2 * (n / 2 + 1) + 2) / 3⟩, rfl, ?_, ?_, ?_⟩
  · constructor <;> simp <;> omega
  · simp only [passes_twoThirdsPresent]; omega
  · simp; omega

/-- In the 199-seat Parliament the minimum for a cardinal law is exactly 67 votes. -/
theorem cardinal_min_199 :
    (∀ v : Vote, v.seats = 199 → Decision.cardinalLaw.passes v = true → 67 ≤ v.yes) ∧
    Decision.cardinalLaw.passes ⟨199, 100, 67⟩ = true := by
  refine ⟨fun v hs h => ?_, by decide⟩
  have := twoThirdsPresent_needs_third h
  omega

/-- Amending the Fundamental Law always takes at least two-thirds of all seats:
133 of 199, regardless of how many MPs are present. -/
theorem amendment_min_199 :
    (∀ v : Vote, v.seats = 199 → Decision.amendFundamentalLaw.passes v = true → 133 ≤ v.yes) ∧
    Decision.amendFundamentalLaw.passes ⟨199, 133, 133⟩ = true := by
  refine ⟨fun v hs h => ?_, by decide⟩
  simp only [Decision.passes, Decision.requires, passes_twoThirdsAll] at h
  omega

/-- The same 67-vote bound applies to authorising extensions of a state of danger (Art. 51(4))
and to the standing orders (Art. 5(7)). -/
theorem danger_extension_67 :
    Decision.authoriseDangerExtension.passes ⟨199, 100, 67⟩ = true ∧
    Decision.standingOrders.passes ⟨199, 100, 67⟩ = true := by decide

/-- A self-dissolution of Parliament (Art. 3(2)) needs no special majority: 51 of 100 present. -/
theorem self_dissolution_51 : Decision.selfDissolution.passes ⟨199, 100, 51⟩ = true := by decide

/-! ## Blocking minorities -/

/-- A bloc of `o` MPs that turns up and votes no blocks every two-thirds-of-all decision iff it
holds more than a third of the seats. -/
theorem blocks_twoThirdsAll_iff (n o : Nat) (hn : 0 < n) (ho : o ≤ n) :
    (∀ v : Vote, v.seats = n → v.WF → v.yes + o ≤ v.present →
      Majority.twoThirdsAll.passes v = false) ↔ n < 3 * o := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hc
    have := h ⟨n, n, n - o⟩ rfl (by constructor <;> simp <;> omega) (by simp; omega)
    simp [Majority.passes, quorate] at this; omega
  · intro hn v hs hv hy
    cases hp : Majority.twoThirdsAll.passes v
    · rfl
    · simp only [passes_twoThirdsAll] at hp; have := hv.2; omega

/-- A present, no-voting bloc of more than a third also blocks two-thirds-of-present decisions,
but staying away does **not**: with the bloc absent, the rest can pass a cardinal law alone as
long as they make the quorum. -/
theorem absent_bloc_cannot_block_cardinal :
    -- 67 opposition MPs (just over a third of 199) stay home; the other 132 pass it:
    Decision.cardinalLaw.passes ⟨199, 132, 132⟩ = true ∧
    -- the same 67 present and voting no would block it:
    Decision.cardinalLaw.passes ⟨199, 199, 132⟩ = false := by decide

/-! ## What each bloc size can do (199 seats) -/

/-- **133 seats do everything.** A bloc of two-thirds of all MPs passes every modelled decision
on its own. -/
theorem tier_133 (d : Decision) : d.passes ⟨199, 133, 133⟩ = true := by
  cases d <;> decide

/-- **100 seats do everything except the two-thirds-of-all decisions, if the others stay away.**
With the other 99 MPs absent, a bare majority has the quorum and is "two-thirds of those
present": it can pass cardinal laws, rewrite the standing orders, find that an MP has lost their
mandate, find the President incapable and authorise an extended state of danger. -/
theorem tier_100_boycott (d : Decision) (h : d.requires ≠ .twoThirdsAll) :
    d.passes ⟨199, 100, 100⟩ = true := by
  cases d <;> first | decide | exact absurd rfl h

/-- With everyone present and the others voting no, the same 100 only pass simple- and
absolute-majority decisions. -/
theorem tier_100_full_house (d : Decision) :
    d.passes ⟨199, 199, 100⟩ = true ↔ (d.requires = .simple ∨ d.requires = .absolute) := by
  cases d <;> decide

/-- No bloc under 133 can pass a two-thirds-of-all decision, whoever is present. -/
theorem below_133 (d : Decision) (h : d.requires = .twoThirdsAll) (v : Vote)
    (hs : v.seats = 199) (hy : v.yes ≤ 132) : d.passes v = false := by
  cases hp : d.passes v
  · rfl
  · simp only [Decision.passes, h, passes_twoThirdsAll] at hp; omega

/-- A bloc can deny Parliament its quorum (Art. 5(5)) only if it holds at least half the seats. -/
theorem quorum_denial (n o : Nat) (ho : o ≤ n) :
    quorate ⟨n, n - o, 0⟩ = false ↔ n ≤ 2 * o := by
  simp [quorate]; omega

/-- Minority rights that depend on a share of all MPs: a fifth (40 of 199) can nominate a
presidential candidate (11(2)), table a no-confidence motion (21(1)) or propose the President's
removal (13(2)); a quarter (50) can petition the Constitutional Court (24(2)e, 24(5)b); more than
a third (67) can block a two-thirds-of-all decision by voting no. -/
theorem minority_rights_199 :
    (199 ≤ 5 * 40 ∧ ¬ 199 ≤ 5 * 39) ∧ (199 ≤ 4 * 50 ∧ ¬ 199 ≤ 4 * 49) ∧
    (199 < 3 * 67 ∧ ¬ 199 < 3 * 66) := by decide

/-! ## Non-triviality (a sanity check on the encoding) -/

/-- Every threshold is satisfiable and every threshold can fail, in a 199-seat Parliament. -/
theorem thresholds_nontrivial (d : Decision) :
    d.passes ⟨199, 199, 199⟩ = true ∧ d.passes ⟨199, 199, 0⟩ = false ∧
    d.passes ⟨199, 99, 99⟩ = false := by
  cases d <;> decide

end FL
