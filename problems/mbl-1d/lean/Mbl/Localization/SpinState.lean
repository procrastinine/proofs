module

public import Mbl.Localization.Eigenstate
public import Mbl.Localization.GenericSpin
public import Mbl.Localization.SharpSpin

/-!
# One spin string for each eigenstate

When the spectrum is simple the localized mode labels can be read
in every normalized eigenstate. One label works simultaneously at
all sites. Its measurement error at a protected site is quadratic
in the operator distance between the physical and conserved spins.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open scoped ENNReal Matrix.Norms.L2Operator

namespace Spin

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℤ} {H : Matrix I I ℝ}
    {U : Modes H} {hp : Function.Injective p} {W : Operator I}

/-- Error probability of the spin measurement in an arbitrary state. -/
def wrongBit (v : Bits I → ℂ) (i : I) (b : Bool) : ℝ :=
  ∑ y, if y i = b then 0 else Complex.normSq (v y)

/-- Accurate readout in a vector, including the expectation of the physical spin. -/
def Readout (v : Bits I → ℂ) (c : Bits I) (i : I) (q : ℝ) : Prop :=
  wrongBit v i (c i) ≤ signError q ^ 2 / 4 ∧
    1 - spin i c * (elem v (siteZ i) v).re ≤ signError q ^ 2 / 2

/-- A simultaneous physical label for an arbitrary normalized eigenstate.
Its entries give the exact conserved spins everywhere, with estimates for
measurements of the physical spins at each protected site. -/
structure Labeled (hp : Function.Injective p) (U : Modes H)
    (v : State (exchange H)) (c : Bits I) : Prop where
  energy : v.energy = Spin.energy (fun i => U.energy (U.assignment i)) c
  sign : ∀ i, dressedSpin hp U i *ᵥ v.vec = (spin i c : ℂ) • v.vec
  readout : ∀ i q, Protected hp U i q → Readout v.vec c i q

/-- Every eigenstate has a unique localized occupation string, with no
restriction on particle number, and without fixing its phase. -/
theorem Marked.labeled (h : Marked (exchange H)) (hw : Diagonalizes hp U W)
    (v : State (exchange H)) : ∃! c, Labeled hp U v c := by
  have hi := (h W _ hw.unitary hw.levels).1
  obtain ⟨c, hc, _⟩ := Generic.exists_label hw.unitary hw.levels hi v
  refine ⟨c, ⟨hc.energy, fun i => hc.action hw.unitary (hw.sign i), ?_⟩,
    fun d hd => hi (hd.energy.symm.trans hc.energy)⟩
  intro i q hq
  have he := hq.readout W hw c
  rw [Readout, hc.expectation]
  exact ⟨by simpa only [wrongBit, wrongSpin, hc.mass] using he.1, he.2⟩

variable {v : State (exchange H)} {c : Bits I}

/-- The assigned labels determine the original ordered occupations. -/
theorem Labeled.filled (h : Labeled hp U v c) :
    ((fermions hp).rotate U).Filled (c ∘ U.assignment.symm) v.vec := by
  refine ⟨v.unit, fun a => ?_⟩
  let i := U.assignment.symm a
  have he : charge (((fermions hp).rotate U).c a) *ᵥ v.vec =
      (spin i c : ℂ) • v.vec := by
    simpa only [dressedSpin, CAR.integral, CAR.localized, i, Equiv.apply_symm_apply]
      using h.sign i
  rw [charge, sub_mulVec, add_mulVec, one_mulVec] at he
  change _ = if c i then v.vec else 0
  funext j
  have hj := congrFun he j
  cases hb : c i <;>
    simp only [spin, hb, Bool.false_eq_true, ite_false, ite_true,
      Complex.ofReal_neg, Complex.ofReal_one, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢ <;>
    linear_combination (1/2 : ℂ) * hj

end Spin

end Mbl.Localization
