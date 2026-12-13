import Kpz.Profile.ScatterPackets

/-!
# Changing the common scale of a rectangle

Divide all widths and rapidities by a positive factor b and multiply
the observation scale N by b. The integers floor(Nr) are unchanged.
Both quantum and classical Lax factors acquire the same overall
scalar, so the exchange maps and the quantum intertwiners are unchanged.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {N B : ℝ}
  {C : Coherent ι (α → Plane d) (Measure.pi ν)}
  {R : ∀ i, Rectangle ι d N (s i)} {l : RowLabel}

def rescale (hB : 0 < B) (l : RowLabel) : RowLabel :=
  ⟨l.v / B, l.r / B, div_pos l.positive hB⟩

lemma rescale_factor (hB : 0 < B) (l : RowLabel) (P : Matrix d d ℂ) (z : ℂ) :
    (rescale hB l).factor P z = (B : ℂ)⁻¹ • l.factor P ((B : ℂ) * z) := by
  have hb := Complex.ofReal_ne_zero.mpr hB.ne'
  have he : z - (rescale hB l).upper = (B : ℂ)⁻¹ * ((B : ℂ) * z - l.upper) := by
    simp only [rescale, RowLabel.upper, Complex.ofReal_div]
    field_simp
  rw [RowLabel.factor, RowLabel.factor, he, RowLabel.root_gap, RowLabel.root_gap,
    smul_add, smul_smul, smul_smul]
  simp only [rescale, Complex.ofReal_div]
  module

lemma rescale_product (hB : 0 < B) (s : α → RowLabel) (L : List α)
    (P : α → Plane d) (z : ℂ) :
    product (rescale hB ∘ s) L P z =
      ((B : ℂ)⁻¹ ^ L.length) • product s L P ((B : ℂ) * z) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [product_cons, product_cons, Function.comp_apply, rescale_factor, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ']

lemma Reorders.rescale_all {L M : List α} {T : (α → Plane d) → α → Plane d}
    (h : Reorders s L M T) (hB : 0 < B) : Reorders (rescale hB ∘ s) L M T := by
  refine ⟨h.perm, h.fixed, fun p z => ?_⟩
  rw [rescale_product, rescale_product, h.factors, h.perm.length_eq]

lemma rounded_rescale (hB : 0 < B) (N : ℝ) (l : RowLabel) :
    rounded (N * B) (rescale hB l) = rounded N l / B := by
  simp only [rounded, rescale]
  rw [mul_assoc, mul_div_cancel₀ _ hB.ne']
  ring

lemma spinMean_rescale (B : ℝ) (t a : ℝ) (P : Plane d) :
    spinMean (t / B) (a / B) P = (B : ℂ)⁻¹ • spinMean t a P := by
  simp only [spinMean, spin, Complex.ofReal_div, Complex.ofReal_ofNat]
  module

namespace Rectangle

variable (A : Rectangle ι d N l)

def rescaled (hB : 0 < B) : Rectangle ι d (N * B) (rescale hB l) where
  height := A.height
  height_le := A.height_le
  Z := (B : ℂ)⁻¹ • A.Z
  quadratic := by
    constructor
    · intro i j
      simp only [Matrix.smul_apply, conjTranspose_smul, A.quadratic.herm, Complex.star_def,
        map_inv₀, Complex.conj_ofReal]
    rw [rounded_rescale, Matrix.smul_mul, Matrix.mul_smul, A.quadratic.square,
      smul_smul, smul_smul]
    congr 1
    push_cast
    ring

lemma factor_rescaled (hB : 0 < B) (z : ℂ) :
    (A.rescaled hB).factor z = (B : ℂ)⁻¹ • A.factor ((B : ℂ) * z) := by
  have hb := Complex.ofReal_ne_zero.mpr hB.ne'
  have he : z + ((rescale hB l).v : ℂ) = (B : ℂ)⁻¹ * ((B : ℂ) * z + (l.v : ℂ)) := by
    simp only [rescale, Complex.ofReal_div]
    field_simp
  rw [factor, factor, he]
  simp only [rescaled, smul_add, smul_smul]
  rw [mul_comm Complex.I]

lemma moment_rescaled (hB : 0 < B) (p : α → Plane d) (P : Plane d)
    (h : A.moment C p P) : (A.rescaled hB).moment C p P := by
  unfold moment
  rw [rounded_rescale, show (((A.rescaled hB).height : ℝ) / (N * B)) =
    ((A.height : ℝ) / N) / B by simp only [rescaled]; ring,
    spinMean_rescale, ← show C.expectation A.Z p = _ from h]
  ext i j : 1
  simp only [Coherent.expectation, Matrix.of_apply, rescaled, Matrix.smul_apply,
    Matrix.mul_smul, trace_smul]

end Rectangle

lemma Moments.rescaled (h : Moments C R) (hB : 0 < B) :
    Moments (s := rescale hB ∘ s) C (fun i => (R i).rescaled hB) := by
  intro i
  filter_upwards [h i] with p hp
  exact (R i).moment_rescaled hB p (p i) hp

lemma QuantumExchange.rescaled {i j : α} {U : Matrix ι ι ℂ}
    (h : QuantumExchange R i j U) (hB : 0 < B) :
    QuantumExchange (s := rescale hB ∘ s) (fun k => (R k).rescaled hB) i j U := by
  have he (z : ℂ) : Intertwines U (((R i).rescaled hB).factor z * ((R j).rescaled hB).factor z)
      (((R j).rescaled hB).factor z * ((R i).rescaled hB).factor z) := by
    simp only [Rectangle.factor_rescaled, Matrix.smul_mul, Matrix.mul_smul]
    exact ((h.exchange.all _).smul _).smul _
  exact ⟨⟨he 0, he 1⟩, fun k hi hj => (h.spectator k hi hj).smul _⟩

end Kpz.Profile.Scatter
