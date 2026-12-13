module

public import Quench.Thermal.Envelope

/-!
# Thermal data before taking a spatial continuum limit

The lattice hypotheses concern positive midpoint spectra, the Kubo
formula and the equilibrium pair on sites. The contribution at zero
separation controls the tails in energy. The spatial transfer will be
an additional hypothesis only for the phase criterion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ENNReal

namespace Quench.Thermal

def energyFactor (s : ℝ) (q : Lab) := Real.exp (s*q.2)

def energyWeight (s : ℝ) (q : Lab) := Real.exp (s*|q.2|)

def reflectP (q : Lab) : Lab := (-q.1,q.2)

def reflectE (q : Lab) : Lab := (q.1,-q.2)

def Reflections (ν : Measure Lab) : Prop :=
  ν.map reflectP = ν ∧ ν.map reflectE = ν

def pair (ν : Measure Lab) (r θ : ℝ) := (midpoint ν r θ).re

def sitesMode (ν : Measure Lab) (n κ θ : ℝ) :=
  n⁻¹ * ∑' j : ℤ, Real.cos (κ*(j/n)) * pair ν (j/n) θ

structure Chain (ν : ℕ → Measure Lab) (σ : ℕ → ℝ → FiniteMeasure ℝ)
    (N : ℕ → ℝ) (A c b : ℝ) : Prop where
  scale : ∀ i, 1 ≤ N i
  diverges : Tendsto N atTop atTop
  amplitude : 0 < A
  rate : 0 < c
  exponent : 0 ≤ b
  local_power : b < 2
  zone : ∀ i, ∀ᵐ q ∂ν i, |q.1| ≤ π*N i
  reflection : ∀ i, Reflections (ν i)
  imaginary_time : ∀ i, ∀ θ ∈ Ioo 0 (2*π), Integrable (energyFactor (π-θ)) (ν i)
  bound : ∀ i, ∀ j : ℤ, ∀ θ ∈ Icc 0 (2*π),
    |pair (ν i) (j/N i) θ| ≤ envelope A c b (N i) (j/N i) θ
  reading : ∀ i κ, ∀ᵐ θ ∂circle, equilibrium (σ i κ) θ = sitesMode (ν i) (N i) κ θ

def energyCap (A b a : ℝ) := 2 * (A * min 1 (π-a) ^ (-b))

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N : ℕ → ℝ} {A c b a θ : ℝ} {μ : Measure Lab}

theorem Chain.subsequence (h : Chain ν σ N A c b) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Chain (ν ∘ φ) (σ ∘ φ) (N ∘ φ) A c b :=
  ⟨fun i => h.scale (φ i),h.diverges.comp hφ,h.amplitude,h.rate,h.exponent,h.local_power,
   fun i => h.zone (φ i),fun i => h.reflection (φ i),fun i => h.imaginary_time (φ i),
   fun i => h.bound (φ i),fun i => h.reading (φ i)⟩

theorem Chain.pos (h : Chain ν σ N A c b) (i : ℕ) : 0 < N i := one_pos.trans_le (h.scale i)

theorem Chain.cell (h : Chain ν σ N A c b) (i : ℕ) {r : ℝ} (hr : r ≠ 0)
    (hθ : θ ∈ Ioo 0 (2*π)) :
    |pair (ν i) (sitePoint (N i) r) θ| ≤ spaceBound A c b r * angleBound b θ :=
  (h.bound i (site _ _) θ ⟨hθ.1.le,hθ.2.le⟩).trans
    (envelope_cell h.amplitude h.rate h.exponent (h.scale i) hr hθ)

theorem energyWeight_positive (a : ℝ) : PositiveWeight (energyWeight a) :=
  ⟨by unfold energyWeight;fun_prop,fun _ => Real.exp_pos _⟩

theorem pair_zero (μ : Measure Lab) (θ : ℝ) :
    pair μ 0 θ = ∫ q, energyFactor (π-θ) q ∂μ := by
  have hh (q : Lab) : midpointWave 0 θ q = ↑(energyFactor (π-θ) q) := by
    simp [midpointWave,energyFactor]
  rw [pair,midpoint,ofReal_zero]
  simp only [hh,integral_complex_ofReal,ofReal_re]

theorem Chain.zero_bound (h : Chain ν σ N A c b) (i : ℕ) (hθ : θ ∈ Ioo 0 (2*π)) :
    (∫ q, energyFactor (π-θ) q ∂ν i) ≤ A * min 1 (width θ) ^ (-b) := by
  have hh := h.bound i 0 θ ⟨hθ.1.le,hθ.2.le⟩
  simp only [Int.cast_zero,zero_div,envelope,abs_zero,mul_zero,Real.exp_zero,mul_one,zero_add] at hh
  rw [← pair_zero]
  refine (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left ?_ h.amplitude.le))
  exact Real.rpow_le_rpow_of_nonpos (lt_min one_pos (width_pos hθ))
    (min_le_min le_rfl (le_add_of_nonneg_right (inv_pos.mpr (h.pos i)).le)) (neg_nonpos.mpr h.exponent)

theorem energyWeight_upper (a : ℝ) (q : Lab) :
    energyWeight a q ≤ energyFactor a q + energyFactor (-a) q := by
  unfold energyWeight energyFactor
  rcases le_total 0 q.2 with hp|hp
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hp,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem energyCap_pos (hA : 0 < A) (ha : a ∈ Ioo 0 π) (b : ℝ) : 0 < energyCap A b a :=
  mul_pos zero_lt_two (mul_pos hA (Real.rpow_pos_of_pos (lt_min one_pos (sub_pos.mpr ha.2)) _))

theorem Chain.energy (h : Chain ν σ N A c b) (i : ℕ) (ha : a ∈ Ioo 0 π) :
    Integrable (energyWeight a) (ν i) ∧ (∫ q, energyWeight a q ∂ν i) ≤ energyCap A b a := by
  have h₁ : π-a ∈ Ioo 0 (2*π) := ⟨sub_pos.mpr ha.2,by linarith [Real.pi_pos,ha.1]⟩
  have h₂ : π+a ∈ Ioo 0 (2*π) := ⟨add_pos Real.pi_pos ha.1,by linarith [ha.2]⟩
  have hi := h.imaginary_time i _ h₁
  have hj := h.imaginary_time i _ h₂
  have hb := h.zero_bound i h₁
  have hc := h.zero_bound i h₂
  simp only [width,sub_sub_cancel,sub_add_cancel_left,abs_neg,abs_of_pos ha.1] at hi hj hb hc
  have hμ : Integrable (energyWeight a) (ν i) := by
    refine (hi.add hj).mono' (energyWeight_positive a).continuous.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg ((energyWeight_positive a).pos q).le]
    exact energyWeight_upper a q
  refine ⟨hμ,(integral_mono hμ (hi.add hj) (energyWeight_upper a)).trans ?_⟩
  simp only [Pi.add_apply,integral_add hi hj,energyCap]
  linarith

theorem Chain.moments (h : Chain ν σ N A c b) (i : ℕ) :
    ExponentialMoments (ν i) Prod.snd := fun _ ha => (h.energy i ha).1

theorem Chain.limit_moments (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts μ] (hl : CompactLimit ν atTop μ) :
    ExponentialMoments μ Prod.snd := fun _ ha =>
  (hl.bound 0 (energyWeight_positive _).continuous
    (fun q => ((energyWeight_positive _).pos q).le) (.of_forall fun i => h.energy i ha)).1

theorem Chain.extract (h : Chain ν σ N A c b) :
    ∃ μ : Measure Lab, IsFiniteMeasureOnCompacts μ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CompactLimit (ν ∘ φ) atTop μ := by
  have ha : π/2 ∈ Ioo 0 π := ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  exact (energyWeight_positive _).extract 0 (fun i => (h.energy i ha).1)
    (energyCap_pos h.amplitude ha b) (fun i => (h.energy i ha).2)

end Quench.Thermal
end
