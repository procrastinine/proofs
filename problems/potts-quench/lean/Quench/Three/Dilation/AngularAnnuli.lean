module

public import Quench.Three.Dilation.AngularBounds
public import Quench.Three.Dilation.First

/-!
# One annular family for all physical circumference sequences

Arbitrary representatives at each logarithmic scale first give an
exchange kernel. Comparison against that kernel at every reciprocal
modulus removes the choices and identifies the angular coefficients
of all other sequences at the same scale.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

open Complex (I)
open scoped ComplexConjugate
open Quench.Thermal.Corner (cis cis_add cis_re cis_norm)

variable {P Q δ ρ θ φ : ℝ} {Z : ℂ}

open MeasureTheory

variable {u : Ultrafilter ℝ} {a : ℝ} {w : Weights} {A : Label → ℂ}

def AngularLimit (u : Ultrafilter ℝ) (w : Weights) (a r : ℝ) (A : Label → ℂ) : Prop :=
  ∀ j, Tendsto (fun δ => punctured w (exp r) a δ j) u (𝓝 (A j))

theorem Admits.exchange_limit {B : Label → ℂ} {w' : Weights}
    (h : Admits v N f r w a) (h' : Admits v N f (r+log ‖Z‖) w' b)
    (hu : (u : Filter ℝ) ≤ 𝓝[>] 0)
    (ha : AngularLimit u w a r A) (hb : AngularLimit u w' b (r+log ‖Z‖) B)
    (hz : 0 < Z.re) : traceOf B Z⁻¹ (conj Z)⁻¹ = traceOf A Z (conj Z) := by
  obtain ⟨M,hM,S,hs⟩ := h
  obtain ⟨T,hT,S',ht⟩ := h'
  obtain ⟨_,hh⟩ := angular_bounds (v := v) (N := N) hs.centered hs.unit
  have h₁ := ((hh ⟨M,hM,S,hs⟩).mono hu).limit ha hz
  have h₂ := ((hh ⟨T,hT,S',ht⟩).mono hu).limit hb (inverse_pos hz)
  rw [map_inv₀] at h₂
  exact tendsto_nhds_unique h₂ (h₁.congr' (((hs.exchange_circle ht hz).filter_mono hu).mono fun _ e => e.symm))

theorem annular_family (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N v atTop) (hu : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ H : Annuli, ∀ {r w a}, Admits v N f r w a → AngularLimit u w a r (H.A r) := by
  obtain ⟨C,hc⟩ := angular_bounds (v := v) (N := N) hf hv
  choose W d hd using admissible hf hv hn
  choose B hB hB' using fun r => ((hc (hd r)).mono hu).compact
  have hl (r : ℝ) : AngularLimit u (W r) (d r) r (B r) := hB' r
  let H : Annuli := {
    A := B
    C := C
    small := hB
    exchange := fun r z hz => (hd r).exchange_limit (hd _) hu (hl _) (hl _) hz }
  refine ⟨H,?_⟩
  intro r w a h
  obtain ⟨A,ha,ha'⟩ := ((hc h).mono hu).compact
  have he : H.A r = A := by
    apply coefficients (H.small r) ha
    intro z hz
    rw [← H.exchange r z hz]
    exact h.exchange_limit (hd _) hu ha' (hl _) hz
  rw [he]
  exact ha'

theorem real_average (w : Weights) (ρ : ℝ) (j : Label) :
    averaged w ρ j = ((averaged w ρ j).re:ℂ) := by
  have h₁ (φ : ℝ) : scaledSector w ρ j (-φ) = conj (scaledSector w ρ j φ) := by
    simp only [scaledSector,sector,sectorTerm,Complex.conj_tsum,map_mul,Complex.conj_ofReal,
      ← point_conj,map_neg,modeAt_exp,← Complex.exp_conj,map_add,map_ofNat]
  have h₂ : conj (averaged w ρ j) = averaged w ρ j := by
    have hx : -(π/2) ≤ π/2 := by linarith [pi_pos]
    unfold averaged angles
    rw [← integral_conj,← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx,← intervalIntegral.integral_of_le hx]
    simp_rw [← h₁]
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  apply Complex.ext
  · rw [Complex.ofReal_re]
  simpa using show (averaged w ρ j).im = 0 from by
    have he := congrArg Complex.im h₂
    rw [Complex.conj_im] at he
    linarith

theorem AngularLimit.real (h : AngularLimit u w a r A) (j : Label) : A j = (A j).re := by
  have ht := (Complex.continuous_ofReal.tendsto _).comp ((Complex.continuous_re.tendsto _).comp (h j))
  refine tendsto_nhds_unique (h j) (ht.congr fun δ => ?_)
  simp only [Function.comp_apply,punctured]
  rw [Complex.re_ofReal_mul,Complex.ofReal_mul,← real_average]

end Quench.Potts.Three.Magnetic.Dilation
