module

public import Quench.Three.Dilation.AngularTrace

/-!
# Exact inversion after angular integration

A physical mark of radius $δ$ has normalized radius $δ/P$ on a row
of relative length $P$. Multiplying its angular coefficient by $P^{4/15}$
puts the two exchanged tori in the same normalization.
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

def punctured (w : Weights) (P a δ : ℝ) (j : Label) :=
  ((P^η₀*a : ℝ):ℂ) * averaged w (δ/P) j

def integrated (w : Weights) (P a : ℝ) (Z : ℂ) (δ φ : ℝ) :=
  ((P^η₀*a : ℝ):ℂ) * shortPair w P Z δ φ

theorem integrated_eq (w : Weights) (Z : ℂ) (a φ : ℝ) (hp : 0 < P) (hd : 0 < δ) :
    integrated w P a Z δ φ = ((δ^η₀:ℝ):ℂ) * ((a:ℂ) * radial w P Z δ φ) := by
  rw [integrated,shortPair,Real.div_rpow hd.le hp.le]
  have h : (↑(P^η₀:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos hp _).ne'
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  field_simp

variable {a : ℝ} {w w' : Weights} [∀ i, NeZero (M i)] {S : ∀ i, RowSpectrum Colour (M i)}
  [∀ i, NeZero (T i)] {S' : ∀ i, RowSpectrum Colour (T i)}

omit [∀ i, NeZero (T i)] in
theorem Scale.exchange_integral (h : Scale v N S f r w a) (hZ : 0 < Z.re) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, IntegrableOn (integrated w (exp r) a Z δ) angles ∧
      (∫ φ in angles, integrated w (exp r) a Z δ φ) =
        traceOf (punctured w (exp r) a δ) Z (conj Z) := by
  have hx : 0 < min 1 (Z.re/2/4) * exp r := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hx : Set.Iio _ ∈ 𝓝 (0:ℝ)) |>.filter_mono nhdsWithin_le_nhds]
    with δ hd hu
  have hr : δ / exp r ∈ Set.Ioc 0 (min 1 (Z.re/2/4)) :=
    ⟨div_pos hd (exp_pos _),(div_le_iff₀ (exp_pos _)).mpr (le_of_lt hu)⟩
  obtain ⟨hv,he⟩ := h.radial_sum hZ hr
  refine ⟨hv.const_mul _,?_⟩
  rw [show integrated w (exp r) a Z δ =
    fun φ => ((exp r^η₀*a:ℝ):ℂ)*shortPair w (exp r) Z δ φ from rfl,integral_const_mul,
    he,traceOf,traceOf,← tsum_mul_left]
  exact tsum_congr fun j => (mul_assoc _ _ _).symm

theorem Scale.exchange_angle (h : Scale v N S f r w a) (h' : Scale v N S' f b w' c)
    (hθ : θ ∈ angles) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      traceOf (punctured w (exp r) a δ) (point (exp b/exp r) θ) (conj (point (exp b/exp r) θ)) =
      traceOf (punctured w' (exp b) c δ) (point (exp r/exp b) (-θ))
        (conj (point (exp r/exp b) (-θ))) := by
  have hz : 0 < (point (exp b/exp r) θ).re := by
    rw [point_re]; exact mul_pos (by positivity) (cos_pos hθ)
  have hu : 0 < (point (exp r/exp b) (-θ)).re := by
    rw [point_re,cos_neg]; exact mul_pos (by positivity) (cos_pos hθ)
  have hx : ∀ᶠ δ : ℝ in 𝓝 0, δ < exp r*cos θ := gt_mem_nhds (mul_pos (exp_pos _) (cos_pos hθ))
  have hy : ∀ᶠ δ : ℝ in 𝓝 0, δ < exp b*cos θ := gt_mem_nhds (mul_pos (exp_pos _) (cos_pos hθ))
  filter_upwards [h.exchange_integral hz,h'.exchange_integral hu,
    hx.filter_mono nhdsWithin_le_nhds,hy.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with δ h₁ h₂ hp hq hd
  rw [← h₁.2,← h₂.2]
  refine angle_exchange hθ h₁.1 h₂.1 fun φ hφ hne => ?_
  rw [integrated_eq _ _ _ _ (exp_pos _) hd,integrated_eq _ _ _ _ (exp_pos _) hd,
    h.radial_exchange h' hθ hφ hne hd hp hq]

theorem Scale.exchange_circle (h : Scale v N S f r w a)
    (h' : Scale v N S' f (r+log ‖Z‖) w' c) (hz : 0 < Z.re) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      traceOf (punctured w' (exp (r+log ‖Z‖)) c δ) Z⁻¹ (conj Z)⁻¹ =
      traceOf (punctured w (exp r) a δ) Z (conj Z) := by
  have hθ : Z.arg ∈ angles := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz))
  have hm : 0 < ‖Z‖ := norm_pos_iff.mpr fun he => by simp [he] at hz
  have hp : point (exp (r+log ‖Z‖)/exp r) Z.arg = Z := by
    rw [exp_add,exp_log hm,mul_div_cancel_left₀ _ (exp_pos _).ne']
    exact Complex.norm_mul_exp_arg_mul_I _
  filter_upwards [h.exchange_angle h' hθ] with δ hd
  rwa [hp,← point_inv,hp,map_inv₀,eq_comm] at hd

end Quench.Potts.Three.Magnetic.Dilation
