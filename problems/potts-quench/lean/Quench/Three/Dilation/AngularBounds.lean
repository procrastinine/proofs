module

public import Quench.Three.Dilation.AngularExchange

/-!
# Compactness for the angular coefficients

For each prescribed growth exponent the angular bound takes effect
once the physical radius is small enough. No uniform threshold in
the exponent is needed for compactness or for passing to the trace.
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

def LocalBounds {α : Type*} (l : Filter α) (F : α → Label → ℂ) (C : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ᶠ i in l, ∀ a : Label, ‖F i a‖ ≤ C x * exp (x*a.rate)

section Limits

variable {α : Type*} {g : Filter α} {u : Ultrafilter α}
  {F : α → Label → ℂ} {C : ℝ → ℝ}

theorem LocalBounds.mono (h : LocalBounds g F C) {l : Filter α} (hl : l ≤ g) :
    LocalBounds l F C :=
  fun x hx => (h x hx).filter_mono hl

theorem LocalBounds.compact (h : LocalBounds u F C) :
    ∃ A : Label → ℂ, Small A C ∧ ∀ j, Tendsto (fun i => F i j) u (𝓝 (A j)) := by
  have ht (j : Label) : ∃ z : ℂ, Tendsto (fun i => F i j) u (𝓝 z) := by
    have hu : (↑(u.map (fun i => F i j)) : Filter ℂ) ≤
        𝓟 (Metric.closedBall 0 (C 1 * exp (1*j.rate))) := by
      rw [Ultrafilter.coe_map,le_principal_iff]
      exact (h 1 one_pos).mono fun i hi => Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact hi _)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hu
    rw [Ultrafilter.coe_map] at hz
    exact ⟨z,hz⟩
  choose A hA using ht
  refine ⟨A,?_,hA⟩
  exact fun x hx j => le_of_tendsto (hA j).norm ((h x hx).mono fun _ hi => hi j)

theorem LocalBounds.limit (h : LocalBounds g F C) {A : Label → ℂ}
    (ht : ∀ j, Tendsto (fun i => F i j) g (𝓝 (A j))) (hZ : 0 < Z.re) :
    Tendsto (fun i => traceOf (F i) Z (conj Z)) g (𝓝 (traceOf A Z (conj Z))) := by
  let x := Z.re/2
  have hx := half_pos hZ
  refine tendsto_tsum_of_dominated_convergence ((label_summable hx).mul_left (C x))
    (fun a => (ht a).mul_const _) ?_
  filter_upwards [h x hx] with i hi
  intro a
  rw [norm_mul,modeAt_slice]
  refine (mul_le_mul_of_nonneg_right (hi a) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  unfold x
  ring_nf

end Limits

def Admits (v : Ultrafilter ι) (N : ι → ℕ) (f : Colour → ℝ) (r : ℝ)
    (w : Weights) (a : ℝ) : Prop :=
  ∃ M : ι → ℕ, ∃ _ : ∀ i, NeZero (M i), ∃ S : ∀ i, RowSpectrum Colour (M i),
    Scale v N S f r w a

theorem admissible (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N v atTop) (r : ℝ) : ∃ w a, Admits v N f r w a := by
  obtain ⟨M,hM,S,w,a,h⟩ := select_scale hf hv hn r
  exact ⟨w,a,M,hM,S,h⟩

private theorem angular_bound (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hx : 0 < x) :
    ∃ K : ℝ, ∀ {w a r}, Admits v N f r w a → ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j,
      ‖punctured w (exp r) a δ j‖ ≤ weight r * K * exp (x*j.rate) := by
  obtain ⟨C,hC,hb⟩ := sector_growth hf hv hx
  obtain ⟨A,hA,hh⟩ := scale_envelope hf hv
  let m := ∫ φ in angles, majorant φ
  have hm : 0 ≤ m := setIntegral_nonneg measurableSet_Ioo fun _ hφ => (majorant_pos hφ).le
  refine ⟨A*C*m,?_⟩
  rintro w a r ⟨M,hM,S,h⟩
  have hδ : ∀ᶠ δ : ℝ in 𝓝 0, δ < min 1 (x/4) * exp r := gt_mem_nhds (by positivity)
  filter_upwards [self_mem_nhdsWithin,hδ.filter_mono nhdsWithin_le_nhds] with δ hd hu
  have hr : δ / exp r ∈ Set.Ioc 0 (min 1 (x/4)) :=
    ⟨div_pos hd (exp_pos _),(div_le_iff₀ (exp_pos _)).mpr hu.le⟩
  intro j
  have hg : ‖averaged w (δ/exp r) j‖ ≤ C * exp (x*j.rate) * m := by
    unfold averaged m
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (majorant_integrable.const_mul _)
      ((ae_restrict_mem measurableSet_Ioo).mono fun φ hφ => hb h.toRealization hr j φ hφ)
  rw [punctured,norm_mul,Complex.norm_of_nonneg
    (mul_nonneg (rpow_nonneg (exp_pos _).le _) h.nonnegative)]
  refine (mul_le_mul (hh h) hg (norm_nonneg _) (mul_nonneg hA.le (weight_pos _).le)).trans_eq ?_
  ring

theorem angular_bounds (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ → ℝ, ∀ {w a r}, Admits v N f r w a →
      LocalBounds (𝓝[>] 0) (punctured w (exp r) a) (fun x => weight r * C x) := by
  let C (x : ℝ) := if hx : 0 < x then (angular_bound (v := v) (N := N) hf hv hx).choose else 0
  refine ⟨C,?_⟩
  intro w a r h x hx
  simp only [C,dite_eq_left hx]
  exact (angular_bound hf hv hx).choose_spec h

end Quench.Potts.Three.Magnetic.Dilation
