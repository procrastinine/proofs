module

public import Quench.Three.Charge.Bound

/-!
# Selecting the exterior level on an infinite cylinder

The exponential growth of an unnormalized marked torus is set
by its least exterior energy. The short arc may have arbitrary
positive duration.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Matrix Real Filter Topology SpinTorus Spectral RowSpectrum Quench.Potts.Three.Modular
open Quench.Potts.Three.Magnetic.Dilation (bottom sector)
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "D₀" => (2*π/15:ℝ)

variable {n m : ℕ} {f : Colour → ℝ}

local notation "X" => (Fin n → Colour)
local notation "U" => SpinTorus.transfer Colour n (SpinTorus.scale normalization) (bond ell)

variable {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N M T L J : ι → ℕ}
  {x y θ ε : ℝ} {w : Weights}

open Quench.Potts.Three.Magnetic.Dilation

theorem bare_norm (V : Weights) (p : Label × Label) (x y θ : ℝ) :
    ‖↑(V p) * bareWave x y θ p‖ =
      |V p| * (exp (-(x*p.1.rate))*exp (-(y*p.2.rate))) := by
  simp [bareWave,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem exterior_origin (a : Label) (V : Weights) (p : Label × Label)
    (x y θ : ℝ) :
    ↑(exp ((x+y)*a.rate)) * (↑(V p) * bareWave x y θ p) =
      (↑(exp (-((x-1)*(p.1.rate-a.rate)))) : ℂ) *
        (↑(exp ((1+y)*a.rate)) * (↑(V p) * bareWave 1 y θ p)) := by
  have he : exp ((x+y)*a.rate)*exp (-(x*p.1.rate)) =
      exp (-((x-1)*(p.1.rate-a.rate))) * exp ((1+y)*a.rate) * exp (-(1*p.1.rate)) := by
    simp only [← exp_add]
    congr 1;ring
  simp only [bareWave,Complex.ofReal_mul]
  have h := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul] at h
  linear_combination (↑(V p) * ↑(exp (-(y*p.2.rate))) *
    Complex.exp (↑θ * Complex.I * (↑p.1.spin - ↑p.2.spin))) * h

variable [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
  (h : Realization v S f w) {Z : ℂ}

include h in
theorem exterior_leading (hZ : 0 < Z.re) (a : Label) (V : Weights)
    (hv : ∀ p, |V p| ≤ w p)
    (hp : ∀ p : Label × Label, V p ≠ 0 → p.1 ≠ a → a.rate < p.1.rate) :
    Tendsto (fun x => ↑(exp ((x+Z.re)*a.rate)) * exteriorPair V x Z.re (2*π*Z.im)) atTop
      (𝓝 (sector V a Z)) := by
  let D := exp ((1+Z.re)*a.rate)
  let G := fun p : Label × Label =>
    (D:ℂ) * (↑(V p) * bareWave 1 Z.re (2*π*Z.im) p)
  let F := fun x : ℝ => fun p : Label × Label =>
    (↑(exp (-((x-1)*(p.1.rate-a.rate)))) : ℂ) * G p
  let H := fun p : Label × Label => if p.1=a then G p else 0
  have hi : Function.Injective (fun b => (a,b) : Label → Label × Label) := by
    intro b c; simp
  have hh : ∑' p, H p = sector V a Z := by
    rw [← hi.tsum_eq (f := H) (by
      rintro ⟨b,c⟩ hbc
      have he : b = a := by
        by_contra hn
        exact hbc (by simp [H,hn])
      exact ⟨c,by simp [he]⟩)]
    simp only [H,ite_true,G,tsum_mul_left,← sector_axis]
    rw [mul_left_comm,← Complex.ofReal_mul,show D * exp (-((1+Z.re)*a.rate)) = 1 from by
      rw [show D = exp ((1+Z.re)*a.rate) from rfl,←exp_add,add_neg_cancel,exp_zero],
      Complex.ofReal_one,mul_one]
  have he : ∀ x, ↑(exp ((x+Z.re)*a.rate)) * exteriorPair V x Z.re (2*π*Z.im) =
      ∑' p, F x p := by
    intro x
    rw [exteriorPair,← tsum_mul_left]
    exact tsum_congr fun p => exterior_origin a V p x Z.re (2*π*Z.im)
  simp only [he,← hh]
  refine tendsto_tsum_of_dominated_convergence ((h.summable one_pos hZ).mul_left D) ?_ ?_
  · intro p
    by_cases he : p.1 = a
    · simp [F,H,he]
    by_cases hz : V p = 0
    · simp [F,H,G,hz,he]
    have ht : Tendsto (fun x : ℝ => x-1) atTop atTop := by
      simp_rw [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    have hu := tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_mul_const (sub_pos.mpr (hp p hz he)))
    have hv' := ((Complex.continuous_ofReal.tendsto _).comp hu).mul_const (G p)
    simp only [Complex.ofReal_zero,zero_mul,Function.comp_apply] at hv'
    simpa only [F,H,ite_eq_right he] using hv'
  filter_upwards [eventually_ge_atTop 1] with x hx p
  have hD : 0 < D := exp_pos _
  by_cases hz : V p = 0
  · have hw := (abs_nonneg _).trans (hv p)
    simp only [F,G,hz,Complex.ofReal_zero,zero_mul,mul_zero,norm_zero,density]
    positivity
  have hl : a.rate ≤ p.1.rate := by
    by_cases he : p.1 = a
    · rw [he]
    exact (hp p hz he).le
  have hu : exp (-((x-1)*(p.1.rate-a.rate))) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hl)))
  unfold F
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
  unfold G
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,bare_norm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv p) (by positivity)) hD.le

theorem charged_isolated (a : Label) (h : ¬ a.Neutral) (ha : a ≠ bottom 2) :
    (bottom 2).rate < a.rate := by
  have hh : (bottom 2).height < a.height := by
    obtain ⟨i,m,k⟩ := a
    fin_cases i <;> norm_num [Label.height,Label.Neutral,bottom,number] at ha ⊢ <;> norm_num [Label.Neutral] at h <;> omega
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hh) (by positivity : 0 < π/15)

theorem exterior_comparison {R : ∀ i, CycleBasis (N i)}
    (hr : Realization v (fun i => (R i).toRowSpectrum) f w)
    (hz : 0 < Z.re) (hi : Z.im ∈ Set.Ico 0 1) :
    2 * (sector w (bottom 0) Z).re ≤ (sector w (bottom 2) Z).re := by
  have ht := exterior_leading hr hz origin w (fun p => (abs_of_nonneg (hr.nonneg p)).le)
    (by
      intro p hp he
      rw [origin_rate]
      exact (neg_lt_zero.mpr (by positivity : 0 < D₀)).trans_le (not_lt.mp fun h => he (label_neg h)))
  have hu := exterior_leading hr hz (bottom 2) (chargeWeights w)
    (by
      intro p
      unfold chargeWeights
      split
      · rw [abs_zero];exact hr.nonneg p
      exact (abs_of_nonneg (hr.nonneg p)).le)
    (by
      intro p hp he
      exact charged_isolated _ (fun hn => hp (by simp [chargeWeights,hn])) he)
  have he : sector (chargeWeights w) (bottom 2) Z = sector w (bottom 2) Z := by
    simp [sector,sectorTerm,chargeWeights,bottom,Label.Neutral]
  rw [he] at hu
  have ht' : Tendsto (fun x : ℝ => x+Z.re) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hv := ((Complex.continuous_re.tendsto _).comp hu).mul (heat_asymptotic.comp ht')
  rw [mul_one] at hv
  refine le_of_tendsto_of_tendsto (((Complex.continuous_re.tendsto _).comp ht).const_mul 2) hv ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hh := charge_bound hr hx hz (θ := 2*π*Z.im) (by
    rw [mul_div_cancel_left₀ _ (by positivity)];exact hi)
  simp only [Function.comp_apply,Complex.re_ofReal_mul,origin_rate,magnetic_rate,scaledHeat]
  rw [mul_neg,mul_assoc (exp ((x+Z.re)*D₀)),mul_left_comm (exp ((x+Z.re)*D₀)),← mul_assoc (exp _),←exp_add,
    show (x+Z.re)*D₀ + -D₀*(x+Z.re) = 0 by ring,exp_zero,one_mul,← mul_assoc]
  exact hh

open scoped ComplexConjugate

theorem sector_conj (w : Weights) (a : Label) (Z : ℂ) :
    sector w a (conj Z) = conj (sector w a Z) := by
  simp only [sector,sectorTerm,Complex.conj_tsum,map_mul,Complex.conj_ofReal,
    map_neg,modeAt_exp,← Complex.exp_conj,map_add,map_ofNat]

theorem charge_lower {R : ∀ i, CycleBasis (N i)}
    (hr : Realization v (fun i => (R i).toRowSpectrum) f w)
    (hz : 0 < Z.re) (hi : |Z.im| < 1) :
    2 * (sector w (bottom 0) Z).re ≤ (sector w (bottom 2) Z).re := by
  rcases le_total 0 Z.im with he | he
  · exact exterior_comparison hr hz ⟨he,(abs_lt.mp hi).2⟩
  have hh := exterior_comparison (Z := conj Z) hr hz
    (by rw [Complex.conj_im];exact ⟨neg_nonneg.mpr he,neg_lt.mpr (abs_lt.mp hi).1⟩)
  simpa only [sector_conj,Complex.conj_re] using hh

end Quench.Potts.Three.Magnetic
