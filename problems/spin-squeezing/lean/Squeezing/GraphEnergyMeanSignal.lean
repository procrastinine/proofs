module

public import Squeezing.GraphEnergyMeanGibbs
public import Squeezing.ProductEnergyTrajectory
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

/-!
# A polarization obstruction uniform over all unitary dynamics

Entropy bounds the sum of squared one-spin Bloch radii after any
unitary acting on an initially uniform partially polarized product.
In particular a product with vanishing polarization cannot acquire
an extensive collective signal in any readout direction.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Layer.Thermal Filter
open scoped Topology
variable {N : ℕ} {U ρ A : Op N} {p : ℝ}

theorem transported_entropy (F : ProductEnergy.Frame ρ A) (hu : U ∈ unitary (Op N)) :
    (F.transport hu).density.entropy = F.density.entropy := by
  rw [Density.entropy_in _ (F.transport hu).eigen,Density.entropy_in _ F.eigen]
  rfl

theorem phase_at_field (h : ℝ) :
    ∃ u, Phase u (Real.tanh |h|/2) ∧ u*(Real.tanh |h|/2) = |h| := by
  rcases (abs_nonneg h).eq_or_lt with hz|hp
  · rw [←hz,Real.tanh_zero,zero_div]
    exact ⟨1,Or.inr ⟨one_pos,by norm_num,rfl⟩,mul_zero _⟩
  have ht : 0 < Real.tanh |h| := by simpa only [Real.tanh_zero] using tanh_increasing hp
  have he : |h|/(Real.tanh |h|/2)*(Real.tanh |h|/2)=|h| :=
    div_mul_cancel₀ _ (half_pos ht).ne'
  refine ⟨_,Or.inl ⟨div_pos hp (half_pos ht),half_pos ht,?_⟩,he⟩
  rw [he]
  ring

theorem tanh_intensity (hu : U ∈ unitary (Op N)) (h : ℝ) :
    intensity (evolve U (Mixed.state N (Real.tanh h) 0)) ≤ N*(Real.tanh h)^2 := by
  obtain ⟨u,hp,he⟩ := phase_at_field h
  have hh := scalar_bound hp.supports ((product_frame N h).transport hu).density
  rw [transported_entropy (product_frame N h) hu,product_entropy,pressure,he,Real.cosh_abs] at hh
  have hs : (Real.tanh |h|)^2 = (Real.tanh h)^2 := by
    rcases le_total 0 h with h'|h'
    · rw [abs_of_nonneg h']
    rw [abs_of_nonpos h',Real.tanh_neg,neg_sq]
  have hm : |h| * Real.tanh |h| = h*Real.tanh h := by
    rcases le_total 0 h with h'|h'
    · rw [abs_of_nonneg h']
    rw [abs_of_nonpos h',Real.tanh_neg,neg_mul_neg]
  have hx : u*(Real.tanh h)^2 = 2*h*Real.tanh h := by
    rw [←hs]
    linarith only [hm,congrArg (· * Real.tanh |h|) he]
  rw [div_pow,hs] at hh
  apply le_of_mul_le_mul_left _ hp.positive
  linarith only [hh,congrArg ((N:ℝ)*·) hx]

theorem product_intensity (hu : U ∈ unitary (Op N)) (hp : |p| < 1) :
    intensity (evolve U (Mixed.state N p 0)) ≤ N*p^2 := by
  have hh := tanh_intensity hu (Real.artanh p)
  rwa [Real.tanh_artanh (show p ∈ Set.Ioo (-1) 1 from abs_lt.mp hp)] at hh

def lengthSq (ρ : Op N) := mean ρ (jx N)^2 + mean ρ (jy N)^2 + mean ρ (jz N)^2

theorem half_axis (ρ : Op N) (B : Single) :
    mean ρ (halfSpin N B)^2 ≤ N*(∑ i, mag ρ B i ^ 2)/4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1:ℝ)) (mag ρ B)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at h
  rw [halfSpin,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,mean_scale,CollectiveTraces.sumLocal,mean_sum,mul_pow]
  unfold mag at *
  linarith only [h]

theorem length_bound (ρ : Op N) : lengthSq ρ ≤ N*intensity ρ/4 := by
  have hx := half_axis ρ X
  have hy := half_axis ρ Y
  have hz := half_axis ρ Z
  rw [←x_halfSpin] at hx
  rw [←y_halfSpin] at hy
  rw [←z_halfSpin] at hz
  simp only [lengthSq,jy,intensity,magSq,Finset.sum_add_distrib]
  linarith only [hx,hy,hz]

theorem product_length (hu : U ∈ unitary (Op N)) (hp : |p| < 1) :
    4*lengthSq (evolve U (Mixed.state N p 0)) ≤ (N:ℝ)^2*p^2 := by
  linarith only [length_bound (evolve U (Mixed.state N p 0)),
    mul_le_mul_of_nonneg_left (product_intensity hu hp) (Nat.cast_nonneg (α:=ℝ) N)]

theorem product_signal (hu : U ∈ unitary (Op N)) (hp : |p| < 1) :
    |magnetization (evolve U (Mixed.state N p 0))| ≤ |p| := by
  rcases eq_or_ne N 0 with hn|hn
  · subst N
    rw [magnetization,Nat.cast_zero,div_zero,zero_mul,abs_zero]
    exact abs_nonneg p
  have ht : (0:ℝ) < N := by positivity
  apply (sq_le_sq).mp
  rw [magnetization,mul_pow,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)]
  have hh := product_length hu hp
  unfold lengthSq at hh
  linarith only [hh,sq_nonneg (mean (evolve U (Mixed.state N p 0)) (jy N)),
    sq_nonneg (mean (evolve U (Mixed.state N p 0)) (jz N))]

variable {n : ℕ → ℕ} {p : ℕ → ℝ}

theorem product_contrast (hp : Tendsto p atTop (𝓝 0)) (U : ∀ k, Op (n k))
    (hu : ∀ᶠ k in atTop, U k ∈ unitary (Op (n k))) :
    Tendsto (fun k => magnetization (evolve (U k) (Mixed.state (n k) (p k) 0)))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun k => -|p k|)
      atTop (𝓝 0) by simpa only [abs_zero,neg_zero] using hp.abs.neg)
    (show Tendsto (fun k => |p k|) atTop (𝓝 0) by simpa only [abs_zero] using hp.abs)
  · filter_upwards [hu,hp.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))]
      with k hk h
    exact (abs_le.mp (product_signal hk h)).1
  filter_upwards [hu,hp.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))]
    with k hk h
  exact (abs_le.mp (product_signal hk h)).2

theorem unitary_floor (hp : Tendsto p atTop (𝓝 0)) (n : ℕ → ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ U ∈ unitary (Op (n k)),
      |magnetization (evolve U (Mixed.state (n k) (p k) 0))| < ε := by
  filter_upwards [hp.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < min 1 ε by rw [abs_zero]; exact lt_min one_pos he))] with k hk
  intro U hu
  exact (product_signal hu (hk.trans_le (min_le_left _ _))).trans_lt
    (hk.trans_le (min_le_right _ _))

section Matched
open GraphDynamics
variable {P : ∀ k, Mat (n k)} {J Jz β m c : ℝ}

def Matched (P : ∀ k, Mat (n k)) (J Jz β : ℝ) (p : ℕ → ℝ) :=
  Tendsto (fun k => (mean (Mixed.state (n k) (p k) 0) (xxz 0 J Jz (P k)) -
    gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) β)/n k) atTop (𝓝 0)

namespace Diffuse
variable (h : Diffuse P c)
include h

theorem matched_magnitude (hm : Phase (β*J/2) m) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (he : Matched P J Jz β p) :
    Tendsto (fun k => |p k|) atTop (𝓝 (2*m)) := by
  have hJ := hz.trans_lt hj
  have ht := (Tendsto.add he (h.energy hm hβ hz hj.le)).const_mul (-8/J)
  rw [show -8/J*(0+ -J*m^2/2) = (2*m)^2 by field_simp; ring] at ht
  have hx : Tendsto (fun k => p k ^ 2) atTop (𝓝 ((2*m)^2)) := by
    apply ht.congr'
    filter_upwards [h.regular,h.sizes.eventually (eventually_gt_atTop 0)] with k hk hn
    rw [product_energy hk,sub_div,sub_add_cancel]
    field_simp
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (show 0 ≤ 2*m from
    mul_nonneg (by norm_num) hm.bounds.1)] using hx.sqrt

theorem high_temperature (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (ht : β*J ≤ 4)
    (he : Matched P J Jz β p) : Tendsto p atTop (𝓝 0) := by
  have hm : Phase (β*J/2) 0 := Or.inr
    ⟨half_pos (mul_pos hβ (hz.trans_lt hj)),by linarith only [ht],rfl⟩
  have hh := h.matched_magnitude hm hβ hz hj he
  rw [mul_zero] at hh
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)

theorem high_temperature_floor (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (ht : β*J ≤ 4)
    (he : Matched P J Jz β p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ U ∈ unitary (Op (n k)),
      |magnetization (evolve U (Mixed.state (n k) (p k) 0))| < ε :=
  unitary_floor (h.high_temperature hβ hz hj ht he) n hε

theorem signal_requires_order (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (he : Matched P J Jz β p) {U : ∀ k, Op (n k)}
    (hu : ∀ᶠ k in atTop, U k ∈ unitary (Op (n k)))
    {ε : ℝ} (hε : 0 < ε)
    (hm : ∃ᶠ k in atTop, ε ≤ |magnetization (evolve (U k) (Mixed.state (n k) (p k) 0))|) :
    4 < β*J := by
  by_contra! ht
  apply hm
  filter_upwards [h.high_temperature_floor hβ hz hj ht he hε,hu] with k hk hk'
  exact (hk (U k) hk').not_ge

end Diffuse
end Matched

end Squeezing.GraphEnergy.MeanField
