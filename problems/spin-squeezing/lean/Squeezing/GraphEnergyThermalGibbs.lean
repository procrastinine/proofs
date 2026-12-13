module

public import Squeezing.GraphEnergyThermalStatic

@[expose] public section

/-!
# Gibbs entropy and low-temperature planar order

The thermal energy and entropy vanish per spin above the reference
energy as temperature decreases. A comparison of pressures at β and
β/2 gives an exponentially small error in the planar order at any
fixed sufficiently low temperature.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open Mixed MixedNoise QuarticThermal.Distance Velocity.Pointer
variable {N : ℕ} {σ H : Op N} {c C u R w β : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

theorem Density.entropy_in (d : Density σ) (he : ∀ i, σ (b i) = (E i:ℂ) • b i) :
    d.entropy = ∑ i, Real.negMulLog (E i) := by
  have hi (i) (j : ι) :
      Real.negMulLog (d.p i)*‖inner ℂ (d.basis i) (b j)‖^2 =
      Real.negMulLog (E j)*‖inner ℂ (d.basis i) (b j)‖^2 := by
    by_cases hz : inner ℂ (d.basis i) (b j) = 0
    · simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    have hh : inner ℂ (σ (d.basis i)) (b j) = inner ℂ (d.basis i) (σ (b j)) :=
      d.symmetric _ _
    rw [d.eigen,he,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
    rw [Complex.ofReal_injective (mul_right_cancel₀ hz hh)]
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => hi i j
  rw [Finset.sum_comm (f:=fun i j =>
    Real.negMulLog (E j)*‖inner ℂ (d.basis i) (b j)‖^2)] at hs
  simpa only [←Finset.mul_sum,b.sum_sq_norm_inner_left,d.basis.sum_sq_norm_inner_right,
    d.basis.norm_eq_one,b.norm_eq_one,one_pow,mul_one,entropy] using hs

theorem gibbs_entropy [Nonempty ι] (hs : H.toLinearMap.IsSymmetric)
    (he : ∀ i, H (b i) = (E i:ℂ) • b i) (β : ℝ) :
    (gibbs_density hs β).entropy = β*gibbs H H β + Real.log (partition E β) := by
  have hx (i : ι) : base H β (b i) = (law E β i:ℂ) • b i := by
    rw [base,mul_apply_eq_comp,Ward.root_level he,map_smul,Ward.root_level he,smul_smul,
      ←sq,←Complex.ofReal_pow,Real.sq_sqrt (law_pos _ _ _).le]
  rw [Density.entropy_in _ hx,Velocity.gibbs_basis he]
  simp_rw [level_expval _ _ _ (b.norm_eq_one _) (he _)]
  have hi (i) : Real.negMulLog (law E β i) =
      β*(law E β i * E i) + Real.log (partition E β)*law E β i := by
    rw [Real.negMulLog,log_law]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_law,mul_one]

theorem Density.shortfall_le (d : Density σ) (hn : 0 < N) :
    shortfall σ / N ≤ 1/(2*(N:ℝ)) + Real.sqrt (mean σ ((planeError N)^2)) := by
  have hs : (planeError N).toLinearMap.IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    have hp : star (planar N) = planar N :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (fun v w => planar_symm v w)
    change star (planeError N) = planeError N
    unfold planeError
    rw [star_sub ((((1/(N:ℝ)^2):ℝ):ℂ) • planar N) (((1/4:ℝ):ℂ) • (1:Op N)),
      star_smul _ (planar N),star_smul _ (1:Op N),star_one,hp,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_ofReal]
  have hx := Real.le_sqrt_of_sq_le (show (-mean σ (planeError N))^2 ≤
      mean σ ((planeError N)^2) by rw [neg_sq]; exact mean_variance d.positive d.trace hs)
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  rw [planeError,mean_sub,mean_scale,mean_scale,mean_one d.trace] at hx
  apply le_trans _ (add_le_add_right hx _)
  apply le_of_eq
  field_simp
  linarith only [d.identity hn]

namespace Control
variable (h : Control H c C u R w)
include h

theorem lower_energy (d : Density σ) : -R ≤ mean σ H - w := by
  linarith only [h.density_lower d,mul_nonneg h.positive.le (d.deficit_nonneg h.size),
    mul_nonneg (div_nonneg h.axial.le (Nat.cast_nonneg N)) d.axial_nonneg]

theorem density_upper (d : Density σ) :
    mean σ H - w ≤ C*mean σ (deficit N) + u/N*mean σ ((jz N)^2) + R := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h.upper _ (d.basis.norm_eq_one i)) (d.p_nonneg i)
  simp only [mul_sub,mul_add,mul_left_comm (d.p _) C,mul_left_comm (d.p _) (u/N),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,d.sum_p,one_mul,
    ←Finset.mul_sum,←d.diagonal] at hs
  exact hs

theorem upper_energy (d : Density σ) :
    mean σ H - w ≤ max C u * shortfall σ + R := by
  have hx := mul_le_mul_of_nonneg_right (le_max_left C u) (d.deficit_nonneg h.size)
  have hz := mul_le_mul_of_nonneg_right (le_max_right C u)
    (div_nonneg d.axial_nonneg (Nat.cast_nonneg N))
  have hl := h.density_upper d
  rw [div_mul_eq_mul_div, mul_div_assoc] at hl
  unfold shortfall
  linarith only [hl,hx,hz]

theorem polarized_lower : -R ≤ expval H (plusX N) - w := by
  have hx := h.lower _ (plusX_norm N)
  rw [deficit_plus,axial_plus] at hx
  linarith only [hx,mul_nonneg (div_nonneg h.axial.le (Nat.cast_nonneg N))
    (div_nonneg (Nat.cast_nonneg N) (by norm_num : (0:ℝ) ≤ 4))]

theorem gibbs_lower (β : ℝ) : -R ≤ gibbs H H β - w := by
  rw [←base_mean h.symmetric]
  exact h.lower_energy (gibbs_density h.symmetric β)

theorem entropy_lower (hβ : 0 ≤ β) :
    N*dilute (2*(β*C)) - Real.log (N+1) - β*(u/N+2*R) ≤
      (gibbs_density h.symmetric β).entropy := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h.symmetric
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [gibbs_entropy h.symmetric he]
  linarith only [h.log_lower he hβ,mul_le_mul_of_nonneg_left (h.gibbs_lower β) hβ]

theorem low_temperature (hβ : 0 < β) :
    β * (gibbs H H β - w) ≤
      2*N*Real.exp (-(β*c/4)) + 4*Real.log (N+1) + β*(3*R+2*(u/N)) := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h.symmetric
  let : NeZero (2^N) := ⟨by positivity⟩
  have hu := h.log_upper he (half_pos hβ).le
  rw [show β/2*c/2 = β*c/4 by ring] at hu
  linarith only [hu,h.log_lower he hβ.le,pressure_difference he β (β/2),
    mul_le_mul_of_nonneg_left (dilute_upper (β*c/4)) (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (dilute_positive (2*(β*C))).le]

theorem low_shortfall (hβ : 0 < β) :
    β * (min c u * shortfall (base H β)) ≤
      2*N*Real.exp (-(β*c/4)) + 4*Real.log (N+1) + β*(4*R+2*(u/N)) := by
  have d := gibbs_density h.symmetric β
  have hl := h.density_lower d
  rw [base_mean h.symmetric H β,div_mul_eq_mul_div,mul_div_assoc] at hl
  have hx := mul_le_mul_of_nonneg_right (min_le_left c u) (d.deficit_nonneg h.size)
  have hz := mul_le_mul_of_nonneg_right (min_le_right c u)
    (div_nonneg d.axial_nonneg (Nat.cast_nonneg N))
  unfold shortfall
  linarith only [h.low_temperature hβ,mul_le_mul_of_nonneg_left hl hβ.le,
    mul_le_mul_of_nonneg_left hx hβ.le,mul_le_mul_of_nonneg_left hz hβ.le]

end Control

end Squeezing.GraphEnergy.Thermal
