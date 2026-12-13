module

public import Squeezing.GraphEnergyThermal
public import Squeezing.VelocityEntropy
public import Squeezing.ChargeTorque

@[expose] public section

/-!
# Gibbs pressure bounds from the spin deficit

The inequalities do not require the Hamiltonian to preserve total spin.
We apply convexity of the exponential in opposite directions in the two
spectral bases. The additive reference energy can be extensive.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open QuarticThermal.Distance Velocity

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {H : Op N} {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

theorem peierls (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (B : OrthonormalBasis κ ℂ (Space N)) (β : ℝ) :
    (∑ j, Real.exp (-β*expval H (B j))) ≤ partition E β := by
  have hv (v : Space N) (y : ℝ) :
      Real.exp y * ((1-y)*‖v‖^2 + -β*expval H v) ≤
        ∑ i, Real.exp (-β*E i)*‖inner ℂ (b i) v‖^2 := by
    rw [Ward.diagonal_form H b E he,←b.sum_sq_norm_inner_right v]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_right (tangent (-β*E i) y)
      (sq_nonneg ‖inner ℂ (b i) v‖)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hv (B j) (-β*expval H (B j))
  rw [Finset.sum_comm (f:=fun j i => Real.exp (-β*E i)*‖inner ℂ (b i) (B j)‖^2)] at hs
  simpa only [B.norm_eq_one,one_pow,mul_one,sub_add_cancel,←Finset.mul_sum,
      B.sum_sq_norm_inner_left, b.norm_eq_one,partition,boltzmann] using hs

theorem pressure_difference [Nonempty ι] (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (β γ : ℝ) :
    Real.log (partition E β) - Real.log (partition E γ) ≤ (γ-β)*gibbs H H β := by
  have hi (i : ι) :
      (Real.log (partition E β) - Real.log (partition E γ))*law E β i ≤
      (γ-β)*(law E β i * E i) + (law E γ i - law E β i) := by
    have hb := law_pos E β i
    have hg := law_pos E γ i
    have hl := Real.log_le_sub_one_of_pos (div_pos hg hb)
    rw [Real.log_div hg.ne' hb.ne',log_law,log_law] at hl
    have hm := mul_le_mul_of_nonneg_right hl hb.le
    rw [sub_mul _ (1:ℝ),div_mul_cancel₀ _ hb.ne'] at hm
    linarith only [hm]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  rw [←Finset.mul_sum,sum_law,mul_one,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_sub_distrib,sum_law,sum_law,sub_self,add_zero] at hs
  rw [gibbs_basis he]
  simp_rw [level_expval _ _ _ (b.norm_eq_one _) (he _)]
  exact hs

theorem energy_antitone (hH : H.toLinearMap.IsSymmetric) : Antitone (gibbs H H) := by
  intro β γ h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨b,E,he⟩ := eigenbasis H hH
  let : NeZero (2 ^ N) := ⟨by positivity⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [pressure_difference he β γ,pressure_difference he γ β]

/-- A Hamiltonian between two multiples of the spin deficit with a
positive axial penalty. Here w is a reference energy and R is an
absolute error, eventually taken to be subextensive. -/
structure Control (H : Op N) (c C u R w : ℝ) : Prop where
  size : 0 < N
  symmetric : H.toLinearMap.IsSymmetric
  positive : 0 < c
  bound : 0 ≤ C
  axial : 0 < u
  radius : 0 ≤ R
  lower : ∀ v : Space N, ‖v‖=1 →
    c*expval (deficit N) v + u/N*expval ((jz N)^2) v - R ≤ expval H v - w
  upper : ∀ v : Space N, ‖v‖=1 →
    expval H v - w ≤ C*expval (deficit N) v + u/N*expval ((jz N)^2) v + R

namespace Control

variable {c C u R w β : ℝ} (h : Control H c C u R w)
include h

theorem pressure_upper (he : ∀ i, H (b i) = (E i:ℂ) • b i) (hβ : 0 ≤ β) :
    partition E β ≤ Real.exp (β*(R-w))*((N:ℝ)+1)*(1+Real.exp (-(β*c/2)))^N := by
  obtain ⟨s⟩ := frame_exists N
  have hx := peierls s.hb b (β*c)
  have hp := hx.trans (s.upper_sum h.size (mul_nonneg hβ h.positive.le))
  rw [mul_assoc (Real.exp _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [boltzmann,←Real.exp_add,Real.exp_le_exp]
  have hl := h.lower _ (b.norm_eq_one i)
  rw [level_expval _ _ _ (b.norm_eq_one i) (he i),ChargeTorque.z_square] at hl
  have hu := mul_nonneg (div_nonneg h.axial.le (Nat.cast_nonneg N)) (sq_nonneg ‖jz N (b i)‖)
  linarith only [mul_le_mul_of_nonneg_left hl hβ,mul_nonneg hβ hu]

theorem pressure_lower (he : ∀ i, H (b i) = (E i:ℂ) • b i) (hβ : 0 ≤ β) :
    (1+Real.exp (-(2*(β*C))))^N ≤ ((N:ℝ)+1)*Real.exp (β*(u/N+R+w))*partition E β := by
  obtain ⟨s⟩ := frame_exists N
  have hp := s.lower_sum h.size (mul_nonneg hβ h.bound)
    (mul_nonneg hβ (div_nonneg h.axial.le (Nat.cast_nonneg N)))
  apply hp.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (peierls he s.B β) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc ((N:ℝ)+1),mul_assoc ((N:ℝ)+1),←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have hu := h.upper _ (s.B.norm_eq_one i)
  rw [level_expval _ _ _ (s.B.norm_eq_one i) (s.hb i),s.axial] at hu
  linarith only [mul_le_mul_of_nonneg_left hu hβ]

end Control

end Squeezing.GraphEnergy.Thermal
