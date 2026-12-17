import Kpz.ThermalCorrected.RouteAverage
import Kpz.ThermalRegister.RelativeBias
import Kpz.ThermalRegister.CutRatios
import Kpz.ThermalRegister.BoundaryBias

/-!
# Comparing the current before and after a boundary change

For the free reference Hamiltonian a fixed imaginary-time strip
controls the boundary terms. The same strip then gives the two
directions of comparison for Gibbs norms, as well as the operator
norm of the continued wave in the perturbed Hamiltonian.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {K : M ι} {θ : ℝ}

private lemma relative_on_strip (hC : 0 ≤ C)
    (hb : ∀ x, |x| ≤ θ → ‖imaginary H x (H-K)‖ ≤ C)
    (ht : |t| ≤ θ) :
    ‖relative H K t‖ ≤ Real.exp (θ*C) := by
  have hs := relative_bias H K t hC (fun x hx => hb x (hx.trans ht))
  refine (norm_le_norm_sub_add _ 1).trans ?_
  rw [norm_one]
  exact (add_le_of_le_sub_right hs).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ht hC))

lemma strip_ratio (hh : Hᴴ = H) (hk : Kᴴ = K) (hC : 0 ≤ C)
    (hb : ∀ x, |x| ≤ θ → ‖imaginary H x (H-K)‖ ≤ C)
    (ht : |t| ≤ θ) :
    RatioBound H K t (Real.exp (θ*C)) := by
  refine ⟨relative_on_strip hC hb ht,?_⟩
  have ht' : |-t| ≤ θ := by rwa [abs_neg]
  have he : relative K H t = (relative H K (-t))ᴴ := by
    rw [relative,relative,conjTranspose_mul,weight_conjTranspose _ _ hh,
      weight_conjTranspose _ _ hk,neg_neg]
  rw [he,Matrix.l2_opNorm_conjTranspose]
  exact relative_on_strip hC hb ht'

theorem strip_current (hh : Hᴴ = H) (hk : Kᴴ = K) (hC : 0 ≤ C)
    (hb : ∀ x, |x| ≤ θ → ‖imaginary H x (H-K)‖ ≤ C)
    (hβ : |β| ≤ θ) (J : M ι) :
    thermalNorm K β J ≤ Real.exp (θ*C)^2*thermalNorm H β J ∧
    ∀ t : ℝ, |t| ≤ θ →
      ‖imaginary K t J‖ ≤ Real.exp (θ*C)^2*‖imaginary H t J‖ := by
  have h₀ {t : ℝ} (ht : |t| ≤ θ) := strip_ratio hh hk hC hb ht
  constructor
  · have hβ' : |β/2| ≤ θ := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; grind
    have h₁ : 1 ≤ Real.exp (θ*C) := Real.one_le_exp_iff.mpr
      (mul_nonneg ((abs_nonneg _).trans hβ) hC)
    refine ((h₀ hβ).compare (h₀ hβ') hh hk J).trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
        ⟨(Real.exp_pos _).le,le_self_pow₀ h₁ (by decide)⟩) (Real.exp_pos _).le)
      (thermalNorm_nonneg _ _ _)
  · intro t ht
    rw [imaginary_transfer H K]
    refine (norm_mul_le _ _).trans
      ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (h₀ ht).backward (norm_nonneg _))) (h₀ ht).forward (norm_nonneg _)
          (by positivity)).trans_eq ?_)
    ring

end Kpz.ThermalTransport.FiniteRow

