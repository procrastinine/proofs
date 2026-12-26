import Kpz.Ballistic.BlockVariance
import Kpz.ThermalOrder.Sums
import Kpz.ThermalTransport.Compression

/-!
# The thermal variance of an additive pass

The two endpoints in the Poisson correction have bounded norm. Its
scalar term disappears from the variance. The resulting estimate
holds in a free Gibbs state, and a bounded change of the Hamiltonian
at either end costs a constant independent of length.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.Rows.Finite
variable {R : Gate α d} {D : ∀ n, Joint α d n}
    (η : Bond d) (β : ℝ)

lemma second_le (A : Joint α d (n+1)) :
    (gibbs (free η α n) β A).re ≤ ‖contract (freeState η β (n+1)) A‖ := by
  have hh (X : Matrix α α ℂ) : ‖ntr X‖ ≤ ‖X‖ := by
    have h := norm_gibbs_le 0 X 0 (conjTranspose_zero)
    rwa [gibbs_zero_beta,div_eq_inv_mul] at h
  refine (Complex.re_le_norm _).trans ?_
  rw [free,gibbs_joint,← freeState_eval,← contract_ntr]
  exact hh _

lemma Additive.centered_size {S : Scale (Z η β)} (h : Additive R D)
    (hz : Centered η β S D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, deviation (free η α n) β (D (n+1)) ≤ C*Real.sqrt (n+1:ℕ) := by
  obtain ⟨A,hA,ha⟩ := h.square_linear hz
  obtain ⟨b,hb,hb'⟩ := (law η β S).lower
  refine ⟨Real.sqrt (A/b),Real.sqrt_nonneg _,fun n => ?_⟩
  refine (deviation_le _ _ _ (free_herm η)).trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((second_le η β _).trans ?_)
  have ht := ha (n+1)
  rw [norm_total] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm A,mul_comm _ b]
  exact (mul_le_mul_of_nonneg_right (hb' _) (norm_nonneg _)).trans ht

theorem Additive.free_size (h : Additive R D) (hR : Admits η β R D) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, deviation (free η α n) β (D (n+1)) ≤ C*Real.sqrt (n+1:ℕ) := by
  obtain ⟨S⟩ := scale_exists η β
  obtain ⟨z,Y,hz⟩ := h.center η β S hR
  obtain ⟨C,hc,hs⟩ := (h.correct z Y).centered_size η β hz
  refine ⟨C+2*‖Y‖+1,by positivity,fun n => ?_⟩
  let W := registerSweep R Y (n+1) - auxHom α (Cfg d (n+1)) Y
  have he : deviation (free η α n) β W ≤ 2 * ‖Y‖ := by
    rw [two_mul]
    exact (ThermalOrder.dev_norm (free_herm η) _).trans
      ((norm_sub_le _ _).trans (add_le_add (norm_spin _ _ _) (norm_register _)))
  have hf := free_herm (α:=α) (n:=n) η
  have h₁ : 1 ≤ Real.sqrt (n+1:ℕ) := Real.one_le_sqrt.mpr (by norm_cast; omega)
  have hl := (le_abs_self _).trans (deviation_diff (free η α n) β
    (D (n+1) - ((↑(n+1:ℕ):ℂ)*z) • 1) (corrected R D z Y (n+1)) hf)
  rw [deviation_scalar β hf,deviation_sub_comm _ _ _ _ hf,
    show corrected R D z Y (n+1) - (D (n+1) - ((↑(n+1:ℕ):ℂ)*z) • 1) = W by
      rw [corrected,smul_smul,add_sub_cancel_left]] at hl
  nlinarith [hs n,norm_nonneg Y]

lemma deviation_perturbed {i : Fin (n+1)} {X : Joint α d (n+1)} {B : ℝ}
    (h : Perturbation i X B) (A : Joint α d (n+1)) :
    deviation (free η α n + X) β A ≤ Real.sqrt (comparison η β B) * deviation (free η α n) β A := by
  refine deviation_map β (free_herm η) (h.hermitian η) LinearMap.id rfl (fun M => ?_) A
  rw [← Real.sqrt_mul (comparison_nonneg η β B)]
  exact Real.sqrt_le_sqrt (h.compare η β M)

end Kpz.Ballistic
