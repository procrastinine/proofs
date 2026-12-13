module

public import Squeezing.WardHS
public import Squeezing.VelocityClipping

@[expose] public section

/-!
# The positive square root of the Gibbs density

A diagonalization gives the eigenvalues, positivity, normalization,
and a Hilbert–Schmidt representation of the thermal norm.
-/

noncomputable section
namespace Squeezing.Ward
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  QuarticThermal.Distance Velocity NormedSpace
open scoped InnerProductSpace

variable {N : ℕ} {H A B : Op N} {β : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

def gibbsRoot (H : Op N) (β : ℝ) : Op N :=
  (Real.sqrt (basisTrace (exp ((-β:ℂ) • H))).re : ℂ)⁻¹ • exp (((-β/2:ℝ):ℂ) • H)

theorem gibbs_partition (he : ∀ i, H (b i) = (E i:ℂ) • b i) (β : ℝ) :
    basisTrace (exp ((-β:ℂ) • H)) = (partition E β:ℂ) := by
  rw [trace_basis _ b,partition,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show exp ((-β:ℂ) • H) = expo H (-β:ℂ) from rfl,←Complex.ofReal_neg,expo_level (he i),inner_smul_right,
    inner_self_eq_norm_sq_to_K,b.norm_eq_one]
  simp [boltzmann]

theorem root_level (he : ∀ i, H (b i) = (E i:ℂ) • b i) (β : ℝ) (i : ι) :
    gibbsRoot H β (b i) = (Real.sqrt (law E β i):ℂ) • b i := by
  rw [gibbsRoot,gibbs_partition he,Complex.ofReal_re,smul_apply,
    show exp (((-β/2:ℝ):ℂ) • H) = expo H ((-β/2:ℝ):ℂ) from rfl,expo_level (he i),smul_smul,law,boltzmann,Real.sqrt_div (Real.exp_pos _).le,
    ←Real.exp_half,Complex.ofReal_div,
    show -β/2*E i = -β*E i/2 by ring,div_eq_mul_inv (a:=(Real.exp (-β*E i/2):ℂ)),mul_comm]

theorem root_sq (h : H.toLinearMap.IsSymmetric) :
    gibbsRoot H β * gibbsRoot H β =
      (basisTrace (exp ((-β:ℂ) • H)))⁻¹ • exp ((-β:ℂ) • H) := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  apply on_basis b
  intro i
  rw [mul_apply_eq_comp,root_level he,map_smul,root_level he,smul_smul,←sq,
    ←Complex.ofReal_pow,Real.sq_sqrt (law_pos _ _ _).le,gibbs_partition he,
    smul_apply,show exp ((-β:ℂ) • H) = expo H (-β:ℂ) from rfl,←Complex.ofReal_neg,expo_level (he i),smul_smul]
  rw [law,boltzmann,Complex.ofReal_div,div_eq_mul_inv,mul_comm]

theorem root_symmetric (h : H.toLinearMap.IsSymmetric) :
    (gibbsRoot H β).toLinearMap.IsSymmetric := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  have heq : gibbsRoot H β = spectral b (fun i => Real.sqrt (law E β i)) :=
    on_basis b (fun i => (root_level he β i).trans (spectral_level b (fun j => Real.sqrt (law E β j)) i).symm)
  rw [heq]
  exact fun v w => (spectral_move _ _ v w).symm

theorem root_star (h : H.toLinearMap.IsSymmetric) :
    star (gibbsRoot H β) = gibbsRoot H β :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (root_symmetric h)

theorem root_nonneg (h : H.toLinearMap.IsSymmetric) (v : Space N) :
    0 ≤ expval (gibbsRoot H β) v := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  rw [diagonal_form _ b _ (root_level he β)]
  positivity

theorem root_commutes (hc : Commute H A) (β : ℝ) : Commute (gibbsRoot H β) A :=
  HybridQuench.commute_scalar (HybridQuench.commute_scalar hc _).exp_left _

theorem thermal_root (h : H.toLinearMap.IsSymmetric) :
    thermal H A β = hs (A * gibbsRoot H β) := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  apply (sq_eq_sq₀ thermal_nonneg hs_nonneg).mp
  rw [thermal_basis he,hs_basis b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,root_level he,map_smul,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (law_pos _ _ _).le]

theorem root_unit (h : H.toLinearMap.IsSymmetric) : hs (gibbsRoot H β) = 1 := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  apply (sq_eq_sq₀ hs_nonneg zero_le_one).mp
  rw [hs_basis b,one_pow,←sum_law E β]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [root_level he,norm_smul,b.norm_eq_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (law_pos _ _ _).le]

theorem thermal_right (h : H.toLinearMap.IsSymmetric) :
    thermal H (A*B) β ≤ ‖B‖ * thermal H A β + ‖A‖ * hs (comm B (gibbsRoot H β)) := by
  have hm : A*B*gibbsRoot H β =
      A*gibbsRoot H β*B + A*comm B (gibbsRoot H β) := by
    change A*B*gibbsRoot H β = A*gibbsRoot H β*B + A*(B*gibbsRoot H β-gibbsRoot H β*B)
    rw [mul_sub,mul_assoc,mul_assoc,add_sub_cancel]
  rw [thermal_root h,thermal_root h,hm]
  exact hs_add.trans (add_le_add hs_mul_right hs_mul_left)

end Squeezing.Ward
