module

public import Squeezing.GraphCostTransfer
public import Squeezing.VelocityPath
public import Squeezing.LayerEvolution
public import Squeezing.Parity

@[expose] public section

/-!
# An initially polarized pure state under the full Hamiltonian

The charge is conserved and the spin reflection fixes the initial vector.
Consequently the mean remains parallel to the initial direction and the
conserved variance is exactly N/4 at every time.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise Velocity Parity
open scoped InnerProductSpace

variable {N n : ℕ} {H A B : Op N}

def quench (H : Op N) (t : ℝ) := Mixed.projector (propagator H t (plusX N))

def ideal (N : ℕ) (a : ℝ) : Op N := ((a/(2*N):ℝ):ℂ) • jz N^2

theorem axial_symmetric (N : ℕ) : (jz N).toLinearMap.IsSymmetric := by
  rw [←PathQuench.transverse_z]
  exact fun v w => transverse_symmetric 0 1 v w

theorem conjugate_symmetric (N : ℕ) : (jy N).toLinearMap.IsSymmetric :=
  fun v w => transverse_symmetric 1 0 v w

theorem ideal_symmetric (N : ℕ) (a : ℝ) : (ideal N a).toLinearMap.IsSymmetric := by
  have hs : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (axial_symmetric _)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (ideal N a) = _
  rw [ideal,star_smul,star_pow,hs,Complex.star_def,Complex.conj_ofReal]

theorem ideal_charge (N : ℕ) (a : ℝ) : Commute (ideal N a) (jz N) :=
  HybridQuench.commute_scalar ((Commute.refl _).pow_left 2) _

theorem initial (N : ℕ) : Mixed.projector (plusX N) = state N 1 0 := by
  rw [←dephase_initial,Layer.dephase_identity]

theorem ideal_quench (n : ℕ) (a t : ℝ) :
    quench (ideal (n+2) a) t = state (n+2) 1 (a*t/2/particles n) := by
  have he : propagator (ideal (n+2) a) t = twist (n+2) (a*t/2/particles n) := by
    rw [ideal,twist,propagator,propagator,smul_smul]
    congr 2
    rw [show a*t/2/particles n = t*(a/(2*((n+2:ℕ):ℝ))) by
      rw [particles]; push_cast; field_simp,Complex.ofReal_mul,mul_assoc]
  rw [quench,←evolve_projector,he,initial,twist_product]

theorem state_moments (n : ℕ) (x : ℝ) :
    magnetization (state (n+2) 1 x) = polarization n 1 x ∧
    secondY (state (n+2) 1 x) = 1+Mixed.excess n 1 x ∧
    cross (state (n+2) 1 x) = Mixed.shear n 1 x ∧
    mean (state (n+2) 1 x) (jz (n+2)^2) = ((n+2:ℕ):ℝ)/4 := by
  have hw := signs (n+2) zero_le_one (le_refl 1)
  have hc (u v : ℝ) : mean (state (n+2) 1 x) ((transverse (n+2) u v)^2) =
      particles n/4*((1+Mixed.excess n 1 x)*u^2 + 2*Mixed.shear n 1 x*u*v + v^2) := by
    simpa only [Mixed.noise,mean_transverse,zero_pow (by decide : 2 ≠ 0),sub_zero,state]
      using hw.covariance x u v
  have h₀ := hc 1 0
  have h₁ := hc 1 1
  have h₂ := hc 0 1
  rw [transverse_square] at h₀ h₁ h₂
  rw [particles] at h₀ h₁ h₂
  refine ⟨?_,?_,?_,?_⟩
  · rw [magnetization,state,hw.mean_x,particles]
    push_cast
    field_simp
  · rw [secondY]
    push_cast
    field_simp
    linarith only [h₀]
  · rw [cross]
    push_cast
    field_simp
    linarith only [h₀,h₁,h₂]
  · push_cast
    linarith only [h₂]

theorem mean_translation (H A : Op N) (t : ℝ) :
    mean (quench H t) A = (⟪plusX N,translate H A t (plusX N)⟫_ℂ).re := by
  rw [mean,quench,projector_trace,translate]
  simp only [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem pair_translation (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    (B : Op N) (t : ℝ) :
    mean (quench H t) (A*B) =
      (⟪translate H A t (plusX N),translate H B t (plusX N)⟫_ℂ).re := by
  rw [mean_translation,translate_mul hH,mul_apply_eq_comp]
  exact congrArg Complex.re ((translate_symmetric hA) _ _).symm

theorem reflection (hp : ∀ v, allX N (H v) = H (allX N v)) (t : ℝ) :
    allX N (propagator H t (plusX N)) = propagator H t (plusX N) := by
  let U : Op N := (allX N).toLinearIsometry.toContinuousLinearMap
  have hc : Commute H U := ContinuousLinearMap.ext fun v => (hp v).symm
  have he := congrArg (fun A : Op N => A (plusX N)) (propagator_commutes hc t).symm.eq
  exact he

theorem transverse_zero (hp : ∀ v, allX N (H v) = H (allX N v)) (t u v : ℝ) :
    mean (quench H t) (transverse N u v) = 0 := by
  let ψ := propagator H t (plusX N)
  have hψ : allX N ψ = ψ := reflection hp t
  have hi := (allX N).inner_map_map ψ (transverse N u v ψ)
  rw [hψ,allX_transverse,hψ,inner_neg_right] at hi
  rw [mean,quench,projector_trace]
  exact congrArg Complex.re (neg_eq_self.mp hi) |>.trans Complex.zero_re

theorem conserved_axial {H : Op (n+2)} (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz (n+2))) (t : ℝ) :
    mean (quench H t) (jz (n+2)^2) = ((n+2:ℕ):ℝ)/4 := by
  rw [mean_translation,translate_unchanged hH (hc.pow_right 2)]
  have he := (state_moments n 0).2.2.2
  rwa [←initial,mean,projector_trace] at he

theorem quench_centered {H : Op (n+2)} (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz (n+2))) (hp : ∀ v, allX (n+2) (H v) = H (allX (n+2) v)) (t : ℝ) :
    Centered (quench H t) := by
  refine ⟨by omega,?_,?_,transverse_zero hp t 1 0,?_,conserved_axial hH hc t⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact InnerProductSpace.isPositive_rankOne_self _
  · have hu := (Unitary.mem_iff.mp (propagator_unitary hH t)).1
    rw [quench,←mul_one (Mixed.projector _),projector_trace,one_apply_eq_self,
      ←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
      ←mul_apply_eq_comp,hu,one_apply_eq_self,inner_self_eq_norm_sq_to_K,plusX_norm]
    norm_num
  rw [←PathQuench.transverse_z]
  exact transverse_zero hp t _ _

end Squeezing.GraphCost
