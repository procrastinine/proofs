module

public import Squeezing.VelocityStationary
public import Squeezing.VelocityLimit

@[expose] public section

/-!
# Uniform thermal control along the Heisenberg evolution

The energy change of a velocity has the same thermal norm as the next
derivative. Thus the assumptions needed for multiplication on either side
follow from weighted locality alone at any positive inverse temperature.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture Mixed
open scoped InnerProductSpace

variable {N k : ℕ} {H B D : Op N} {β R K C L t : ℝ}

theorem translate_symmetric (s : B.toLinearMap.IsSymmetric) :
    (translate H B t).toLinearMap.IsSymmetric := by
  have hs : star B = B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr s
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (translate H B t) = _
  rw [translate,star_mul,star_mul,star_star,hs,mul_assoc]

theorem translate_zero : translate H B 0 = B := by
  have hu : propagator H 0 = 1 := by
    rw [propagator,Complex.ofReal_zero,mul_zero]
    exact expo_zero H
  rw [translate,hu,star_one,one_mul,mul_one]

theorem translate_smul (H B : Op N) (t : ℝ) (z : ℂ) :
    translate H (z • B) t = z • translate H B t := by
  rw [translate,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,translate]

theorem translate_sub (H A B : Op N) (t : ℝ) :
    translate H (A-B) t = translate H A t - translate H B t := by
  rw [translate,mul_sub,sub_mul,translate,translate]

theorem translate_mul (h : H.toLinearMap.IsSymmetric) (A B : Op N) (t : ℝ) :
    translate H (A*B) t = translate H A t * translate H B t := by
  have hu := (Unitary.mem_iff.mp (propagator_unitary h t)).2
  simp only [translate,mul_assoc]
  rw [←mul_assoc (propagator H t) (star (propagator H t)),hu,one_mul]

theorem translate_star (H B : Op N) (t : ℝ) :
    translate H (star B) t = star (translate H B t) := by
  rw [translate,translate,star_mul,star_mul,star_star,mul_assoc]

theorem translate_thermal (h : H.toLinearMap.IsSymmetric) :
    thermal H (translate H B t) β = thermal H B β := by
  rw [thermal,←translate_star,←translate_mul h,stationary h,thermal]

theorem translate_norm (h : H.toLinearMap.IsSymmetric) : ‖translate H B t‖ ≤ ‖B‖ := by
  have hu : ‖propagator H t‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hm : propagator H t = turn H t := by
      rw [propagator,turn,expo,neg_mul,mul_comm Complex.I]
    rw [hm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_norm h t _).le
  have hs : ‖star (propagator H t)‖ ≤ 1 := (norm_star (propagator H t)).le.trans hu
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) hu (norm_nonneg _)
      (by positivity)).trans_eq ?_)
  rw [one_mul,mul_one]

theorem comm_translate (h : H.toLinearMap.IsSymmetric) (B : Op N) (t : ℝ) :
    comm H (translate H B t) = translate H (comm H B) t := by
  have hs : star H = H := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h
  have hc := propagator_commutes (Commute.refl H) t
  have hc' : Commute (star (propagator H t)) H := Commute.star_left (by rw [hs]; exact hc)
  change H*translate H B t-translate H B t*H = translate H (H*B-B*H) t
  rw [translate_sub]
  simp only [translate,mul_assoc]
  rw [←mul_assoc H (star _),hc'.symm.eq,hc.eq,mul_assoc]

theorem next (h : H.toLinearMap.IsSymmetric) (B : Op N) (t : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (translate H B) t =
      Complex.I • comm H (iteratedDeriv n (translate H B) t) := by
  rw [iterated h,iterated h,comm_translate h,derivative,translate_smul]

theorem iterated_symmetric (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (n : ℕ) (t : ℝ) :
    (iteratedDeriv n (translate H B) t).toLinearMap.IsSymmetric := by
  rw [iterated h]
  exact translate_symmetric (derivative_hermitian h s n)

theorem gaussian_thermal (h : H.toLinearMap.IsSymmetric) (s : D.toLinearMap.IsSymmetric)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2)) :
    thermal H D β ≤ Real.sqrt (4 * Real.exp L) := by
  obtain ⟨b,d,hd⟩ := eigenbasis _ s
  have hd' : D = spectral b d := on_basis b (fun i => (hd i).trans (spectral_level _ _ _).symm)
  have heq : thermal H D β ^ 2 = gibbs H (absoluteMoment b d 2) β := by
    obtain ⟨a,E,he⟩ := eigenbasis _ h
    rw [thermal_basis he,gibbs_basis he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd',spectral_sq,absoluteMoment,diagonal_form _ b _ (spectral_level _ _)]
    simp only [sq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [heq]
  simpa only [show (2:ℝ)*(Nat.factorial 2:ℝ)=4 by norm_num] using moment_of_gaussian h hd hg 2

theorem derivativeCost_pos (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β) (n : ℕ) :
    0 < derivativeCost k K C β n :=
  cost_pos _ a.positive ((derivative_fluctuation a f hr n).positive hr) hβ

theorem iterated_thermal (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β) (n : ℕ) (t : ℝ) :
    thermal H (iteratedDeriv (n+1) (translate H B) t) β ≤
      Real.sqrt (4 * Real.exp (derivativeCost k K C β n)) :=
  gaussian_thermal h (iterated_symmetric h s _ _) (iterated_gaussian h s a f hr hβ n t)

theorem iterated_energy (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β) (n : ℕ) (t : ℝ) :
    thermal H (comm H (iteratedDeriv n (translate H B) t)) β ≤
      Real.sqrt (4 * Real.exp (derivativeCost k K C β n)) := by
  have ht := iterated_thermal h s a f hr hβ n t
  rw [next h,thermal_smul h,Complex.norm_I,one_mul] at ht
  exact ht

theorem iterated_multiplier (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β) (n : ℕ) (t : ℝ) :
    Multiplier H (iteratedDeriv (n+1) (translate H B) t) β
      (1 + 4 * projectionCost β (derivativeCost k K C β n)) :=
  .of_gaussian h (iterated_symmetric h s _ _) (iterated_gaussian h s a f hr hβ n t)
    hβ (derivativeCost_pos a f hr hβ n)

end Squeezing.Velocity
