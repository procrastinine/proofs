module

public import Squeezing.WaveLocalizationStable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# Linear stability from a conserved nonnegative energy
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

open scoped InnerProductSpace
open NormedSpace

variable {ι : Type*} [Fintype ι] {A B J : Operator ι} {L t : ℝ}

theorem wave_derivative (A : Operator ι) (v : Vectors ι) (t : ℝ) :
    HasDerivAt (fun s => wave A s v) (A (wave A t v)) t :=
  (ContinuousLinearMap.apply ℝ (Vectors ι) v).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)

theorem energy_conserved (h : B.IsPositive) (ha : ∀ v, ⟪B v,A v⟫_ℝ = 0)
    (v : Vectors ι) (t : ℝ) :
    ⟪B (wave A t v),wave A t v⟫_ℝ = ⟪B v,v⟫_ℝ := by
  have hd (s : ℝ) :
      HasDerivAt (fun u => ⟪B (wave A u v),wave A u v⟫_ℝ) 0 s := by
    have hv := wave_derivative A v s
    have hh := HasDerivAt.inner ℝ (B.hasFDerivAt.comp_hasDerivAt s hv) hv
    have he (u) : ⟪B u,A u⟫_ℝ + ⟪B (A u),u⟫_ℝ = 0 := by
      rw [ha,h.inner_left_eq_inner_right,real_inner_comm,ha,zero_add]
    simp only [Function.comp_apply,he] at hh
    exact hh
  have hh := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simpa only [wave_zero,one_apply_eq_self] using hh

theorem energy_upper (hL : ‖B‖ ≤ L) (v : Vectors ι) :
    ⟪B v,v⟫_ℝ ≤ L*‖v‖^2 := by
  rw [sq,←mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _))

theorem energy_coercive (h : B.IsPositive) (hL : ‖B‖ ≤ L) (hp : 0 < L)
    (v : Vectors ι) : ‖B v‖^2 ≤ L*⟪B v,v⟫_ℝ := by
  have hh : 0 ≤ ⟪B (L • v-B v),L • v-B v⟫_ℝ :=
    h.inner_nonneg_left _
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,h.inner_left_eq_inner_right (B v) v,real_inner_self_eq_norm_sq] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,energy_upper hL (B v)]

theorem velocity_bound (h : B.IsPositive) (ha : ∀ v, ⟪B v,A v⟫_ℝ = 0)
    (hb : ∀ v, ‖A v‖ ≤ ‖B v‖) (hL : ‖B‖ ≤ L) (hp : 0 < L)
    (v : Vectors ι) (t : ℝ) : ‖A (wave A t v)‖ ≤ L*‖v‖ := by
  apply (hb _).trans
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq L,mul_assoc]
  apply (energy_coercive h hL hp _).trans
  rw [energy_conserved h ha]
  exact mul_le_mul_of_nonneg_left (energy_upper hL v) hp.le

/-- Zero eigenvalues of the energy matrix are allowed. -/
theorem energy_stability (h : B.IsPositive) (ha : ∀ v, ⟪B v,A v⟫_ℝ = 0)
    (hb : ∀ v, ‖A v‖ ≤ ‖B v‖) (hL : ‖B‖ ≤ L) (hp : 0 < L) (ht : 0 ≤ t) :
    ‖wave A t‖ ≤ 1+L*t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=t) (f:=fun s => wave A s v) (f':=fun s => A (wave A s v))
    (fun s _ => (wave_derivative A v s).hasDerivWithinAt)
    (fun s _ => velocity_bound h ha hb hL hp v s) t (Set.right_mem_Icc.mpr ht)
  rw [wave_zero,one_apply_eq_self,sub_zero] at hh
  linarith only [hh,norm_sub_norm_le (wave A t v) v]

theorem hamiltonian_stability (h : B.IsPositive) (hJ : ∀ v, ⟪v,J v⟫_ℝ = 0)
    (hj : ∀ v, ‖J v‖ ≤ ‖v‖) (hL : ‖B‖ ≤ L) (hp : 0 < L) (ht : 0 ≤ t) :
    ‖wave (J*B) t‖ ≤ 1+L*t :=
  energy_stability h (fun v => hJ (B v)) (fun v => hj (B v)) hL hp ht

variable [PseudoMetricSpace ι] {C d σ K δ : ℝ}

theorem hamiltonian_localization (g : Growth ι C d) (h : B.IsPositive)
    (hJ : ∀ v, ⟪v,J v⟫_ℝ = 0) (hj : ∀ v, ‖J v‖ ≤ ‖v‖)
    (hL : ‖B‖ ≤ L) (hp : 0 < L) (ha : Decay (J*B) K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ) (ht : 0 ≤ t) :
    DiffuseSpin.Schur (fun i j => |entry (wave (J*B) t) i j|)
      (prefactor C d σ δ K (1+L) * (1+t)^(1+d/δ)) := by
  apply localization g ha hk hδ hu hs (by positivity) _ ht
  intro u hu'
  apply (hamiltonian_stability h hJ hj hL hp hu').trans
  linarith only [hp,hu']

end Squeezing.WaveLocalization
