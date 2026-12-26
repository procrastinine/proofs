import Kpz.ThermalOrder.BoundaryDerivative

/-!
# Strict positivity of the end response

A scalar shift of a charge leaves its connected correlations unchanged.
Subtracting the normalized trace therefore reduces the positivity
question to the coercivity estimate for traceless charges.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalOrder

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ p q : One d}

namespace Boundary

theorem chi_shift (hψ : Admissible η ψ) (β : ℝ) (q p : One d) (a b : ℂ) :
    chi hψ β (q - a • 1) (p - b • 1) = chi hψ β q p := by
  let G := GibbsLimit.polar η β hψ.conserved hψ.herm
  unfold chi covariance₀
  refine tsum_congr fun x => congrArg Complex.re ?_
  refine tendsto_nhds_unique ((G.limit (spinDensity (q-a•1))
    (Kpz.ThermalTransport.translate x (spinDensity (p-b•1))) 0).congr' ?_)
    (G.limit (spinDensity q) (Kpz.ThermalTransport.translate x (spinDensity p)) 0)
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  obtain ⟨j,hj,he⟩ := inBox_spin_at (p-b•1) x n hn
  obtain ⟨k,hk,hf⟩ := inBox_spin_at p x n hn
  have hs : k = j := Fin.ext (by unfold offset at hj hk; omega)
  subst k
  rw [he,hf,inBox_spin,inBox_spin]
  simp only [covariance,connected,loc_sub,Kpz.Lax.loc_smul,loc_one,
    conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,gibbs_sub,gibbs_smul,gibbs_one _ _ (hψ.exponent β _)]
  ring

theorem chi_scalar (hψ : Admissible η ψ) (β : ℝ) (q : One d) (a : ℂ) :
    chi hψ β q (a • 1) = 0 := by
  have h := chi_shift hψ β q (a•1) 0 a
  rw [zero_smul,sub_zero,sub_self] at h
  rw [← h]
  let G := GibbsLimit.polar η β hψ.conserved hψ.herm
  unfold chi covariance₀
  refine (tsum_congr (g:=fun _ : ℤ => (0:ℝ)) fun x => ?_).trans tsum_zero
  have he : G.Q (spinDensity q) (Kpz.ThermalTransport.translate x (spinDensity 0)) = 0 := by
    apply tendsto_nhds_unique (G.limit _ _ 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop x.natAbs] with n hn
    obtain ⟨j,hj,hj'⟩ := inBox_spin_at (0 : One d) x n hn
    rw [hj',Kpz.Lax.loc_zero,covariance,connected,Matrix.mul_zero,gibbs_zero_matrix,mul_zero,sub_zero]
  exact congrArg Complex.re he

theorem chi_positive (hψ : Admissible η ψ) (β : ℝ)
    (hne : ∀ a : ℂ, q ≠ a • 1) : 0 < chi hψ β q q := by
  let a := trace q / (d:ℂ)
  have ht : trace (q-a•1) = 0 := by
    rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,
      div_mul_cancel₀ _ (NeZero.ne (d:ℂ)),sub_self]
  rw [← chi_shift hψ β q q a a]
  exact (GibbsLimit.polar η β hψ.conserved hψ.herm).susceptibility_positive _
    ht (sub_ne_zero.mpr (hne a))

theorem integrated_positive (hψ : Admissible η ψ) (hq : Admissible η q) (hc : Commute q ψ)
    (hne : ∀ a : ℂ, q ≠ a • 1) (β : ℝ) : 0 < ∫ v in (0:ℝ)..1, chi hψ (v*β) q q := by
  have hi := (integrated_derivative hψ hq hc hq.herm β).1
  have hh (v : ℝ) := chi_positive hψ (v*β) hne
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun v => (hh v).le) hi]
  have h : Function.support (fun v => chi hψ (v*β) q q) = Set.univ :=
    Set.eq_univ_of_forall fun v => (hh v).ne'
  rw [h,Set.univ_inter,Real.volume_Ioc]
  norm_num

end Boundary

end Kpz.ThermalOrder
