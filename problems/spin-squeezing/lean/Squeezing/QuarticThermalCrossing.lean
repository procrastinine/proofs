module

public import Squeezing.QuarticThermalEnergy
public import Squeezing.QuarticThermalFlux

@[expose] public section

/-!
# Thermal matching from a total-spin energy bound

A total-spin energy bound and the easy-plane inequality give the lower
bound on planar order at a crossing. For the upper temperature endpoint,
keeping the finite-size correction in the polarized energy compensates
for the exponentially small binomial tail.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators Exchange HybridCasimir HybridGibbs Conjecture Axial
open GuardHilbert GibbsSymmetry
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {D : ℝ}

theorem casimir_nonneg (v : Space N) : 0 ≤ expval (casimir N) v := by
  have hs (A : Op N) (ha : A.toLinearMap.IsSymmetric) : 0 ≤ expval (A^2) v := by
    have he : ⟪A v,A v⟫_ℂ = ⟪v,A (A v)⟫_ℂ := ha v (A v)
    change 0 ≤ (⟪v,A (A v)⟫_ℂ).re
    rw [←he]
    exact inner_self_nonneg (𝕜:=ℂ)
  have hz : (jz N).toLinearMap.IsSymmetric := (spin_ladder N).symmetric
  rw [casimir,form_add,form_add]
  exact add_nonneg (add_nonneg (hs _ jx_symmetric) (hs _ (transverse_symmetric 1 0))) (hs _ hz)

/-- The operator assumptions needed for the energy crossing. In particular,
the extra anisotropy need only obey a bound on its quadratic form. -/
structure Bounds (H : Op N) (D : ℝ) : Prop where
  symm : H.toLinearMap.IsSymmetric
  axial : Commute H (jz N)
  width : ∀ v : Space N, ‖v‖ = 1 →
    -(N:ℝ)/16 - expval (casimir N) v/N ≤ expval H v ∧ expval H v ≤ (2*D+1)*N
  plane : ∀ β : ℝ, 0 ≤ β → 2 * gibbs H ((jz N)^2) β ≤ gibbs H (planar N) β

namespace Bounds

variable (h : Bounds H D)

include h

theorem full_width (hN : 0 < N) (hD : 0 ≤ D) (v : Space N) (hv : ‖v‖=1) :
    -((2*D+1)*N) ≤ expval H v ∧ expval H v ≤ (2*D+1)*N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : expval (casimir N) v/N ≤ ((N:ℝ)+2)/4 := by
    rw [div_le_iff₀ hp]
    linarith only [HybridCap.casimir_upper v hv]
  have hw := h.width v hv
  exact ⟨by linarith [mul_nonneg hD hp.le],hw.2⟩

theorem lower (β : ℝ) :
    -(N:ℝ)/16 - gibbs H (casimir N) β/N ≤ gibbs H H β := by
  have hb := gibbs_form_le H (((-1:ℝ):ℂ) • H) (casimir N) h.symm β (1/N) (N/16)
    (fun v hv => by
      rw [CollectiveTraces.expval_rsmul,div_mul_eq_mul_div,one_mul]
      linarith only [(h.width v hv).1])
  rw [gibbs_smul,div_mul_eq_mul_div,one_mul] at hb
  linarith

theorem plane_controls_total {β : ℝ} (hβ : 0 ≤ β) :
    gibbs H (casimir N) β ≤ (3/2) * gibbs H (planar N) β := by
  change gibbs H (planar N+(jz N)^2) β ≤ _
  rw [gibbs_add]
  linarith only [h.plane β hβ]

theorem order (hN : 0 < N) {β : ℝ} (hβ : 0 ≤ β)
    (he : gibbs H H β ≤ -(N:ℝ)/4) :
    (N:ℝ)^2/8 ≤ gibbs H (planar N) β := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hc : 3*(N:ℝ)/16 ≤ gibbs H (casimir N) β/N := by linarith only [h.lower β,he]
  linarith only [(le_div_iff₀ hp).mp hc,h.plane_controls_total hβ]

omit h in
theorem tail_correction (hN : 256 ≤ N) {x : ℝ} (hx : x ≤ N/32) :
    (N:ℝ) * Real.exp (x-N/8) ≤ 1/8 := by
  have hn : (256:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 256 ≤ Real.exp (-(x-N/8)/2) := by
    calc
      256 = (2:ℝ)^8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) 8
      _ = Real.exp 8 := by rw [←Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h₂ : (N:ℝ)/32 ≤ Real.exp (-(x-N/8)/2) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le
  rw [←Real.exp_add,show -(x-N/8)/2 + -(x-N/8)/2 = -(x-N/8) by ring,
    Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at h₃
  linarith

theorem hot (hN : 256 ≤ N) (hD : 0 ≤ D) :
    -(N:ℝ)/4 - 3/16 ≤ gibbs H H (Polarized.hot D) := by
  let β := Polarized.hot D
  have hβ : 0 < β := Polarized.hot_positive hD
  have hn : 0 < N := by omega
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hw : β*((2*D+1)*N - -((2*D+1)*N)) ≤ N/32 := by
    dsimp [β,Polarized.hot]
    rw [sub_neg_eq_add,←two_mul]
    field_simp
    norm_num
  have hx := ThermalTail.gibbs_tail H h.symm β hβ.le (h.full_width hn hD)
  have hc := tail_correction hN hw
  have hP : gibbs H (planar N) β ≤ (N:ℝ)^2/8 + N/8 := by
    rw [planar_twice H h.axial β]
    linarith only [hx,mul_le_mul_of_nonneg_left hc hp.le]
  have hC : gibbs H (casimir N) β/N ≤ 3*(N:ℝ)/16 + 3/16 := by
    rw [div_le_iff₀ hp]
    linarith only [h.plane_controls_total hβ.le,hP]
  change _ ≤ gibbs H H β
  linarith only [h.lower β,hC]

/-- Existence of an exactly energy-matched Gibbs state in a fixed compact
interval of positive inverse temperatures. -/
theorem crossing (hN : 256 ≤ N) (hD : 0 ≤ D)
    (hp : expval H (plusX N) ≤ -(N:ℝ)/4 - 3/16)
    (hc : gibbs H H 64 ≤ expval H (plusX N)) :
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β := by
  have hd : Polarized.hot D ≤ 64 := by
    rw [Polarized.hot,div_le_iff₀ (by positivity : 0 < 64*(2*D+1))]
    linarith
  have he : expval H (plusX N) ∈ Set.Icc (gibbs H H 64) (gibbs H H (Polarized.hot D)) :=
    ⟨hc,hp.trans (h.hot hN hD)⟩
  obtain ⟨β,hβ,hE⟩ := intermediate_value_Icc' hd
    (GibbsContinuity.energy H h.symm).continuousOn he
  have hb : 0 ≤ β := (Polarized.hot_positive hD).le.trans hβ.1
  exact ⟨β,hβ,hE,h.order (by omega) hb (by linarith)⟩

end Bounds
end Squeezing.QuarticThermal
