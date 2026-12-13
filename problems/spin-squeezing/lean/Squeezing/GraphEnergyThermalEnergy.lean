module

public import Squeezing.GraphEnergyThermalPressure
public import Squeezing.FieldGroundAligned

@[expose] public section

/-!
# The thermal energy above the polarized product

At any fixed inverse temperature this difference is extensive when the error
in the form estimate is subextensive. We also keep a quantitative bound for
the inverse temperature at a finite-volume crossing.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open QuarticThermal.Distance GraphDynamics
variable {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {H : Op N} {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

def dilute (x : ℝ) := Real.log (1+Real.exp (-x))

theorem dilute_positive (x : ℝ) : 0 < dilute x := Real.log_pos (by linarith [Real.exp_pos (-x)])

theorem dilute_decreasing : StrictAnti dilute := by
  intro x y h
  exact Real.log_lt_log (by positivity) (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg h)) _)

theorem dilute_upper (x : ℝ) : dilute x ≤ Real.exp (-x) := by
  unfold dilute
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; exact le_rfl)

theorem dilute_lower {x : ℝ} (h : 0 ≤ x) : Real.exp (-x)/2 ≤ dilute x := by
  have hn := Real.exp_pos (-x)
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  have hp : 0 < 1+Real.exp (-x) := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hm := mul_le_mul_of_nonneg_right hl hp.le
  rw [sub_mul _ (1:ℝ),inv_mul_cancel₀ hp.ne'] at hm
  have hd := dilute_positive x
  unfold dilute at hd ⊢
  linarith only [hm,mul_le_mul_of_nonneg_left hu hd.le]

theorem deficit_plus (N : ℕ) : expval (deficit N) (plusX N) = 0 := by
  rw [deficit_spectral,form_fixes _ (GraphSpin.P_plusX N)]
  simp [eigen]

theorem axial_plus (N : ℕ) : expval ((jz N)^2) (plusX N) = N/4 := by
  rw [ChargeTorque.z_square]
  exact (FieldGround.saturated_moments (plusX_norm N) (FieldGround.aligned_mean N)).2.2.2

namespace Control
variable {c C u R w β γ : ℝ} (h : Control H c C u R w)
include h

theorem log_upper (he : ∀ i, H (b i) = (E i:ℂ) • b i) (hβ : 0 ≤ β) :
    Real.log (partition E β) + β*w ≤
      (N:ℝ)*dilute (β*c/2) + Real.log (N+1) + β*R := by
  have hl := Real.log_le_log (partition_pos E β) (h.pressure_upper he hβ)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow] at hl
  unfold dilute
  linarith only [hl]

theorem log_lower (he : ∀ i, H (b i) = (E i:ℂ) • b i) (hβ : 0 ≤ β) :
    (N:ℝ)*dilute (2*(β*C)) - Real.log (N+1) - β*(u/N+R) ≤
      Real.log (partition E β) + β*w := by
  have hl := Real.log_le_log (by positivity) (h.pressure_lower he hβ)
  rw [Real.log_mul (by positivity) (partition_pos E β).ne',
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow] at hl
  unfold dilute
  linarith only [hl]

theorem polarized :
    expval H (plusX N) - w ≤ R+u/4 := by
  have hu := h.upper _ (plusX_norm N)
  rw [deficit_plus,axial_plus] at hu
  have hs : 0 < (N:ℝ) := by exact_mod_cast h.size
  rw [mul_zero,zero_add,show u/(N:ℝ)*(N/4) = u/4 by field_simp] at hu
  linarith only [hu]

theorem separation (hβ : 0 ≤ β) (hγ : β ≤ γ) :
    (N:ℝ)*(dilute (2*(β*C)) - dilute (γ*c/2)) - 2*Real.log (N+1) - γ*(2*R+u) ≤
      (γ-β)*(gibbs H H β - expval H (plusX N)) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h.symmetric
  let : NeZero (2 ^ N) := ⟨by positivity⟩
  have hN : (1:ℝ) ≤ N := by exact_mod_cast h.size
  have hl := div_le_self h.axial.le hN
  linarith only [h.log_lower he hβ,h.log_upper he (hβ.trans hγ),pressure_difference he β γ,
    mul_le_mul_of_nonneg_left h.polarized (sub_nonneg.mpr hγ),
    mul_le_mul_of_nonneg_left hl hβ,mul_le_mul_of_nonneg_right hγ h.axial.le]

theorem cooling_finite {t : ℝ} (ht : 0 ≤ t) (hβ : β ≤ t)
    (hm : gibbs H H β ≤ expval H (plusX N)) (hγ : t ≤ γ) :
    (N:ℝ)*Real.exp (-(2*(t*C)))/2 ≤
      N*Real.exp (-(γ*c/2)) + 2*Real.log (N+1) + γ*(2*R+u) := by
  have hu := (energy_antitone h.symmetric hβ).trans hm
  linarith only [h.separation ht hγ,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hγ) (sub_nonpos.mpr hu),
    mul_le_mul_of_nonneg_left (dilute_lower (mul_nonneg (by norm_num : (0:ℝ)≤2)
      (mul_nonneg ht h.bound))) (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left (dilute_upper (γ*c/2)) (Nat.cast_nonneg N)]

end Control

def overhead (N : ℕ) (c u R : ℝ) :=
  1 + 2*Real.log (N+1) + 2*Real.log (N+1)/c*(2*R+u)

theorem cutoff (N : ℕ) {c : ℝ} (hc : 0 < c) :
    (N:ℝ)*Real.exp (-(2*Real.log (N+1)/c*c/2)) ≤ 1 := by
  rw [div_mul_cancel₀ _ hc.ne',mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_neg,Real.exp_log (by positivity),←div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr (by linarith)

/-- Any positive inverse temperature with at most the energy of the
polarized product grows at least logarithmically when R/N is bounded
by a negative power of N. -/
theorem Control.log_cooling {c C u R w β : ℝ} (h : Control H c C u R w) (hβ : 0 ≤ β)
    (hm : gibbs H H β ≤ expval H (plusX N)) :
    Real.log N - Real.log (2*overhead N c u R) ≤ 2*β*max C c := by
  have hc := h.positive
  have hn : (0:ℝ)<N := by exact_mod_cast h.size
  have hu := h.axial
  have hr := h.radius
  have hl := Real.log_nonneg (by linarith : (1:ℝ) ≤ N+1)
  have hd : 1 ≤ overhead N c u R := by
    unfold overhead
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hd' : 0 < overhead N c u R := by linarith
  let γ := 2*Real.log (N+1)/c
  have hs : (N:ℝ)*Real.exp (-(2*β*max C c)) ≤ 2*overhead N c u R := by
    rcases le_total β γ with hγ | hγ
    · have hx : 2*(β*C) ≤ 2*β*max C c := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx)) hn.le
      have h₂ := h.cooling_finite hβ le_rfl hm hγ
      unfold overhead
      dsimp [γ] at h₂
      linarith only [h₁,h₂,cutoff N hc]
    have hx : γ*c/2 ≤ 2*β*max C c := by
      linarith only [mul_le_mul_of_nonneg_right hγ hc.le,
        mul_le_mul_of_nonneg_left (le_max_right C c) hβ, mul_nonneg hβ hc.le]
    have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx)) hn.le
    dsimp [γ] at h₁
    linarith only [h₁,cutoff N hc,hd]
  have hlog := Real.log_le_log (by positivity) hs
  rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith only [hlog]

end Squeezing.GraphEnergy.Thermal
