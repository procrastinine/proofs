module

public import Squeezing.RadiusMix

@[expose] public section

/-!
# Examples of contractions on averaging windows
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

def stiffness (Δ : ℝ) := 1 + |Δ| + (1-Δ)⁻¹

theorem stiffness_lo (h : Δ < 1) : 1 ≤ stiffness Δ := by
  unfold stiffness
  linarith only [abs_nonneg Δ,inv_nonneg.mpr (sub_nonneg.mpr h.le)]

theorem stiffness_abs (h : Δ < 1) : |Δ| ≤ stiffness Δ := by
  unfold stiffness
  linarith only [inv_nonneg.mpr (sub_nonneg.mpr h.le)]

theorem stiffness_gap (h : Δ < 1) : 1 ≤ stiffness Δ * (1-Δ) := by
  have hg := sub_pos.mpr h
  rw [stiffness,add_mul,inv_mul_cancel₀ hg.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem mix_id (f : Fin N → ℂ) (i : Fin N) : mix (1:Mat N) f i = f i := by
  simp [mix,Matrix.one_apply,apply_ite Complex.ofReal]

theorem identity_mixer (N : ℕ) (h : Δ < 1) : Mixer (1:Mat N) Δ (stiffness Δ) := by
  refine ⟨Matrix.isSymm_one,?_,?_,?_,stiffness_lo h,stiffness_abs h,h⟩
  · simp [Matrix.one_apply]
  · intro f
    simp only [mix_id,le_refl]
  · intro f
    have he (z : ℂ) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    simp only [mix_id,he]
    linarith only [mul_le_mul_of_nonneg_right (stiffness_gap h)
      (show 0 ≤ ∑ i, ‖f i‖^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem mix_contract (hs : B.IsSymm) (hn : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, ∑ j, B i j = 1) (f : Fin N → ℂ) :
    ∑ i, ‖mix B f i‖^2 ≤ ∑ i, ‖f i‖^2 := by
  have hc (j) : ∑ i, B i j = 1 := (Finset.sum_congr rfl fun i _ =>
    hs.apply j i).trans (hr j)
  refine le_trans (b:=∑ i, ∑ j, B i j * ‖f j‖^2) (Finset.sum_le_sum fun i _ => ?_) ?_
  · have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (B i j))
      (fun j => Real.sqrt (B i j) * ‖f j‖)
    simp only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (hn _ _),hr,one_mul] at h
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _ _)])
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hc,one_mul,le_refl]

theorem contraction_mix (hs : B.IsSymm) (hr : ∀ i, ∑ j, B i j = 1)
    (hc : ∀ f : Fin N → ℂ, ∑ i, ‖mix B f i‖^2 ≤ ∑ i, ‖f i‖^2)
    (h : |Δ| < 1) : Mixer B Δ (stiffness |Δ|) := by
  have hk := stiffness_lo h
  refine ⟨hs,hr,hc,?_,hk,h.le.trans hk,(le_abs_self _).trans_lt h⟩
  intro f
  let m := ∑ i, ‖f i‖^2
  let e := ∑ i, (⟪f i,mix B f i⟫_ℂ).re
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : |e| ≤ m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ i, (‖f i‖^2 + ‖mix B f i‖^2)/2) (Finset.sum_le_sum fun i _ =>
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)) ?_
    · linarith only [sq_nonneg (‖f i‖-‖mix B f i‖)]
    rw [←Finset.sum_div,Finset.sum_add_distrib]
    dsimp only [m]
    linarith only [hc f]
  have hl : (1 - |Δ|)*m ≤ m - Δ*e := by
    linarith only [(le_abs_self (Δ*e)).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left he (abs_nonneg _)))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hk))
  rw [←mul_assoc]
  exact le_mul_of_one_le_left hm (stiffness_gap h)

theorem stochastic_mixer (hs : B.IsSymm) (hn : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, ∑ j, B i j = 1) (h : |Δ| < 1) : Mixer B Δ (stiffness |Δ|) :=
  contraction_mix hs hr (mix_contract hs hn hr) h

end Squeezing.Radius
