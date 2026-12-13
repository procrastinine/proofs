module

public import Squeezing.RegularProfile

@[expose] public section

/-! # Contrast throughout the polarization experiment

The loss of X is one quarter of the summed squared lengths of one-site
flip differences. We estimate each difference in the binomial norm.
-/

noncomputable section
namespace Squeezing.RegularProfile
open ChainOperators Exchange GuardHilbert SpinBath ChargeWave
open scoped InnerProductSpace

variable {N : ℕ} {F : ℝ → ℝ} {b D t R g m : ℝ}

theorem flip_difference (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    (hm : |m| ≤ N/2) :
    ‖wave F t (m+1) - wave F t m‖ ≤ (R+2*g)/N * envelope N m := by
  have hp : 0 < (N:ℝ) := by positivity
  have hg' : 0 ≤ g := hg ▸ mul_nonneg h.nonneg ht
  let z := wave F t m * phase (-(g/N)) * phase (-(2*(g/N)*m))
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  have hx : ‖z-wave F t m‖ ≤ 2*g*envelope N m/N := by
    unfold z
    rw [mul_assoc,←phase_add,←mul_sub_one,norm_mul,wave_norm,one_mul]
    refine le_trans (show ‖phase (-(g/N) + -(2*(g/N)*m))-1‖ ≤
        |-(g/N) + -(2*(g/N)*m)| from Real.norm_exp_I_mul_ofReal_sub_one_le) ?_
    apply (abs_add_le ..).trans
    rw [abs_neg,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ g/N by positivity),
      abs_of_nonneg (show 0 ≤ 2*(g/N) by positivity)]
    have he : 1+2*|m| ≤ 2*envelope N m := by
      unfold envelope
      linarith [show 0 ≤ |m|^3/N by positivity]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he hg']
  refine le_trans (add_le_add (h.one_step hN ht hR hT hg hm) hx) ?_
  exact le_of_eq (by ring)

theorem flip_norm (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g) (i : Fin N) :
    ‖state N (wave F t) - flipUnitary i (state N (wave F t))‖^2 ≤ 6*((R+2*g)/N)^2*N := by
  apply norm_from_coordinates hN
  intro x
  change ‖state N (wave F t) x - state N (wave F t) (flip i x)‖ ≤ _
  rw [norm_sub_rev,apply_state,apply_state,spin_flip,
    show plusX N (flip i x) = plusX N x from rfl,←sub_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hm := QuarticThermal.charge_bounded x
  cases e : x i
  · simpa only [Bool.false_eq_true,↓reduceIte,sub_neg_eq_add] using
      h.flip_difference hN ht hR hT hg hm
  · have hh := h.flip_difference hN ht hR hT hg (m:=-(bathCharge x/2)) (by rwa [abs_neg])
    rw [show -(bathCharge x/2)+1 = -(bathCharge x/2-1) by ring,h.symmetry,h.symmetry,
      envelope,abs_neg] at hh
    exact hh

theorem loss_identity (ψ : Space N) (hp : ‖ψ‖=1) :
    (N:ℝ)/2-expval (jx N) ψ =
      ∑ i : Fin N, ‖ψ - flipUnitary i ψ‖^2/4 := by
  have hh (i : Fin N) :
      ‖ψ - flipUnitary i ψ‖^2/4 = 1/2 - (⟪ψ,sx i ψ⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜:=ℂ),(flipUnitary i).norm_map,hp]
    change ((1:ℝ)^2-2*(⟪ψ,flipUnitary i ψ⟫_ℂ).re+1^2)/4 =
      1/2 - (⟪ψ,(1/2:ℂ) • flipUnitary i ψ⟫_ℂ).re
    rw [inner_smul_right]
    simp
    ring
  simp only [hh,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,expval,jx,sum_apply,inner_sum,Complex.re_sum]
  ring

theorem contrast (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g) :
    (N:ℝ)/2 - 3*(R+2*g)^2/2 ≤ expval (jx N) (state N (wave F t)) := by
  have hp : 0 < (N:ℝ) := by positivity
  rw [sub_le_comm,loss_identity _ (ChargeWave.unit N (wave_norm F t))]
  calc
    _ ≤ ∑ _ : Fin N, 6*((R+2*g)/N)^2*N/4 :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (h.flip_norm hN ht hR hT hg i) (by norm_num)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

end Squeezing.RegularProfile
