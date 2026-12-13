module

public import Squeezing.QuarticThermalModel
public import Squeezing.PolarizedThermal
public import Squeezing.BinomialMoment

@[expose] public section

/-!
# Energies of polarized and reversed products

All products with spins along either $+x$ or $-x$ have the same charge
law, so the gain in energy from reversing a cut is independent of
the axial potential. A quantitative upper bound on the energy of the
parallel product will also keep the matching temperature finite.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators Exchange HybridCasimir HybridGibbs Conjecture Axial
open GuardHilbert HybridMatch HybridProduct SpinBath
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

theorem form_add (A B : Op N) (v : Space N) :
    expval (A+B) v = expval A v + expval B v := by
  simp only [expval,add_apply,inner_add_right,Complex.add_re]

theorem charge_bounded (x : Config N) : |bathCharge x / 2| ≤ (N:ℝ)/2 :=
  ThermalTail.bound_level x

theorem profile_form (F : ℝ → ℝ) (v : Space N) :
    expval (profile N F) v = ∑ x : Config N, F (bathCharge x / 2)*‖v x‖^2 := by
  rw [expval,PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (⟪v x,(F (bathCharge x / 2):ℂ) • v x⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul]
  exact congrArg (F (bathCharge x / 2)*·) (@norm_sq_eq_re_inner ℂ ℂ _ _ _ (v x)).symm

theorem profile_compare (F G : ℝ → ℝ) (h : ∀ m, |m| ≤ (N:ℝ)/2 → F m ≤ G m)
    (v : Space N) : expval (profile N F) v ≤ expval (profile N G) v := by
  rw [profile_form,profile_form]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (h _ (charge_bounded x)) (sq_nonneg _)

theorem profile_const (a : ℝ) (v : Space N) (hv : ‖v‖ = 1) :
    expval (profile N (fun _ => a)) v = a := by
  rw [profile_form,←Finset.mul_sum,←EuclideanSpace.norm_sq_eq,hv,one_pow,mul_one]

/-- The charge distribution in any of these products is exactly binomial. -/
theorem ket_profile (F : ℝ → ℝ) (s : Config N) :
    expval (profile N F) (ket s) =
      (∑ x : Config N, F (bathCharge x / 2))/(2:ℝ)^N := by
  have hphase (u v : Bool) : ‖ThermalQuench.basisPhase u v‖ = 1 := by
    cases u <;> cases v <;> simp [ThermalQuench.basisPhase,ThermalQuench.sgn]
  have hp (x : Config N) : ‖ket s x‖^2 = 1/(2:ℝ)^N := by
    rw [ket_coord,norm_mul,norm_prod]
    simp only [hphase,Finset.prod_const_one,one_mul]
    change ‖(((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    simp [Config]
  rw [profile_form]
  simp_rw [hp,← Finset.sum_mul,mul_one_div]

/-- The part of the potential beyond the quadratic reference interaction. -/
def residual (N : ℕ) (b m : ℝ) : ℝ := potential N b m - (1/N)*m^2

theorem decompose_energy (l r : Edge → Fin N) (J : Edge → ℝ) (b : ℝ) :
    magnet l r J b = Polarized.magnet l r J 1 + profile N (residual N b) := by
  have hp : potential N b = (fun m => 1/(N:ℝ)*m^2 + residual N b m) := by
    funext m
    unfold residual
    ring
  rw [magnet,hp,profile_add,profile_quadratic,←add_assoc,Polarized.magnet,xy_split,
    ←add_assoc]
  rfl

theorem residual_upper (hN : 0 < N) {b : ℝ} (hb : b ≤ 1) (m : ℝ)
    (hm : |m| ≤ (N:ℝ)/2) : residual N b m ≤ (1/(4*(N:ℝ)))*m^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hs
  have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg m)
  have hd := mul_le_mul_of_nonneg_right hs (sq_nonneg m)
  unfold residual potential
  field_simp
  linarith only [hd,mul_le_mul_of_nonneg_right hc (sq_nonneg (N:ℝ))]

theorem energy (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {b : ℝ} (hb : b ≤ 1) :
    expval (magnet l r J b) (plusX N) ≤ -(N:ℝ)/4 - 3/16 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hr := profile_compare _ _ (residual_upper hN hb) (plusX N)
  have he : expval (profile N (fun m => (1/(4*(N:ℝ)))*m^2)) (plusX N) = 1/16 := by
    rw [←Polarized.plus_product,ket_profile,←Finset.mul_sum,mul_div_assoc,BinomialMoment.second]
    field_simp
    norm_num
  rw [decompose_energy,form_add,Polarized.energy hN]
  linarith

/-- The same cut works for every value of the quadratic coefficient. -/
theorem cut_trial (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (hcut : Polarized.favorable l r J) (b : ℝ) :
    ∃ v : Space N, ‖v‖=1 ∧ expval (magnet l r J b) v ≤
      expval (magnet l r J b) (plusX N) - N/64 := by
  obtain ⟨k,hk,h⟩ := hcut
  refine ⟨ket (spins N k), ket_norm _,?_⟩
  rw [decompose_energy,form_add,form_add,Polarized.energy hN,←Polarized.plus_product,
    ket_profile,ket_profile,Polarized.magnet,energy_eq hN,prefix_energy hN hk]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : (N:ℝ) - 4*k ≤ ((N:ℝ)-2*k)^2/N := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (k:ℝ)]
  linarith only [h,hs]

theorem below (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (hcut : Polarized.favorable l r J) (b : ℝ) :
    gibbs (magnet l r J b) (magnet l r J b) 64 ≤ expval (magnet l r J b) (plusX N) := by
  obtain ⟨v,hv,ht⟩ := cut_trial hN l r J hcut b
  apply (energy_entropy _ (symmetric l r J b) 64 (by norm_num) v hv).trans
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

end Squeezing.QuarticThermal
