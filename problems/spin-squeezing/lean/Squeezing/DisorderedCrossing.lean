module

public import Squeezing.DisorderedGraph
public import Squeezing.DisorderedTilt

@[expose] public section

/-!
# Matching a polarized product in the disordered phase

A rotation-invariant exchange energy vanishing on the polarized product
can still put that product in the interior of the energy spectrum. We
give a criterion in terms of three values of its partition function.
An explicit array of signed dimers satisfies the criterion with all
couplings fixed as the number of cells grows.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators HybridCasimir HybridGibbs Conjecture GuardHilbert QuarticThermal Axial
open scoped InnerProductSpace

variable {N n : ℕ} {K : Op N}

theorem polarized_tilt (hN : 0 < N) :
    expval (profile N (potential N 1)) (plusX N) ∈ Set.Icc (0:ℝ) (5/16) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  constructor
  · rw [←Polarized.plus_product,ket_profile]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by unfold potential; positivity))
      (by positivity)
  · have hu : ∀ m : ℝ, |m| ≤ (N:ℝ)/2 →
        potential N 1 m ≤ (5/(4*(N:ℝ)))*m^2 := fun _ hm =>
      (potential_le hN hm).trans_eq (by ring)
    apply (profile_compare _ _ hu (plusX N)).trans_eq
    rw [←Polarized.plus_product,ket_profile,←Finset.mul_sum,mul_div_assoc,BinomialMoment.second]
    field_simp
    norm_num

def Matched (H : Op N) (β : ℝ) : Prop :=
  gibbs H H β = expval H (plusX N) ∧
  gibbs H (planar N) β ≤ 4*(N:ℝ)/3 ∧
  gibbs H ((jz N)^2) β ≤ 2*(N:ℝ)/3

/-- It suffices that the three partition sums have a valley, since
the axial potential distorts each of them by at most a factor two. -/
theorem Statistics.crossing {Z : ℝ → ℝ} (hs : Statistics K Z)
    (hK : Rotational K) (hplus : K (plusX N) = 0) (hN : 0 < N)
    (hh : 4*Z (1/8) ≤ Z (1/64)) (hc : 4*Z (1/8) ≤ Z 1) :
    ∃ β ∈ Set.Icc (1/64:ℝ) 1, Matched (tilted K) β := by
  obtain ⟨W,hw⟩ := hs.tilt hK hN
  have hm := (hw (1/8) (by constructor <;> norm_num)).2.2.1
  have half (β : ℝ) (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : 4*Z (1/8) ≤ Z β) :
      1 + (β-1/8)*gibbs (tilted K) (tilted K) β ≤ 1/2 := by
    obtain ⟨hp,hl,_,_,_,ht⟩ := hw β hβ
    have hpos : 0 < W β := (half_pos hp).trans_le hl
    exact (mul_le_mul_iff_left₀ hpos).mp ((ht (1/8)).trans
      (by linarith only [hm,hz,hl]))
  have hp : expval (tilted K) (plusX N) ∈ Set.Icc (0:ℝ) (5/16) := by
    have he : expval K (plusX N) = 0 := by simp [expval,hplus]
    rw [tilted,form_add,he,zero_add]
    exact polarized_tilt hN
  have he : expval (tilted K) (plusX N) ∈ Set.Icc
      (gibbs (tilted K) (tilted K) 1) (gibbs (tilted K) (tilted K) (1/64)) := by
    constructor
    · linarith only [hp.1,half _ (by constructor <;> norm_num) hc]
    · linarith only [hp.2,half _ (by constructor <;> norm_num) hh]
  obtain ⟨β,hβ,hE⟩ := intermediate_value_Icc' (by norm_num : (1/64:ℝ) ≤ 1)
    (GibbsContinuity.energy _ (tilted_symmetric hK)).continuousOn he
  obtain ⟨_,_,_,hp,hq,_⟩ := hw β ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/64) hβ.1,hβ.2⟩
  exact ⟨β,hβ,hE,hp,hq⟩

theorem two_exp_lower : 4 ≤ Real.exp 2 := by
  have h : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [←Real.exp_add]; norm_num
  rw [he]
  nlinarith only [h]

theorem cell_mid : cellZ (1/8) ≤ 169/12 := by
  have hf : Real.exp (-2) ≤ 1/4 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) two_exp_lower
  have ha : Real.exp (1/4) ≤ 4/3 := by
    have hu : 3/4 ≤ (Real.exp (1/4))⁻¹ := by
      rw [←Real.exp_neg]
      linarith only [Real.add_one_le_exp (-(1/4))]
    rw [←one_div,le_div_iff₀ (Real.exp_pos _)] at hu
    linarith only [hu]
  unfold cellZ bondZ
  rw [show (-(1/8:ℝ))*(2*8) = -2 by norm_num,
    show (-(1/8:ℝ))*(2*(-1)) = 1/4 by norm_num]
  apply (mul_le_mul (add_le_add_right hf 3) (add_le_add_right ha 3)
    (by positivity) (by positivity)).trans
  norm_num

theorem cell_hot : 15 ≤ cellZ (1/64) := by
  unfold cellZ bondZ
  apply le_trans _ (mul_le_mul (add_le_add_right (Real.add_one_le_exp _) 3)
    (add_le_add_right (Real.add_one_le_exp _) 3) (by norm_num) (by positivity))
  norm_num

theorem cell_cold : 15 ≤ cellZ 1 := by
  unfold cellZ bondZ
  rw [show (-(1:ℝ))*(2*(-1)) = 2 by norm_num]
  apply le_trans _ (mul_le_mul (le_add_of_nonneg_right (Real.exp_pos _).le)
    (add_le_add_right two_exp_lower 3) (by norm_num) (by positivity))
  norm_num

theorem separated (hn : 32 ≤ n) {z : ℝ} (hz : 15 ≤ z) :
    4*cellZ (1/8)^n ≤ z^n := by
  have hp : 0 ≤ cellZ (1/8) := by unfold cellZ bondZ; positivity
  have hr : cellZ (1/8) ≤ 19/20 * z := by linarith only [cell_mid,hz]
  have h : (19/20:ℝ)^n ≤ (19/20:ℝ)^32 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hr n) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [mul_pow,←mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (by linarith only [hz]) _) (by linarith only [h])

/-- The same two couplings are used in every cell, at every size. -/
def hamiltonian (n : ℕ) := tilted (background n)

theorem matched (hn : 32 ≤ n) :
    ∃ β ∈ Set.Icc (1/64:ℝ) 1, Matched (hamiltonian n) β :=
  (statistics n).crossing (background_rotational n) (background_plus n)
    (by omega) (separated hn cell_hot) (separated hn cell_cold)

end Squeezing.Disordered
