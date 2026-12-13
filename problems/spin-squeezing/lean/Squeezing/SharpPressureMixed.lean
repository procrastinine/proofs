module

public import Squeezing.SharpPressureCut
public import Squeezing.GraphEnergySharpLocal

@[expose] public section

/-!
# A random cut for correlations between two distinct axes

For a fixed cut all measured operators commute. Symmetry of the
couplings identifies its two orientations, so the expectation over
cuts recovers the entire off-diagonal correlation.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed MixedNoise SpinTraces OAT ThermalQuench Exchange
open ProductEnergy.TwoPoint (cut cut_entry fair fair_total fair_nonneg)
open GibbsSymmetry Velocity.Pointer
open Finset hiding diag

variable {N : ℕ} {σ : Op N} {A B : Single} {D : ℝ} {T : Mat N}

def difference (σ : Op N) (A B : Single) (i j : Fin N) :=
  mean σ (site A i*site B j) - (mag σ A i * mag σ B j)/4

def choice (b : Config N) (A B : Single) (i : Fin N) := if b i then A else B

theorem difference_symm (σ : Op N) (A B : Single) {i j : Fin N} (hij : i ≠ j) :
    difference σ A B i j = difference σ B A j i := by
  rw [difference,difference,(sites_commute A B hij).eq,mul_comm (mag _ _ _)]

theorem difference_abs (d : Density σ) (ha : Axis A) (hb : Axis B) (i j : Fin N) :
    |difference σ A B i j| ≤ 1 := by
  have hu := (mean_norm d _).trans ((norm_mul_le (site A i) (site B j)).trans
    (mul_le_mul (ha.site_norm _) (hb.site_norm _) (norm_nonneg _) (by norm_num)))
  have hm : |mag σ A i * mag σ B j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ((mean_norm d _).trans (ha.norm i))
      ((mean_norm d _).trans (hb.norm j)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : 0 < (4:ℝ))]
  linarith only [hu,hm]

theorem split_entry (σ : Op N) (A B : Single) (hs : T.IsSymm)
    (b : Config N) (i j : Fin N) :
    split T b i j * difference σ (choice b A B i) (choice b A B j) i j =
      2*cut T b i j*difference σ A B i j + 2*cut T b j i*difference σ A B j i := by
  rw [split_apply,choice,choice]
  unfold cut
  rw [hs.apply i j]
  by_cases h : i=j
  · subst j
    cases b i <;> simp
  cases b i <;> cases b j <;> simp [difference_symm σ B A h]

theorem split_identity (σ : Op N) (A B : Single) (hs : T.IsSymm) (b : Config N) :
    mean σ (axes (choice b A B) (split T b)) -
      quad (split T b) (measured σ (choice b A B))/4 =
      ∑ i, ∑ j, 4*cut T b i j * difference σ A B i j := by
  let G := fun i j => 2*cut T b i j*difference σ A B i j
  have hi (i j) :
      split T b i j * mean σ (site (choice b A B i) i * site (choice b A B j) j) -
      split T b i j * (measured σ (choice b A B) i * measured σ (choice b A B) j)/4 =
      G i j + G j i := by
    rw [show G i j + G j i = _ from (split_entry σ A B hs b i j).symm,
      difference,measured,measured]
    ring
  simp only [axes,mean_sum,mean_scale,quad,Finset.sum_div,←sum_sub_distrib,hi,
    sum_add_distrib]
  rw [sum_comm (f:=fun i j => G j i)]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold G
  ring

theorem off_bound (d : Density σ) (ha : Axis A) (hb : Axis B) (hD : 0 < D)
    (hs : T.IsSymm) (hl : ((1/(32*D):ℝ) • (1:Mat N) + T).PosSemidef)
    (hu : ((1/(32*D):ℝ) • (1:Mat N) - T).PosSemidef) (a : ℝ) :
    (∑ i, ∑ j, ProductEnergy.TwoPoint.off T i j * difference σ A B i j) ≤
      shortfall d a/D + 32*D*frob T := by
  have hh (b : Config N) :
      (∑ i, ∑ j, 4*cut T b i j * difference σ A B i j) ≤
        shortfall d a/D + 16*D*frob (split T b) := by
    obtain ⟨hl',hu'⟩ := split_bound b hl hu
    rw [show 1/(32*D) + 1/(32*D) = 1/(16*D) by ring] at hl' hu'
    have hc (i : Fin N) : Axis (choice b A B i) := by
      unfold choice
      split_ifs
      · exact ha
      exact hb
    have he := component_general d hc hD _ (split_symm hs b) hl' hu' a
    rw [split_diag,add_zero] at he
    rw [←split_identity σ A B hs]
    linarith only [he]
  have he := sum_le_sum (s:=univ) fun b _ => mul_le_mul_of_nonneg_left (hh b) (fair_nonneg b)
  have hu' : ∑ b, fair b * (shortfall d a/D + 16*D*frob (split T b)) ≤
      shortfall d a/D + 32*D*frob T := by
    simp only [mul_add,sum_add_distrib,mul_left_comm (fair _) (16*D),
      ←Finset.sum_mul,fair_total,one_mul,←Finset.mul_sum]
    linear_combination 16*D * split_cost T
  apply le_of_eq_of_le _ (he.trans hu')
  simp only [Finset.mul_sum]
  rw [sum_comm (f:=fun b i => ∑ j, fair b * (4*cut T b i j * difference σ A B i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f:=fun b j => fair b * (4*cut T b i j * difference σ A B i j))]
  refine sum_congr rfl fun j _ => ?_
  rw [←cut_entry (N:=N) T i j,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

end Squeezing.SharpPressure
