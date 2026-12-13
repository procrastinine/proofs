module

public import Squeezing.RadiusJoint
public import Squeezing.GraphEnergyThermalGibbs

@[expose] public section

/-!
# Entropy bounds without a uniform gap for the exchange interaction
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open GraphEnergy.Thermal Mixed MixedNoise HybridGibbs
open QuarticThermal.Distance HybridProduct ThermalQuench

theorem defect_sum (N : ℕ) (x : ℝ) :
    (∑ b : Config N, Real.exp (-x * level b)) = (1+Real.exp (-x))^N := by
  simp only [level,Finset.mul_sum,Real.exp_sum]
  rw [←Fintype.prod_sum (fun (_ : Fin N) (u : Bool) => Real.exp (-x * ((1-sgn u)/2)))]
  have hh : (∑ u : Bool, Real.exp (-x * ((1-sgn u)/2))) = 1+Real.exp (-x) := by
    norm_num [Fintype.sum_bool,sgn]
  simp only [hh,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem energy_above (ha : Averages A d) (hb : Mixer B Δ K) (b : Config N) :
    expval (H (profile A B) Δ) (ket b) - expval (H (profile A B) Δ) (plusX N) ≤
      4*K*(N*d+level b) := by
  have he := G_upper ha hb (ket b)
  have hl := G_nn ha hb (plusX N)
  rw [G,form_add,expval_rsmul,eval_one,ket_norm,one_pow,M_eval,ket_norm,one_pow,
    level_expval _ _ _ (ket_norm b) (number_ket b)] at he
  rw [G,form_add,expval_rsmul,eval_one,plusX_norm,one_pow] at hl
  linarith only [he,hl]

theorem product_pressure (ha : Averages A d) (hb : Mixer B Δ K)
    {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}
    (he : ∀ i, H (profile A B) Δ (b i) = (E i:ℂ) • b i) {β : ℝ} (hβ : 0 ≤ β) :
    (N:ℝ)*dilute (4*β*K) ≤ Real.log (partition E β) +
      β * (expval (H (profile A B) Δ) (plusX N) + 4*K*(N*d)) := by
  obtain ⟨e,he'⟩ := ThermalTail.ket_basis N
  let s := expval (H (profile A B) Δ) (plusX N) + 4*K*(N*d)
  have hs : Real.exp (-β*s)*(1+Real.exp (-(4*β*K)))^N ≤ partition E β := by
    rw [←defect_sum,Finset.mul_sum]
    refine le_trans ?_ (peierls he e β)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [←Real.exp_add,Real.exp_le_exp,he']
    unfold s
    linarith only [mul_le_mul_of_nonneg_left (energy_above ha hb i) hβ]
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow] at hl
  unfold s at hl
  unfold dilute
  linarith only [hl]

theorem entropy_above {σ : Op N} (hσ : Density σ) (hn : 0 < N) {u : ℝ} (hu : 0 ≤ u) :
    hσ.entropy ≤ u*shortfall σ + Real.log (N+1) + N*dilute (u/2) := by
  obtain ⟨s⟩ := frame_exists N
  let : NeZero (2^N) := ⟨by positivity⟩
  have hp : partition s.b u ≤ ((N:ℝ)+1)*(1+Real.exp (-(u/2)))^N := s.upper_sum hn hu
  have hl := Real.log_le_log (partition_pos s.b u) hp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  unfold shortfall dilute
  linarith only [hσ.variational s.hb u,hl,
    mul_nonneg hu (div_nonneg hσ.axial_nonneg (Nat.cast_nonneg N))]

theorem entropy_below (ha : Averages A d) (hb : Mixer B Δ K) {β : ℝ} (hβ : 0 ≤ β)
    (he : gibbs (H (profile A B) Δ) (H (profile A B) Δ) β =
      expval (H (profile A B) Δ) (plusX N)) :
    (N:ℝ)*dilute (4*β*K) ≤ (gibbs_density (H_symm (profile A B) Δ) β).entropy +
      β*4*K*(N*d) := by
  obtain ⟨b,E,hE⟩ := eigenbasis _ (H_symm (profile A B) Δ)
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [gibbs_entropy (H_symm _ _) hE,he]
  linarith only [product_pressure ha hb hE hβ]

end Squeezing.Radius
