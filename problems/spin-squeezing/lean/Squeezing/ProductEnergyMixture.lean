module

public import Squeezing.ProductEnergyDominance

@[expose] public section

/-!
# An equal mixture of strictly positive spin densities

Each component is bounded above by the sum of all components. Thus an
estimate for the second moment of the logarithmic error reduces to the
sum of square-root overlaps. A single Hilbert–Schmidt inequality changes
this sum to pairwise overlaps of the original components.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open Velocity GibbsSymmetry Ward GraphEnergy.Thermal
open scoped InnerProductSpace

variable {N : ℕ} {A B ρ η : Op N} {M D : ℝ}
  {ι : Type*} [Fintype ι] {σ L : ι → Op N}

def pooled (σ : ι → Op N) := ((((Fintype.card ι:ℝ)⁻¹):ℝ):ℂ) • ∑ i, σ i

theorem pooled_expval (σ : ι → Op N) (v : Space N) :
    expval (pooled σ) v = (Fintype.card ι:ℝ)⁻¹ * ∑ i, expval (σ i) v := by
  simp only [pooled,expval,smul_apply,sum_apply,inner_smul_right,inner_sum,
    Complex.re_ofReal_mul,Complex.re_sum]

theorem pooled_mean (σ : ι → Op N) (T : Op N) :
    mean (pooled σ) T = (Fintype.card ι:ℝ)⁻¹ * ∑ i, mean (σ i) T := by
  simp only [pooled,mean,scalar_mul,trace_smul,Finset.sum_mul,Pointer.trace_sum,
    Complex.re_ofReal_mul,Complex.re_sum]

theorem mean_sum_left (σ : ι → Op N) (T : Op N) :
    mean (∑ i, σ i) T = ∑ i, mean (σ i) T := by
  simp only [mean,Finset.sum_mul,Pointer.trace_sum,Complex.re_sum]

theorem pooled_bound (hM : 0 < (Fintype.card ι:ℝ)) (a : ∀ i, Frame (σ i) (L i))
    (i : ι) (v : Space N) :
    expval (σ i) v ≤ (Fintype.card ι:ℝ) * expval (pooled σ) v := by
  rw [pooled_expval,←mul_assoc,mul_inv_cancel₀ hM.ne',one_mul]
  exact Finset.single_le_sum (f := fun j => expval (σ j) v)
    (fun j _ => (a j).density.nonneg _) (Finset.mem_univ _)

theorem pooled_density (hM : 0 < (Fintype.card ι:ℝ)) (a : ∀ i, Frame (σ i) (L i)) :
    Density (pooled σ) := by
  have hs : (pooled σ).toLinearMap.IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    change star (pooled σ) = _
    have he (i : ι) : star (σ i) = σ i :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (a i).symmetric
    rw [pooled,star_smul,Complex.star_def,Complex.conj_ofReal,star_sum Finset.univ σ]
    simp only [he]
  constructor
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨hs,fun v => ?_⟩
    change 0 ≤ (⟪pooled σ v,v⟫_ℂ).re
    have hh : ⟪pooled σ v,v⟫_ℂ = ⟪v,pooled σ v⟫_ℂ := hs _ _
    rw [hh]
    change 0 ≤ expval (pooled σ) v
    rw [pooled_expval]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (a i).density.nonneg _)
  have ht (i : ι) : basisTrace (σ i) = 1 := (a i).trace
  simp only [pooled,trace_smul,Pointer.trace_sum,ht,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,←Complex.ofReal_natCast,←Complex.ofReal_mul,inv_mul_cancel₀ hM.ne',
    Complex.ofReal_one]

theorem pooled_frame (hM : 0 < (Fintype.card ι:ℝ)) (a : ∀ i, Frame (σ i) (L i)) :
    ∃ B, Nonempty (Frame (pooled σ) B) := by
  let d := pooled_density hM a
  refine ⟨spectral d.basis (fun i => Real.log (d.p i)),
    ⟨⟨_,inferInstance,d.basis,d.p,?_,d.sum_p,d.eigen,spectral_level _ _⟩⟩⟩
  intro j
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by exact_mod_cast hM)
  have he := (strict_level (a i).basis (a i).p (a i).pos (a i).eigen
    (d.basis.norm_eq_one j)).trans_le (pooled_bound hM a i _)
  rw [level_expval _ _ _ (d.basis.norm_eq_one j) (d.eigen j)] at he
  exact pos_of_mul_pos_right he hM.le

namespace Frame

variable (a : Frame ρ A)

include a

theorem half_star : star (half A) = half A := by
  have he : half A = spectral a.basis (fun i => Real.exp (Real.log (a.p i)/2)) := by
    apply on_basis a.basis
    intro i
    rw [half_level (a.log_eigen i),spectral_level]
  rw [he]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact fun v w => (spectral_move _ _ v w).symm

theorem half_sq : half A * half A = ρ := by
  apply on_basis a.basis
  intro i
  rw [mul_apply_eq_comp,half_level (a.log_eigen i),map_smul,half_level (a.log_eigen i),
    smul_smul,←Complex.ofReal_mul,←Real.exp_add,add_halves,Real.exp_log (a.pos i),a.eigen]

theorem hs_half : hs (half A) = 1 := by
  apply (sq_eq_sq₀ hs_nonneg zero_le_one).mp
  rw [hs_sq,a.half_star,a.half_sq,a.trace,Complex.one_re,one_pow]

end Frame

theorem pairwise_bound (a : ∀ i, Frame (σ i) (L i)) (b : Frame η B)
    (hD : ∀ j, ∑ i, mean (half (L i)) (half (L j)) ≤ D) :
    ∑ i, mean (half (L i)) (half B) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt D := by
  let S := ∑ i, half (L i)
  have he : star S = S := by
    unfold S
    rw [star_sum Finset.univ (fun i => half (L i))]
    exact Finset.sum_congr rfl fun i _ => (a i).half_star
  have hh : hs S ^ 2 ≤ (Fintype.card ι:ℝ)*D := by
    rw [hs_sq,he]
    change mean S S ≤ _
    unfold S
    rw [Pointer.mean_sum]
    simp_rw [mean_sum_left]
    exact (Finset.sum_le_sum fun j _ => hD j).trans_eq (by simp)
  have hu := hs_inner S (half B)
  rw [he,b.hs_half,mul_one] at hu
  rw [←mean_sum_left,←Real.sqrt_mul (by positivity)]
  exact (Complex.re_le_norm _).trans (hu.trans (Real.le_sqrt_of_sq_le hh))

theorem pooled_deviation (hM : 0 < (Fintype.card ι:ℝ)) (a : ∀ i, Frame (σ i) (L i))
    (b : Frame (pooled σ) B) (hD : ∀ j, ∑ i, mean (half (L i)) (half (L j)) ≤ D) :
    ∑ i, rms (σ i) (L i-B-(Real.log (Fintype.card ι):ℂ) • (1:Op N))^2 ≤
      Fintype.card ι * (2+8*Real.sqrt D) := by
  apply le_trans (Finset.sum_le_sum fun i _ =>
    (a i).dominance b hM (pooled_bound hM a i))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.mul_sum]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pairwise_bound a b hD) (Real.sqrt_nonneg _)) (by norm_num)) _)
  rw [←mul_assoc (Real.sqrt _),←sq,Real.sq_sqrt hM.le]
  exact le_of_eq (by ring)

end Squeezing.ProductEnergy
