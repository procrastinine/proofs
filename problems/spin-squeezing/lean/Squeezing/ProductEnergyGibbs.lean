module

public import Squeezing.ProductEnergyComparison

@[expose] public section

/-!
# Perturbing a Gibbs ensemble

The logarithm of the reference density minus the new logarithm is
the scaled perturbation plus the log partition ratio. When this
ratio is nonnegative, relative entropy makes its contribution to
the squared discrepancy nonpositive after expanding the square.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise Ward Velocity
open GibbsSymmetry QuarticThermal.Distance

variable {N : ℕ} {η ρ A B T H : Op N} {β c : ℝ}

def logZ (H : Op N) (β : ℝ) := Real.log (basisTrace (NormedSpace.exp ((-β:ℂ) • H))).re

def gibbsLog (H : Op N) (β : ℝ) :=
  (-β:ℂ) • H - (logZ H β:ℂ) • (1 : Op N)

theorem logZ_eq {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)}
    {E : ι → ℝ} (he : ∀ i, H (b i) = (E i:ℂ) • b i) (β : ℝ) :
    logZ H β = Real.log (partition E β) := by
  rw [logZ,gibbs_partition he,Complex.ofReal_re]

theorem gibbs_exists (h : H.toLinearMap.IsSymmetric) (β : ℝ) :
    Nonempty (Frame (Pointer.base H β) (gibbsLog H β)) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h
  refine ⟨⟨_,inferInstance,b,law E β,law_pos E β,sum_law E β,?_,?_⟩⟩
  · intro i
    rw [Pointer.base,mul_apply_eq_comp,root_level he,map_smul,root_level he,smul_smul,
      ←sq,←Complex.ofReal_pow,Real.sq_sqrt (law_pos E β i).le]
  intro i
  rw [gibbsLog,sub_apply,smul_apply,smul_apply,one_apply_eq_self,he,smul_smul,
    ←sub_smul,log_law,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,logZ_eq he]

def gibbsFrame (h : H.toLinearMap.IsSymmetric) (β : ℝ) :=
  Classical.choice (gibbs_exists h β)

theorem shift (H T : Op N) (β : ℝ) :
    gibbsLog H β - gibbsLog (H+T) β =
      (β:ℂ) • T + ((logZ (H+T) β - logZ H β:ℝ):ℂ) • (1 : Op N) := by
  apply ContinuousLinearMap.ext
  intro v
  change ((-β:ℂ) • H v - (logZ H β:ℂ) • v) -
    ((-β:ℂ) • (H v+T v) - (logZ (H+T) β:ℂ) • v) =
      (β:ℂ) • T v + ((logZ (H+T) β - logZ H β:ℝ):ℂ) • v
  rw [smul_add,Complex.ofReal_sub,sub_smul,neg_smul,neg_smul]
  abel

def LogShift (A B T : Op N) (β c : ℝ) :=
  B-A = (β:ℂ) • T + (c:ℂ) • (1 : Op N)

theorem rms_swap (η A B : Op N) : rms η (A-B) = rms η (B-A) := by
  unfold rms Ward.prepared
  rw [show A-B = -(B-A) by abel,star_neg (B-A),neg_mul_neg (star (B-A)) (B-A)]

theorem LogShift.average (h : LogShift A B T β c) (ht : basisTrace η = 1) :
    mean η (B-A) = β * mean η T + c := by
  rw [h,mean_add,mean_scale,mean_scale,mean_one ht,mul_one]

theorem LogShift.square (h : LogShift A B T β c) (hT : T.toLinearMap.IsSymmetric)
    (a : Frame η A) :
    D₂ η A B^2 = β^2*rms η T^2 + 2*β*c*mean η T + c^2 := by
  have hs : star T = T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT
  rw [D₂,rms_swap,rms_eq a.positive,rms_eq a.positive,h,
    star_add ((β:ℂ) • T) ((c:ℂ) • (1:Op N)),star_smul,star_smul,
    star_one,hs,Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal,
    add_mul,mul_add,mul_add,scalar_mul,scalar_mul,scalar_mul,scalar_mul,
    mul_scalar,mul_scalar,mul_scalar,mul_scalar,mul_one,one_mul,one_mul]
  simp only [mean_add,mean_scale,mean_one a.trace]
  ring

theorem LogShift.jensen (h : LogShift A B T β c) (a : Frame η A) (b : Frame ρ B) :
    -β*mean ρ T ≤ c ∧ c ≤ -β*mean η T := by
  have hu := b.entropy_nonneg a
  have hv := a.entropy_nonneg b
  rw [h.average b.trace] at hu
  have he := h.average a.trace
  rw [mean_sub] at he hv
  constructor <;> linarith only [hu,he,hv]

theorem LogShift.sharp (h : LogShift A B T β c) (hT : T.toLinearMap.IsSymmetric)
    (a : Frame η A) (b : Frame ρ B) (hc : 0 ≤ c) :
    D₂ η A B^2 ≤ β^2*rms η T^2 - c^2 := by
  rw [h.square hT a]
  linarith only [mul_le_mul_of_nonneg_left (h.jensen a b).2 hc]

theorem LogShift.triangle (h : LogShift A B T β c) (a : Frame η A) (hβ : 0 ≤ β) :
    D₂ η A B ≤ β*rms η T + |c| := by
  rw [D₂,rms_swap,h]
  apply (prepared_add a.positive).trans
  rw [prepared_smul a.positive,prepared_smul a.positive,prepared_one a.trace,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hβ,mul_one]

theorem LogShift.reverse (h : LogShift A B T β c) (b : Frame ρ B) (hβ : 0 ≤ β) :
    D₂ ρ B A ≤ β*rms ρ T + |c| := by
  rw [D₂,h]
  apply (prepared_add b.positive).trans
  rw [prepared_smul b.positive,prepared_smul b.positive,prepared_one b.trace,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hβ,mul_one]

theorem LogShift.bounds (h : LogShift A B T β c) (hT : T.toLinearMap.IsSymmetric)
    (a : Frame η A) (b : Frame ρ B) (hβ : 0 ≤ β) :
    D₂ η A B ≤ β*rms η T + β*rms ρ T ∧ |c| ≤ β*rms η T + β*rms ρ T := by
  have hu : 0 ≤ β*rms η T := mul_nonneg hβ prepared_nonneg
  have hv : 0 ≤ β*rms ρ T := mul_nonneg hβ prepared_nonneg
  obtain ⟨hl,hr⟩ := h.jensen a b
  rcases le_total 0 c with hc|hc
  · have hd : D₂ η A B ≤ β*rms η T := by
      apply le_of_sq_le_sq _ hu
      rw [mul_pow]
      exact (h.sharp hT a b hc).trans (sub_le_self _ (sq_nonneg _))
    have hm := mul_le_mul_of_nonneg_left (prepared_mean (A:=T) a.positive a.trace) hβ
    rw [abs_of_nonneg hc]
    exact ⟨hd.trans (le_add_of_nonneg_right hv),
      hr.trans ((show -β*mean η T ≤ β*|mean η T| by
        rw [neg_mul,←mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) hβ).trans
          (hm.trans (le_add_of_nonneg_right hv)))⟩
  have hm := mul_le_mul_of_nonneg_left (prepared_mean (A:=T) b.positive b.trace) hβ
  have ht : |c| ≤ β*rms ρ T := by
    rw [abs_of_nonpos hc]
    apply le_trans _ hm
    linarith only [hl,mul_le_mul_of_nonneg_left (le_abs_self (mean ρ T)) hβ]
  exact ⟨(h.triangle a hβ).trans (add_le_add_right ht _),ht.trans (le_add_of_nonneg_left hu)⟩

end Squeezing.ProductEnergy
