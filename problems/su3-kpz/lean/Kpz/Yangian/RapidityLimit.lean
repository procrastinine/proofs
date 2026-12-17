import Kpz.Yangian.HighRapidity
import Kpz.Yangian.RationalSquare

/-!
# The gate and its linear term at either end of the rapidity axis

The first correction to the identity is the split Casimir up to
a scalar fixed by the choice of the reference summand.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Filter Topology
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ]
  {A : Rep G ι} {B : Rep G κ} {J : Type*} [Fintype J]
  {S : PairSpectrum A B J} {root : J} {z : ℝ → J → ℂ}

namespace PairSpectrum.Labels

variable (h : S.Labels root z)
include h

theorem tendsto_first {l : Filter ℝ} (hu : Tendsto abs l atTop) :
    Tendsto (fun u : ℝ => (u:ℂ) • (S.op (z u) - 1)) l
      (𝓝 (Complex.I • (pairX A B - (S.x root:ℂ) • 1))) := by
  obtain ⟨C,hC⟩ := h.high_rapidity
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds (x:=C) |>.div_atTop hu)
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with u hp
  have hn := abs_pos.mp hp
  have he := mul_le_mul_of_nonneg_left (hC u hn) hp.le
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_smul] at he
  have hn' := Complex.ofReal_ne_zero.mpr hn
  rw [← sub_sub,smul_sub,smul_smul,mul_div_cancel₀ _ hn'] at he
  refine he.trans_eq ?_
  rw [Complex.norm_real,Real.norm_eq_abs,← sq_abs]
  field_simp

theorem tendsto_identity {l : Filter ℝ} (hu : Tendsto abs l atTop) :
    Tendsto (fun u : ℝ => S.op (z u)) l (𝓝 1) := by
  have hz : Tendsto (fun u : ℝ => (u:ℂ)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv,Complex.norm_real,Real.norm_eq_abs] using! hu.inv_tendsto_atTop
  have he := hz.smul (h.tendsto_first hu)
  rw [zero_smul] at he
  apply tendsto_sub_nhds_zero_iff.mp
  refine he.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with u hp
  exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (abs_pos.mp hp)) _

end PairSpectrum.Labels

namespace RationalSquare

variable [NeZero d] (Q : RationalSquare V)

theorem tendsto_pos : Tendsto Q.R atTop (𝓝 1) :=
  Q.labels.tendsto_identity tendsto_abs_atTop_atTop

theorem tendsto_neg : Tendsto Q.R atBot (𝓝 1) :=
  Q.labels.tendsto_identity tendsto_abs_atBot_atTop

theorem tendsto_first {l : Filter ℝ} (hu : Tendsto abs l atTop) :
    Tendsto (fun u : ℝ => (u:ℂ) • (Q.R u - 1)) l
      (𝓝 (Complex.I • (pairX V V - (Q.S.pair.x Q.root:ℂ) • 1))) :=
  Q.labels.tendsto_first hu

end RationalSquare
end Kpz.Yangian
