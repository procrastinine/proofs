import Kpz.ModeExclusion.PulseProducts

/-!
# Pairing two general spin vectors in the trace norm
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

namespace Factors

variable {F G : ℕ → Factors d}

lemma compare (hx : Tendsto (fun n => (F n).left) atTop (𝓝 x))
    (hy : Tendsto (fun n => (F n).right) atTop (𝓝 y))
    (hx' : Tendsto (fun n => (G n).left) atTop (𝓝 x))
    (hy' : Tendsto (fun n => (G n).right) atTop (𝓝 y)) :
    Tendsto (fun n => observe d (F n).product - observe d (G n).product) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (F n).change (G n)) ?_
  simpa only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] using
    (((hx.sub hx').norm.mul hy.norm).add (hx'.norm.mul (hy.sub hy').norm))

lemma cauchy (hx : Tendsto (fun n => (F n).left) atTop (𝓝 x))
    (hy : Tendsto (fun n => (F n).right) atTop (𝓝 y)) :
    CauchySeq (fun n => observe d (F n).product) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0,←prod_atTop_atTop_eq]
  simp_rw [dist_eq_norm]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (F n.1).change (F n.2)) ?_
  have ht := ((hx.comp tendsto_fst).sub (hx.comp tendsto_snd)).norm.mul
    (hy.comp tendsto_fst).norm
  have hu := (hx.comp tendsto_snd).norm.mul ((hy.comp tendsto_fst).sub (hy.comp tendsto_snd)).norm
  simpa only [sub_self,norm_zero,zero_mul,mul_zero,add_zero,Function.comp_def] using ht.add hu

lemma strong {K₁ K₂ : ℝ} (hx : Tendsto (fun n => (F n).left) atTop (𝓝 x))
    (hy : Tendsto (fun n => (F n).right) atTop (𝓝 y))
    (hx' : ∀ n, ‖(F n).X‖ ≤ K₁) (hy' : ∀ n, ‖(F n).Y‖ ≤ K₂) :
    ∃ z, Tendsto (fun n => (F n).product) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0,←prod_atTop_atTop_eq]
  simp_rw [dist_eq_norm]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ((F n.1).strong_change (F n.2)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hy' _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hx' _) (norm_nonneg _)))) ?_
  have ht := ((hx.comp tendsto_fst).sub (hx.comp tendsto_snd)).norm.mul_const K₂
  have hu := ((hy.comp tendsto_fst).sub (hy.comp tendsto_snd)).norm.const_mul K₁
  simpa only [sub_self,norm_zero,zero_mul,mul_zero,add_zero,Function.comp_def] using ht.add hu

def integral (x y : Hs d) : TraceSpace d :=
  limUnder atTop (fun n => observe d (window n x y).product)

lemma integral_window (x y : Hs d) :
    Tendsto (fun n => observe d (window n x y).product) atTop (𝓝 (integral x y)) :=
  tendsto_nhds_limUnder
    (cauchySeq_tendsto_of_complete (cauchy (limit_left x y) (limit_right x y)))

lemma integral_limit (hx : Tendsto (fun n => (F n).left) atTop (𝓝 x))
    (hy : Tendsto (fun n => (F n).right) atTop (𝓝 y)) :
    Tendsto (fun n => observe d (F n).product) atTop (𝓝 (integral x y)) := by
  have h := compare hx hy (limit_left x y) (limit_right x y)
  simpa only [sub_add_cancel,zero_add] using h.add (integral_window x y)

lemma integral_eq (hx : Tendsto (fun n => (F n).left) atTop (𝓝 x))
    (hy : Tendsto (fun n => (F n).right) atTop (𝓝 y))
    (hz : Tendsto (fun n => (F n).product) atTop (𝓝 z)) : integral x y = observe d z :=
  tendsto_nhds_unique (integral_limit hx hy) (((observe d).continuous.tendsto _).comp hz)

lemma integral_emb (a : ℤ) (X Y : Obs d L) :
    integral (emb a L X) (emb a L Y) = observe d (emb a L (X * Y)) :=
  integral_eq (F := fun _ => ⟨a,L,X,Y⟩) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

lemma integral_norm (x y : Hs d) : ‖integral x y‖ ≤ ‖x‖ * ‖y‖ :=
  le_of_tendsto_of_tendsto (integral_window x y).norm
    ((limit_left x y).norm.mul (limit_right x y).norm) (.of_forall fun _ => observe_product _ _ _)

end Factors

end Kpz.ModeExclusion.Quantum
