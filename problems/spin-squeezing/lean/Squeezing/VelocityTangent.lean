module

public import Squeezing.VelocityOrderedPath

@[expose] public section

/-!
# The tangential increment in thermal and aligned ensembles

The crossing term in the telescoping identity is small in thermal norm.
Multiplication by the spin on the right also costs a term proportional
to the inverse observation time. All terms together have charge one,
so the same approximation holds under any preparation preserving
the invariant observables.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum RotationSpectrum.Radius Filter
open scoped Topology

def crossing {N : ℕ} (H A : Op N) (R t : ℝ) :=
  translate H A t * star (jump H A R t) - star (jump H A R t) * A

theorem crossing_norm {N k : ℕ} {H A : Op N} {C R t : ℝ}
    (h : H.toLinearMap.IsSymmetric)
    (a : Average A k C (R^2)) (hr : 0 < R) (ht : 0 < t) :
    ‖crossing H A R t‖ ≤ R/t * (4*C*C) := by
  have hs : ‖star (jump H A R t)‖ ≤ R/t * (2*C) := by
    rw [Magnet.star_norm]
    exact (jump_norm h hr ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Expansion.norm a) (by norm_num)) (by positivity))
  have hc := a.positive
  have hb := Expansion.norm a
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ((translate_norm h).trans hb) hs (norm_nonneg _) hc))
    ((norm_mul_le _ _).trans (mul_le_mul hs hb (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H A U Q σ : ∀ i, Op (N i)} {R t : α → ℝ} {k : ℕ} {β K C M : ℝ}

namespace OrderedPath

variable (p : OrderedPath l H A R t k K C β)
include p

theorem right_small (hn : ∀ᶠ i in l, ‖U i‖ ≤ R i / t i * M)
    (hu : Tendsto (fun i => thermal (H i) (U i) β) l (𝓝 0)) :
    Tendsto (fun i => thermal (H i) (U i * A i) β) l (𝓝 0) := by
  have hh := (hu.const_mul C).add
    ((tendsto_inv_atTop_zero.comp p.waiting).const_mul (M * rootCost k K C β))
  rw [mul_zero,mul_zero,add_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg) ?_ hh
  filter_upwards [p.energy,p.average,p.adjoint,hn] with i ei ai bi ni
  have hi := p.scale i
  have hr := right_average (B:=U i) (t:=0) ai bi (p.hermitian i) ei p.temp.le hi
  rw [translate_zero] at hr
  refine hr.trans (add_le_add_right
    ((mul_le_mul_of_nonneg_right ni (div_nonneg (Real.sqrt_nonneg _) hi.le)).trans_eq ?_) _)
  change R i / t i * M * (rootCost k K C β/R i) = M * rootCost k K C β * (t i)⁻¹
  rw [div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem crossing_small : Tendsto (fun i =>
    thermal (H i) (crossing (H i) (A i) (R i) (t i)) β) l (𝓝 0) := by
  have hv := crossed_limit (x:=t) (y:=fun _ => 0) (Eventually.of_forall p.hermitian)
    p.energy p.reversed.average p.reversed.adjoint p.average p.adjoint
    (Eventually.of_forall p.scale) p.temp p.waiting p.early
    (Eventually.of_forall fun _ => Set.right_mem_uIcc)
    (Eventually.of_forall fun _ => Set.left_mem_uIcc)
  apply hv.congr
  intro i
  rw [crossing,jump_star,translate_zero,←thermal_neg (p.hermitian i)]
  apply congrArg (fun Z => thermal (H i) Z β)
  apply ContinuousLinearMap.ext
  intro v
  simp only [neg_apply,sub_apply,mul_apply_eq_comp,map_neg]
  abel

theorem last_term : Tendsto (fun i =>
    thermal (H i) (crossing (H i) (A i) (R i) (t i) * A i) β) l (𝓝 0) := by
  refine p.right_small (M:=4*C*C) ?_ p.crossing_small
  filter_upwards [p.average,p.time] with i ai ti
  exact crossing_norm (p.hermitian i) ai (p.scale i) ti

theorem tangent : Tendsto (fun i =>
    thermal (H i) (tangentError (H i) (A i) (R i) (t i)) β) l (𝓝 0) := by
  have ht := thermal_smul_limit p.hermitian (2:ℂ)⁻¹
    (thermal_add_limit p.hermitian
      (thermal_add_limit p.hermitian p.radial_left p.radial_right) p.last_term)
  exact ht.congr fun i => congrArg (fun Z => thermal (H i) Z β)
    (tangent_identity (p.hermitian i) _ _ _).symm

theorem tangent_prepared
    (hq : ∀ i, (Q i).toLinearMap.IsSymmetric) (hc : ∀ i, Commute (H i) (Q i))
    (ha : ∀ i, Charged (Q i) (A i) 1)
    (hf : ∀ i T, Commute (Q i) T → mean (σ i) T = gibbs (H i) T β) :
    Tendsto (fun i => Ward.prepared (σ i)
      (tangentError (H i) (A i) (R i) (t i))) l (𝓝 0) :=
  p.tangent.congr fun i => ((tangent_charge (p.hermitian i) (hc i) (hq i) (ha i)).fixed
    (hq i) (hf i)).symm

end OrderedPath
end Squeezing.Velocity
