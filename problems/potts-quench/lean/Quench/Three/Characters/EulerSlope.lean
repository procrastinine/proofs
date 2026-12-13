module

public import Quench.Three.Characters.RankOne
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The first derivative of the Euler product at the origin

Each finite nonempty product has derivative minus one at zero.
Local uniform convergence preserves this derivative.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex ModularForm

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

def eulerFinite (n : ℕ) (q : ℂ) := ∏ j ∈ range n, (1-q^(j+1))

theorem eulerFinite_slope (n : ℕ) : HasDerivAt (eulerFinite (n+1)) (-1) 0 := by
  induction n with
  | zero =>
    rw [show eulerFinite (0+1) = fun q => 1-q by funext q;simp [eulerFinite]]
    simpa only using (hasDerivAt_id' (0:ℂ)).const_sub 1
  | succ n ih =>
    have h : HasDerivAt (fun q : ℂ => 1-q^(n+2)) 0 0 := by
      simpa using ((hasDerivAt_id' (0:ℂ)).pow (n+2)).const_sub 1
    have he : eulerFinite (n+1+1) = fun q => eulerFinite (n+1) q * (1-q^(n+2)) :=
      funext fun _ => prod_range_succ _ _
    rw [he]
    have hh := ih.mul h
    simp only [zero_pow (by omega : n+2 ≠ 0),sub_zero,mul_one,mul_zero,add_zero] at hh
    exact hh

theorem eulerProduct_slope : HasDerivAt eulerProduct (-1) 0 := by
  have ht : TendstoLocallyUniformlyOn eulerFinite eulerProduct atTop (Metric.ball 0 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
      |>.tendstoLocallyUniformlyOn_finsetRange
  have hd : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (eulerFinite n) (Metric.ball 0 1) := by
    refine .of_forall fun n => ?_
    change DifferentiableOn ℂ (fun q : ℂ => ∏ j ∈ range n, (1-q^(j+1))) _
    fun_prop
  have hh := (ht.deriv hd Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self one_pos)
  have he : deriv eulerProduct 0 = -1 := by
    refine tendsto_nhds_unique hh (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (eulerFinite_slope k).deriv
  rw [← he]
  exact eulerProduct_diff.hasDerivAt

theorem euler_slope :
    Tendsto (fun z => (euler z-1) / turn 1 z) ∞ᵢ (𝓝 (-1)) := by
  have ht : Tendsto (turn 1) ∞ᵢ (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨turn_zero one_pos,.of_forall fun _ => exp_ne_zero _⟩
  refine ((hasDerivAt_iff_tendsto_slope.mp eulerProduct_slope).comp ht).congr fun z => ?_
  rw [Function.comp_apply,slope_def_field,sub_zero,euler_product,eulerProduct_zero]

theorem Expansion.tail {c : ℕ → ℂ} {F : ℂ → ℂ} (h : Expansion c F) :
    Expansion (fun n => c (n+1)) (fun z => (F z-c 0)/turn 1 z) := by
  intro z hz
  have he := h z hz
  rw [← hasSum_nat_add_iff' 1,sum_range_one,Nat.cast_zero,
    show turn 0 z = 1 by simp [turn],mul_one] at he
  refine (he.div_const (turn 1 z)).congr_fun fun n => ?_
  dsimp only
  rw [Nat.cast_add,Nat.cast_one,turn_add,← mul_assoc,mul_div_cancel_right₀ _
    (show turn 1 z ≠ 0 from exp_ne_zero _)]

end Quench.Potts.Three.Modular
end
