module

public import Kpz.Profile.WaveSquareShiftedAverage
public import Kpz.Profile.WaveSquareBand

/-!
# Exponential decay of the regular columns

After moving the integral to either bounding circle, the denominator
of the divided difference stays at least one fifth away from zero.
Thus a uniform bound on the two-point kernel suffices.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {g : ℂ × ℂ → ℂ} {C : ℝ}

lemma annular_value (h : DifferentiableOn ℂ g nonzero) (hc : 0 ≤ C)
    (hb : ∀ p ∈ band, ‖g p‖ ≤ C) (x : Point) (j : ℤ) :
    ‖Kernels.column (correction h) j x‖ ≤ 30*C*(0.95:ℝ)^(4*j.natAbs) := by
  let a := mode 1 x
  let f := fun b : ℂ => g (a,b)
  have ha : ‖a‖ = 1 := active_norm _ _
  have hd : DifferentiableOn ℂ f {z : ℂ | z ≠ 0} := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (h.differentiableAt (punctured.mem_nhds
      (show (a,z) ∈ nonzero from ⟨active _ _,hz⟩))).comp z
        ((differentiableAt_const _).prodMk differentiableAt_id)
  have he : DifferentiableOn ℂ (dslope f a) {z : ℂ | z ≠ 0} :=
    (Complex.differentiableOn_dslope (isOpen_ne.mem_nhds (active 1 x))).mpr hd
  apply weighted_average (g:=fun z => 2*z*dslope f a z) (by positivity)
  · intro z hz
    exact ((differentiableAt_const _).mul differentiableAt_id).mul
      (he.differentiableAt (isOpen_ne.mem_nhds hz))
  intro z hz
  have hm : (a,z) ∈ band := ⟨ha,by rcases hz with hz|hz <;> rw [hz] <;> norm_num⟩
  have hn : 1/5 ≤ ‖z-a‖ := by
    rcases hz with hz|hz
    · linarith only [norm_sub_norm_le a z,norm_sub_rev z a,ha,hz]
    linarith only [norm_sub_norm_le z a,ha,hz]
  have hy : ‖dslope f a z‖ ≤ 10*C := by
    apply le_of_mul_le_mul_left _ (show 0 < ‖z-a‖ by linarith)
    rw [← norm_mul,← smul_eq_mul,sub_smul_dslope]
    have hx : (a,a) ∈ band := ⟨ha,by rw [ha]; norm_num⟩
    refine (norm_sub_le _ _).trans ((add_le_add (hb _ hm) (hb _ hx)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hn hc]
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hm.2.2 zero_le_two) hy
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem annular_column (h : DifferentiableOn ℂ g nonzero) (hc : 0 ≤ C)
    (hb : ∀ p ∈ band, ‖g p‖ ≤ C) (j : ℤ) :
    ‖Kernels.lift (correction h) j‖ ≤ 30*C*(0.95:ℝ)^(4*j.natAbs) := by
  change ‖ContinuousMap.toLp 2 law ℂ (Kernels.column (correction h) j)‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [toLp_norm]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const ((30*C*(0.95:ℝ)^(4*j.natAbs))^2)) ?_).trans_eq (by simp)
  exact .of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (annular_value h hc hb x j) 2

end Kpz.Profile.UniformColour.Certificate.Square.Circle
