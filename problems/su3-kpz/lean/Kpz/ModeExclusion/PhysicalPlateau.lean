import Kpz.ModeExclusion.PhysicalWitness

/-!
# A lower bound on the fourth-order signal of the exchange chain

At every fixed time cutoff the lower bound holds eventually in the
ordered spatial and microscopic scales. It passes to any limit of
the measured block covariance, independently of the existence of
the scalar fields in that limit.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


theorem plateau (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hy : Transfer hS ha₁ ha) {T : ℕ} (hT : 0 < T) {b : ℝ}
    (hb : b < exchangeOverlap d a 1 0 1 ^ 2 / exchangeSigma d a ^ 2) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, b ≤ lagAverage (observed q N) T M := by
  let V (p : ℕ × ℕ) := ∑ i ∈ range T,forward (probe q p.2 p.1) p.2 i
  let Y (p : ℕ × ℕ) := witness hS ha₁ ha p.2 p.1
  have hp : 0 < (T:ℝ) := by exact_mod_cast hT
  have hs := exchangeSigma_pos ha₁ ha
  have ht' : Tendsto (fun p => (⟪V p,Y p⟫_ℂ).re) spatialLimit
      (𝓝 ((T:ℝ)*exchangeOverlap d a 1 0 1)) := by
    simp only [V,sum_inner,Complex.re_sum]
    rw [show (T:ℝ)*exchangeOverlap d a 1 0 1 =
      ∑ _i ∈ range T,exchangeOverlap d a 1 0 1 by simp [nsmul_eq_mul]]
    exact tendsto_finsetSum _ fun i _ => moving_pair hS ha₁ ha hh ht hn hy i
  have he : b*(T:ℝ)^2*exchangeSigma d a^2 < ((T:ℝ)*exchangeOverlap d a 1 0 1)^2 := by
    have h := (lt_div_iff₀ (by positivity)).mp hb
    linarith only [mul_lt_mul_of_pos_left h (sq_pos_of_pos hp)]
  have h : Tendsto (fun p => ‖Y p‖^2) spatialLimit (𝓝 (exchangeSigma d a^2)) :=
    static_size hS ha₁ ha
  have hev : ∀ᶠ p in spatialLimit, b ≤ lagAverage (observed q p.2) T p.1 := by
    filter_upwards [h.eventually (lt_mem_nhds (sq_pos_of_pos hs)),
      (h.const_mul (b*(T:ℝ)^2)).eventually_lt (ht'.pow 2) he] with p hy' hp'
    rw [observed_average,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hy'
    refine hp'.le.trans ?_
    change (⟪V p,Y p⟫_ℂ).re^2 ≤ ‖V p‖^2 * ‖Y p‖^2
    rw [←mul_pow]
    exact sq_le_sq.mpr (((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (le_abs_self _))
  exact eventually_curry_iff.mp hev

theorem plateau_limit (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hy : Transfer hS ha₁ ha) {A : ℕ → ℕ → ℝ}
    (hl : ∀ t M, Tendsto (fun N => observed q N t M) atTop (𝓝 (A t M))) :
    LowerGrid (exchangeOverlap d a 1 0 1 ^ 2 / exchangeSigma d a ^ 2) (lagAverage A) := by
  intro b hb
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  filter_upwards [plateau hS ha₁ ha hh ht hn hy hT hb] with M hM
  have h : Tendsto (fun N => lagAverage (observed q N) T M) atTop (𝓝 (lagAverage A T M)) :=
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      hl (Nat.dist i j) M).div_const ((T:ℝ)^2)
  exact ge_of_tendsto h hM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : ℝ → H →ₗᵢ[ℝ] H} {L : ℝ} {W : Triple H 1 L} {F : Kernel} {f D : ℝ → ℝ}

theorem block_lower (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hy : Transfer hS ha₁ ha) (hb : BlockField U W F)
    (hs : SpinScale (correlation U W.Z W.Z) f D) (hc : Conserved U W.Z)
    (hl : ∀ t M, Tendsto (fun N => observed q N t M) atTop (𝓝 (selfGrid U W.Q t M))) :
    LowerGrid (exchangeFloor d a) (sumTest F) := by
  rw [←exchangeFloor_eq ha₁ ha,mul_div_assoc]
  exact hb.positive_of_lowerGrid hs hc (plateau_limit hS ha₁ ha hh ht hn hy hl)

end Kpz.ModeExclusion.Microscopic
