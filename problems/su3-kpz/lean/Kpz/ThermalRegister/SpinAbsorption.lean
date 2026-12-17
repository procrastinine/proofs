import Kpz.ThermalRegister.SpinRegimes

/-!
# Absorption for a graded cominuscule family at zero rapidity

Under finite tensor-product and Levi branching data, the tracial
sector chain has a supersolution of size T s² log(2s). The time
factor and width threshold are independent of the dimensions of the
register, the number of its sectors, and their multiplicities as
Levi representations.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ}

variable {M U : Type} [Fintype M] [Fintype U] {P : PairSpectrum A S.V M}
  {root : M} {z : ℝ → M → ℂ} {Q : PairSpectrum A B U} {D C L₀ : ℝ} {g : U → ℤ}

open Filter

def orbitCost (S : Setting N d) (Γ : LongRoots I L) (δ : J → L → ℝ)
    (ω ρ ρ₀ : L → ℝ) (D : ℝ) :=
  overlapCost S (leviRank Γ) (leviCost Γ δ ρ₀ S.𝔤.Cadj) D (2*(ρ ⬝ᵥ ω))

def raySize (ω ρ : L → ℝ) := ω ⬝ᵥ ω + 2*(ρ ⬝ᵥ ω)

lemma raySize_positive (hdm : DominantRay ω ρ) : 0 < raySize ω ρ :=
  add_pos_of_pos_of_nonneg hdm.nonzero (mul_nonneg (by norm_num) hdm.positive)

lemma ray_bounds (hdm : DominantRay ω ρ) (hs : 1 ≤ s)
    (hA : N*A.cT = rootCasimir ρ (s • ω)) :
    (ω ⬝ᵥ ω)*s^2 ≤ N*A.cT ∧ N*A.cT ≤ raySize ω ρ*s^2 := by
  rw [hA,rootCasimir_scale,raySize,add_mul]
  have hr := hdm.positive
  have hp : 0 < s := zero_lt_one.trans_le hs
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hs two_ne_zero) (by positivity))⟩

lemma scaled_threshold {r W J K F : ℝ} (hr : 1 ≤ r)
    (w : WidthRange S (ω ⬝ᵥ ω) (r^4*W) C L₀ D J K F s) :
    32 * (N*S.V.cT) * (Real.sqrt (N*S.V.cT*W) * s) ≤ (s/(2*r))^2 := by
  have he : Real.sqrt (N*S.V.cT*(r^4*W)) = r^2 * Real.sqrt (N*S.V.cT*W) := by
    rw [show N*S.V.cT*(r^4*W) = (r^2)^2 * (N*S.V.cT*W) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  have h := w.threshold
  rw [he] at h
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith

theorem zero_hit (h : P.Labels root z)
    (G : GradingRoots Γ δ β ω ρ ρ₀ S.𝔤.Cadj)
    (hc : 0 ≤ C) (hd : 0 ≤ D) {F r : ℝ}
    (w : WidthRange S (ω ⬝ᵥ ω) (r^4*raySize ω ρ) C L₀ D (leviRank Γ)
      (orbitCost S Γ δ ω ρ ρ₀ D) F s)
    (hr : SiteGaps P s C L₀ r)
    (hq : AdjointBands Q g s D)
    (hb : IsAdjoint B)
    (T : LeviBranch A B x s Γ δ ω ρ₀ R) (hω : x ⬝ᵥ x = ω ⬝ᵥ ω)
    (hl : WeightLine A s x H) (hw : B.act x*B.act x*B.act x=B.act x)
    (hA : N*A.cT = rootCasimir ρ (s • ω))
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (he' : ∀ i, i ≠ 0 → 1 ≤ e i) :
    Absorbs (A:=A) Sec (spectralGate h 0) (time F (jumpFactor S)*s^2*Real.log (2*s)) := by
  have hw' := raySize_positive G.ray
  have hs := w.width
  have hs' : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨hmin,hmax⟩ := ray_bounds G.ray hs hA
  have ha := lt_of_lt_of_le (mul_pos G.ray.nonzero (sq_pos_of_pos hs')) hmin
  have hp := hr.positive
  have hmax' : r^2*(N*A.cT) ≤ r^4*raySize ω ρ*s^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hmax (sq_nonneg r)
    have h₂ : r^2 ≤ r^4 := pow_le_pow_right₀ hp (by norm_num)
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (mul_nonneg hw'.le (sq_nonneg s))]
  have hbound := (le_mul_of_one_le_left ha.le (one_le_pow₀ hp)).trans hmax'
  rw [← div_one (time _ _ * _ * _)]
  apply moment_hit (spectral_rotates h 0) he w.positive hs one_pos le_rfl w.time_scale
    (w.size hbound)
  intro i hi
  rcases le_total (128*(N*S.V.cT)*r^2*e i) (s^2) with hsmall | hlarge
  · right
    have ht := drift_basic h hr hq hb hs hc w.edge hd w.bands ha he i
    refine ⟨average_scale w (eigen_nonneg he i) ht, variance_scale w (he' i hi) ha hbound ?_⟩
    have hv := site_positive S
    have hh : N*S.V.cT*(N*A.cT) ≤ (Real.sqrt (N*S.V.cT*raySize ω ρ)*s)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc (N*S.V.cT) (raySize ω ρ)]
      exact mul_le_mul_of_nonneg_left hmax hv.le
    exact small_variance h (by positivity) hr.gradient he ha
      (w.coefficient.trans (mul_le_mul_of_nonneg_left hmin S.cV_pos.le))
      (by positivity) hh (scaled_threshold hp w) i (by
        rw [div_pow,le_div_iff₀ (by positivity)]; linarith)
  left
  exact penalty_scale w G.ray.nonzero (by positivity) (leviRank_pos Γ) hc hd
    ((eigen_upper he i).trans (mul_le_mul_of_nonneg_left hbound (by norm_num)))
    (degree_large hp hω G.ray.nonzero (by positivity) hs ha hmax' hlarge)
    (drift_penalty h hr hq hb hs hc w.edge hd w.bands ha he G T hω hl hw hA i)

theorem time_positive (S : Setting N d) {F : ℝ} (hf : 1 ≤ F) :
    0 < time F (jumpFactor S) := by
  have hj : 1 ≤ jumpFactor S := (by norm_num : (1:ℝ) ≤ 2).trans (jumpFactor_lower S)
  have hh := (factor_bounds hf hj).2.2
  have hF := zero_lt_one.trans_le hf
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact mul_pos (zero_lt_one.trans_le hh) (by positivity)

end Casimir

end Kpz.ThermalRegister
