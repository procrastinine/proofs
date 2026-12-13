import Kpz.Profile.WaveBand

/-!
# The first-moment estimates needed for the two phases

Only the zeroth and first Green coefficients enter the wave. This
section specifies the required accuracy before multiplying them by
the spatial and temporal scales. The two second moments and the
rapidity tail are already consequences of the real rows.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell
open scoped NNReal

variable {C : Cutoff} {B M N U x t L k α ε H : ℝ}

namespace JointRows

variable {J : JointRows hS q Q κ}

/-- A fixed width tested at a single momentum. -/
structure Derivative (J : JointRows hS q Q κ) (C : Cutoff) (L M N k : ℝ) : Prop where
  space : (∫ z, |-k - J.band C 0 M (k,z)| ∂κ k) ≤
    L * Dk k^2 * M^2 * log (2*N)^7 + L * N^(-123:ℝ)
  time : (∫ z, |J.ω (k,z) - J.band C 1 M (k,z)| ∂κ k) ≤
    L * Dk k^2 * M * log (2*N)^7 + L * N^(-123:ℝ)

/-- Both first-moment bounds may have a null exception depending on the scales. -/
def DerivativeEstimate (J : JointRows hS q Q κ) (C : Cutoff) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ N : ℝ in atTop, ∀ M : ℝ, 4 ≤ M → M ≤ N →
    ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L M N k

/-- Constants independent of width, momentum and the two macroscopic coordinates. -/
structure Constants (d : ℕ) (B L H : ℝ) : Prop where
  positive : 1 ≤ L
  discrepancy : 2 * L ≤ H
  second : 2 * (densityConstant d B * windowConstant d)^2 ≤ H
  loss : densityConstant d B * windowConstant d ^ 2 ≤ H

omit [NeZero d] in
lemma Constants.one (h : Constants d B L H) : 1 ≤ H := by
  linarith [h.positive,h.discrepancy]

omit [NeZero d] in
lemma Constants.le (h : Constants d B L H) : L ≤ H := by
  linarith [h.positive,h.discrepancy]

omit [NeZero d] in
lemma Constants.square (h : Constants d B L H) :
    (densityConstant d B * windowConstant d)^2 ≤ H := by
  linarith [h.second,sq_nonneg (densityConstant d B * windowConstant d)]

lemma Constants.exists_ge (d : ℕ) (B : ℝ) (h : 1 ≤ L) (A : ℝ) :
    ∃ H : ℝ, A ≤ H ∧ Constants d B L H := by
  let U := max (2*L) (2*(densityConstant d B * windowConstant d)^2)
  let V := max A (densityConstant d B * windowConstant d ^ 2)
  exact ⟨max U V,(le_max_left _ _).trans (le_max_right _ _),h,
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

variable [IsMarkovKernel κ]

def Regular (J : JointRows hS q Q κ) (k : ℝ) :=
  J.Good k ∧ (κ k).map (fun z => J.ω (k,z)) = Sk q k ∧
    Integrable (fun z => J.ω (k,z)) (κ k)

theorem regular_ae (J : JointRows hS q Q κ) (hh : q.IsHermitian)
    (ht : trace q = 0) (hq : q ≠ 0) :
    ∀ᵐ k ∂brillouin, J.Regular k := by
  filter_upwards [J.good_ae hh ht hq,J.marginal] with k hk hm
  refine ⟨hk,hm,?_⟩
  have hι := integrable_abs_of_ward (Ik_univ hh hq ht k) (Sk_ward hh hq ht k)
  rw [← hm] at hι
  have he : Measurable fun z => J.ω (k,z) := J.frequency.comp measurable_prodMk_left
  exact (hι.comp_measurable he).mono' he.aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_eq_abs _).le)

lemma band_integrable (J : JointRows hS q Q κ) (hb : UniformBounds C d B)
    (hm : 4 ≤ M) (j : Fin 2) (k : ℝ) :
    Integrable (fun z => J.band C j M (k,z)) (κ k) :=
  (weighted_mean (μ := κ k) (g := fun z => J.phase (k,z))
    (density_integrable hb hm j) (J.measurable_phase_at k)
    (fun z r => J.phase_bound (k,z) r)).1

theorem Derivative.scaled_time (g : J.Derivative C L M N k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hk : J.Regular k) (hm : 4 ≤ M) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) :
    Integrable (fun z => |J.ω (k,z)*N^3 - N^3*J.band C 1 M (k,z)|) (κ k) ∧
    (∫ z, |J.ω (k,z)*N^3 - N^3*J.band C 1 M (k,z)| ∂κ k) ≤
      H*log (2*N)^7 * Dk k^2 * (N^3*M) + H*N^(-120:ℝ) := by
  refine ⟨((hk.2.2.mul_const _).sub ((J.band_integrable hb hm 1 k).const_mul _)).abs,?_⟩
  have he (z) : |J.ω (k,z)*N^3 - N^3*J.band C 1 M (k,z)| =
      N^3 * |J.ω (k,z) - J.band C 1 M (k,z)| := by
    rw [mul_comm (J.ω _),← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ N^3)]
  simp_rw [he,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left g.time (by positivity : 0 ≤ N^3)).trans
  have hn' := zero_lt_one.trans_le hn
  have hr : N^3 * N^(-123:ℝ) = N^(-120:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hn']
    norm_num
  calc
    _ = L * log (2*N)^7 * Dk k^2 * (N^3*M) + L * (N^3 * N^(-123:ℝ)) := by ring
    _ ≤ _ := by rw [hr]; gcongr <;> exact hc.le

end JointRows

end Kpz.Profile.Cut
