import Kpz.ModeExclusion.PulseComparison

/-!
# Two marked windows of unequal sizes

A fine window approximates the exact spacetime translate while a
coarser one describes the sampled product. The common separation
estimate is applied at the finer resolution for both windows.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}

open JointRows
variable [NeZero (d-1)]

def comparisonError (A H L u : ℝ) := windowRemainder A H L*u^(-(1/3:ℝ))

lemma smaller_budget {D E : ℝ} (hd : 1 ≤ D) (he : D ≤ E)
    (hh : 1 ≤ H) (hn : 1 ≤ N) (δ : ℝ) :
    listBudget D H N δ ≤ listBudget E H N δ := by
  unfold listBudget
  have := moment18_nonneg
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) ?_
  positivity

lemma list_size_positive (hh : 1 ≤ H) (hu : 4 < u) (x y : ℝ) :
    1 ≤ H*((1+|x|+|y|)*u)^6 := by
  exact one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by linarith [abs_nonneg x,abs_nonneg y]) (by linarith)))

lemma compare_sizes (hh : 1 ≤ H) (hu : 4 < u) (hv : 4 < v) (hv' : v ≤ u) (x y t : ℝ) :
    H*((1+|x|+|y|)*u)^6 + H*((1+|0|+|t|)*v)^6 ≤ pairSize H u u x (|y|+|t|) := by
  have h₁ := abs_nonneg y
  have h₂ := abs_nonneg t
  have h₃ := abs_nonneg x
  unfold pairSize
  rw [abs_of_nonneg (add_nonneg h₁ h₂),abs_zero]
  gcongr <;> linarith

structure Reference (J : JointRows hS q Q κ) (hb : UniformBounds C d B) (H δ A u N : ℝ) : Prop where
  theory : J.VectorTheory hb H δ A
  fine : 4 < u
  large : u^A ≤ N

namespace Reference

variable (h : Reference J hb H δ A u N)
include h

omit [IsMarkovKernel κ] in
lemma scale : J.VectorScale hb H δ N := h.theory.scales u h.fine N h.large

lemma window (hv : 4 < v) (hv' : v ≤ u) : Cell.Window C d B v⁻¹ N :=
  h.scale.window (by positivity) (small_inv hv)
    (h.theory.power.wide h.fine h.large (by linarith) (by linarith))

lemma realized (hv : 4 < v) (hv' : v ≤ u) (x t : ℝ) :
    (windowLaw C d hb.one (inv_pos.mpr (by linarith : 0 < v)) x t).Realization J
      (J.windowField C (inv_pos.mpr (by linarith : 0 < v)) N x t) N (N^δ)
      (H*((1+|x|+|t|)*v)^6) := by
  have he := J.realization (h.window hv hv') (zero_lt_one.trans_le h.scale.test.lower)
    h.scale.large (h.theory.power.separated h.fine h.large (by linarith : v ≤ 2*u)) x t
  simpa only [div_inv_eq_mul] using he

lemma paired (hv : 4 < v) (hv' : v ≤ u)
    (hL : 1 ≤ L) (hx : 1+|x|+|y|+|t| ≤ L) :
    let hu := inv_pos.mpr (by linarith [h.fine] : 0 < u)
    let hw := inv_pos.mpr (by linarith : 0 < v)
    let F := J.windowMean hb hu N x y * J.windowMean hb hw N 0 t
    let Z := ((windowLaw C d hb.one hu x y).both (windowLaw C d hb.one hw 0 t)).cost Q
    Integrable (deviation F) (brillouin ⊗ₘ κ) ∧
      |expense κ N F-Z| ≤ comparisonError A H L u := by
  intro hu hw F Z
  have h₁ := h.theory.one
  have hd := (list_size_positive h₁ h.fine x y).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ H*((1+|0|+|t|)*v)^6))
  obtain ⟨hi,he⟩ := (h.realized h.fine le_rfl x y).estimate_pair
    (h.realized hv hv' 0 t) hd h.scale.test h.scale.budget
  refine ⟨hi,he.trans ((smaller_budget hd (compare_sizes h₁ h.fine hv hv' x y t) h₁
    h.scale.test.scale δ).trans ?_)⟩
  have hp := h.theory.power
  apply pair_budget h.fine le_rfl (by linarith [h.fine]) hp.growth hp.positive hp.error h₁ hL h.large
  rw [abs_of_nonneg (add_nonneg (abs_nonneg y) (abs_nonneg t))]
  exact (by linarith : 1+|x|+(|y|+|t|) ≤ L).trans
    (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (by linarith [h.fine]) (by norm_num)))

lemma single (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L) :
    let hu := inv_pos.mpr (by linarith [h.fine] : 0 < u)
    let F := J.windowMean hb hu N x t
    let Z := (windowLaw C d hb.one hu x t).cost Q
    Integrable (deviation F) (brillouin ⊗ₘ κ) ∧
      |expense κ N F-Z| ≤ comparisonError A H L u := by
  intro hu F Z
  have h₁ := h.theory.one
  have hd := list_size_positive h₁ h.fine x t
  obtain ⟨hi,he⟩ := (h.realized h.fine le_rfl x t).estimate hd h.scale.test h.scale.budget
  have hu' : 0 < u := by linarith [h.fine]
  have hl : H*((1+|x|+|t|)*u)^6 ≤ pairSize H u u x t := le_add_of_nonneg_right (by positivity)
  refine ⟨hi,he.trans ((smaller_budget hd hl h₁ h.scale.test.scale δ).trans ?_)⟩
  have hp := h.theory.power
  apply pair_budget h.fine le_rfl (by linarith) hp.growth hp.positive hp.error h₁ hL h.large
  exact hx.trans (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow (by linarith [h.fine]) (by norm_num)))

end Reference
end Kpz.ModeExclusion
