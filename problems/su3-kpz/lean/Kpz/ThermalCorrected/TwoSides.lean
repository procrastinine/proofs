import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Splitting a vector between two subalgebras

Consider two projections that are contractions for two norms: a Hilbert norm,
for which they are orthogonal, and an operator norm. Suppose that the pairing
of a vector with the first range is controlled by the distance from the
second range. Then the vector is a sum of two parts. The first part is
annihilated by the second projection and the first projection of the other
part is small. The first part is small in the Hilbert norm, and its operator
norm is bounded by the inverse of the accuracy.
-/

noncomputable section
open scoped InnerProductSpace
namespace Kpz.ThermalCorrected

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A projection that is orthogonal in the Hilbert norm and a contraction in operator norm. -/
structure SidedProjection (ι : A →ₗ[ℂ] V) (E : A →L[ℂ] A) : Prop where
  contraction : ‖E‖ ≤ 1
  idempotent : ∀ x, E (E x) = E x
  symmetric : ∀ x y, ⟪ι (E x),ι y⟫_ℂ = ⟪ι x,ι (E y)⟫_ℂ

theorem two_sides {ι : A →ₗ[ℂ] V} {E F : A →L[ℂ] A} (hE : SidedProjection ι E) (hF : SidedProjection ι F)
    {v : A} {a z κ : ℝ} (hz : 0 < z)
    (h : ∀ x, E x = x → ‖x‖ ≤ ‖v‖/z → ‖⟪ι x,ι v⟫_ℂ‖ ≤ a*‖ι (x-F x)‖+κ) :
    ∃ y, F y = 0 ∧ ‖y‖ ≤ 2*(‖v‖/z) ∧ ‖ι y‖^2 ≤ a^2+2*κ ∧ ‖ι (E (v-y))‖^2 ≤ z*(a^2+κ) ∧
      ∀ V₀ : Submodule ℂ A, IsClosed (V₀ : Set A) → (∀ x ∈ V₀, E x ∈ V₀) → (∀ x ∈ V₀, F x ∈ V₀) → v ∈ V₀ → y ∈ V₀ := by
  -- the resolvent
  let T : A →L[ℂ] A := ((1+z : ℝ) : ℂ)⁻¹•(E.comp F)
  have hn : ‖(((1+z : ℝ) : ℂ))⁻¹‖ = (1+z)⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hz₁ : ((1+z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hEF : ‖E.comp F‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ hE.contraction (norm_nonneg _) hF.contraction)
  have hT : ‖T‖ < 1 := by
    have h₁ : ‖T‖ = ‖(((1+z : ℝ) : ℂ))⁻¹‖*‖E.comp F‖ := norm_smul _ _
    rw [h₁,hn]
    refine (mul_le_of_le_one_right (inv_nonneg.mpr (by linarith)) hEF).trans_lt ?_
    exact inv_lt_one_of_one_lt₀ (by linarith)
  let R : A →L[ℂ] A := ∑' n : ℕ, T^n
  let x := ((1+z : ℝ) : ℂ)⁻¹•R (E v)
  have hR : (1-T)*R = 1 := mul_neg_geom_series T hT
  have hx : ((1+z : ℝ) : ℂ)•x-E (F x) = E v := by
    have h₁ : R (E v)-((1+z : ℝ) : ℂ)⁻¹•E (F (R (E v))) = E v := congrArg (fun S : A →L[ℂ] A => S (E v)) hR
    have h₂ : E (F x) = ((1+z : ℝ) : ℂ)⁻¹•E (F (R (E v))) := by simp only [x,map_smul]
    rw [h₂]
    simp only [x,smul_smul,mul_inv_cancel₀ hz₁,one_smul]
    exact h₁
  have hEx : E x = x := by
    have h₁ : ((1+z : ℝ) : ℂ)•x = E (v+F x) := by rw [map_add,← hx]; abel
    have h₂ : x = ((1+z : ℝ) : ℂ)⁻¹•E (v+F x) := by rw [← h₁,smul_smul,inv_mul_cancel₀ hz₁,one_smul]
    rw [h₂,map_smul,hE.idempotent]
  have hxn : ‖x‖ ≤ ‖v‖/z := by
    have h₁ : ‖((1+z : ℝ) : ℂ)•x‖ ≤ ‖x‖+‖v‖ := by
      have h₂ : ((1+z : ℝ) : ℂ)•x = (E.comp F) x+E v := by rw [← hx,ContinuousLinearMap.comp_apply]; abel
      rw [h₂]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((E.comp F).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hEF)
      · exact (E.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hE.contraction)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)] at h₁
    rw [le_div_iff₀ hz]
    linarith
  have hxV (V₀ : Submodule ℂ A) (hc : IsClosed (V₀ : Set A)) (h₁ : ∀ x ∈ V₀, E x ∈ V₀) (h₂ : ∀ x ∈ V₀, F x ∈ V₀) (hv : v ∈ V₀) : x ∈ V₀ := by
    have h₃ (n : ℕ) : (T^n) (E v) ∈ V₀ := by
      induction n with
      | zero => exact h₁ _ hv
      | succ n ih =>
        rw [pow_succ']
        exact V₀.smul_mem _ (h₁ _ (h₂ _ ih))
    have h₄ : HasSum (fun n : ℕ => (T^n) (E v)) (R (E v)) :=
      (ContinuousLinearMap.apply ℂ A (E v)).hasSum (summable_geometric_of_norm_lt_one hT).hasSum
    exact V₀.smul_mem _ (hc.mem_of_tendsto h₄ (Filter.Eventually.of_forall fun s => V₀.sum_mem fun n _ => h₃ n))
  clear_value x
  -- the energy identity
  have hq : ‖ι (x-F x)‖^2+z*‖ι x‖^2 = (⟪ι x,ι v⟫_ℂ).re := by
    have h₁ : ⟪ι x,ι v⟫_ℂ = ⟪ι x,ι (E v)⟫_ℂ := by rw [← hE.symmetric,hEx]
    have h₂ : ⟪ι x,ι (E (F x))⟫_ℂ = ⟪ι x,ι (F x)⟫_ℂ := by rw [← hE.symmetric,hEx]
    have h₃ : ⟪ι (F x),ι (F x)⟫_ℂ = ⟪ι x,ι (F x)⟫_ℂ := by rw [hF.symmetric,hF.idempotent]
    have h₄ : ⟪ι (F x),ι x⟫_ℂ = ⟪ι x,ι (F x)⟫_ℂ := hF.symmetric x x
    rw [h₁,← hx,map_sub,map_sub,map_smul,inner_sub_right (ι x) (((1+z : ℝ) : ℂ)•ι x),inner_smul_right,h₂,← inner_self_eq_norm_sq (𝕜:=ℂ),
      ← inner_self_eq_norm_sq (𝕜:=ℂ),inner_sub_left,inner_sub_right,inner_sub_right,h₃,h₄]
    simp only [RCLike.re_to_complex,Complex.sub_re,Complex.re_ofReal_mul]
    ring
  have hb : ‖ι (x-F x)‖^2+z*‖ι x‖^2 ≤ a*‖ι (x-F x)‖+κ := by
    rw [hq]
    exact ((Complex.re_le_norm _)).trans (h x hEx hxn)
  have hs := sq_nonneg (a-‖ι (x-F x)‖)
  have hs' := sq_nonneg (a-2*‖ι (x-F x)‖)
  have hzx : 0 ≤ z*‖ι x‖^2 := by positivity
  refine ⟨x-F x,by rw [map_sub,hF.idempotent,sub_self],?_,by nlinarith,?_,fun V₀ hc h₁ h₂ hv =>
    V₀.sub_mem (hxV V₀ hc h₁ h₂ hv) (h₂ _ (hxV V₀ hc h₁ h₂ hv))⟩
  · refine (norm_sub_le _ _).trans ?_
    have := (F.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hF.contraction)
    linarith
  · have h₁ : E (v-(x-F x)) = (z : ℂ)•x := by
      rw [map_sub,map_sub,hEx,← hx,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
      abel
    rw [h₁,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,mul_pow,sq z,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    nlinarith [sq_nonneg a,sq_nonneg ‖ι (x-F x)‖]

end Kpz.ThermalCorrected
