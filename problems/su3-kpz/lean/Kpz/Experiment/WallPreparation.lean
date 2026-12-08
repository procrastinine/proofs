import Kpz.Experiment.WallScore
noncomputable section
open Filter Set Finset Matrix Real
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

/-- Normalized partial trace onto any subinterval yields its product density. -/
theorem wallDensity_restrict {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0)
    (μ : ℝ) {a b : ℤ} {r L : ℕ} (h : Iv a r ⊆ Iv b L) :
    EL (Iv a r) (emb b L (wallDensity q μ b L)) = emb a r (wallDensity q μ a r) := by
  apply ext_coef
  intro w
  by_cases hw : SuppIn (Iv a r) w
  · rw [EL,cproj_apply_pos _ hw,wallDensity_coef hq μ b L (hw.trans h),wallDensity_coef hq μ a r hw]
  · rw [EL,cproj_apply_neg _ hw,emb_apply_out _ _ hw]

/-- The preparation has initial charge density +μχ on the left and −μχ on the right. -/
theorem wall_initial_polarization {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (hq : trace q=0)
    (μ : ℝ) {x b : ℤ} {L : ℕ} (h : Iv x 1 ⊆ Iv b L) :
    wallExpectation q μ b L (qv q x) = μ * wallSign x * chi q := by
  have he := inner_EL_symm (Iv x 1) (emb b L (wallDensity q μ b L)) (qv q x)
  rw [EL_of_mem (qv_mem x),wallDensity_restrict hq μ h] at he
  have hloc : wallDensity q μ x 1 = loc 0 (wallSite q μ x) := by
    rw [wallDensity,←tpv_update_one]
    congr 1
    funext i
    obtain rfl : i=0 := Subsingleton.elim _ _
    simp
  rw [wallExpectation,←he,qv,inner_emb,wallDensity_hermitian hH,hloc,loc_mul_loc,trace_loc,
      wallSite,Matrix.add_mul,one_mul,smul_mul_assoc,trace_add,hq,zero_add,trace_smul,smul_eq_mul,pow_one]
  have hdim : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have heq (z : ℂ) : (d:ℂ)⁻¹*((d:ℂ)⁻¹*((μ*wallSign x : ℝ)*z)*d) =
      (((μ*wallSign x)/(d:ℝ):ℝ):ℂ)*z := by push_cast; field_simp
  rw [heq,Complex.re_ofReal_mul,chi]
  ring
/-- Ordinary trace-one density matrix of the biased product preparation. -/
def wallState (q : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ) (b : ℤ) (L : ℕ) :=
  ((d:ℝ)^L)⁻¹ • wallDensity q μ b L

theorem wallState_trace {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q=0) (μ : ℝ) (b : ℤ) (L : ℕ) :
    trace (wallState q μ b L)=1 := by
  rw [wallState,trace_smul,wallDensity_trace hq,Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d)))

open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem wallState_positive {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) {μ : ℝ}
    (hμ : |μ| * ‖q‖ ≤ 1) (b : ℤ) (L : ℕ) : (wallState q μ b L).PosSemidef :=
  (wallDensity_positive hH hμ b L).smul (by positivity)

end Kpz.Experiment

