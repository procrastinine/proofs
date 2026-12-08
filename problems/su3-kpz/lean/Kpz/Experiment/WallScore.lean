import Kpz.Experiment.WallDensity
import Kpz.Experiment.MeasurementCharge
import Mathlib.Analysis.Complex.RealDeriv
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter Set Finset Matrix Real
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

theorem wallDensity_positive {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) {μ : ℝ}
    (hμ : |μ| * ‖q‖ ≤ 1) (b : ℤ) (L : ℕ) : (wallDensity q μ b L).PosSemidef := by
  have pos (x : ℤ) : 0 ≤ wallSite q μ x := by
    let M := ((μ*wallSign x:ℝ):ℂ) • q
    have hs : IsSelfAdjoint M := by change Mᴴ=M; simp [M,conjTranspose_smul,hH]
    have hs' : |wallSign x|=1 := by unfold wallSign; split_ifs <;> norm_num
    have hnorm : ‖M‖ ≤ 1 := by simpa [M,norm_smul,Real.norm_eq_abs,abs_mul,hs'] using hμ
    have he := IsSelfAdjoint.neg_algebraMap_norm_le_self M hs
    have hz : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) ‖M‖ ≤ 1 := by
      simpa using algebraMap_mono (Matrix (Fin d) (Fin d) ℂ) hnorm
    change 0 ≤ 1+M
    exact neg_le_iff_add_nonneg'.mp ((neg_le_neg hz).trans he)
  choose X hX using fun j : Fin L => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (pos (b+j))
  have he : wallDensity q μ b L=(tpv X)ᴴ*tpv X := by
    rw [tpv_conjTranspose,tpv_mul]
    exact congrArg tpv (funext fun j => hX j)
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

def wallScore (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) :=
  ∑ j : Fin L, (wallSign (b+j) : ℂ) • loc j q

private lemma wallScore_herm {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (b : ℤ) (L : ℕ) :
    (wallScore q b L)ᴴ=wallScore q b L := by
  simp [wallScore,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,conjTranspose_loc,hH]

private theorem wallDensity_derivative_entry (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) (i j : Cfg d L) :
    HasDerivAt (fun μ => wallDensity q μ b L i j) (wallScore q b L i j) 0 := by
  classical
  have h (x : Fin L) : HasDerivAt (fun μ => wallSite q μ (b+x) (i x) (j x))
      ((wallSign (b+x) : ℂ)*q (i x) (j x)) 0 := by
    have hμ := ((hasDerivAt_id (0:ℝ)).mul_const (wallSign (b+x))).ofReal_comp.mul_const (q (i x) (j x))
    simpa [wallSite] using hμ.const_add ((1:Matrix (Fin d) (Fin d) ℂ) (i x) (j x))
  have hh := HasDerivAt.fun_finsetProd (u := univ) (fun x _ => h x)
  convert hh using 1 <;> try rfl
  simp only [wallScore,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,wallSite,zero_mul,Complex.ofReal_zero,zero_smul,add_zero]
  apply sum_congr rfl
  intro x _
  rw [←tpv_update_one, tpv,←Finset.mul_prod_erase _ _ (mem_univ x),Function.update_self]
  have hprod : (∏ k ∈ univ.erase x, Function.update (fun _ : Fin L => (1:Matrix (Fin d) (Fin d) ℂ)) x q k (i k) (j k)) =
      ∏ k ∈ univ.erase x, (1:Matrix (Fin d) (Fin d) ℂ) (i k) (j k) := by
    apply prod_congr rfl; intro k hk; rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [hprod]; ring

/-- The derivative of the biased finite-block trace pairs the actual observable with the
signed sum of the one-site charges. -/
theorem wallExpectation_hasDerivAt {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q)
    (b : ℤ) (L : ℕ) (A : Hs d) :
    HasDerivAt (fun μ => wallExpectation q μ b L A) (⟪emb b L (wallScore q b L), A⟫_ℂ).re 0 := by
  let X := toMat b L A
  let c := ((d:ℂ)^L)⁻¹
  have he (μ : ℝ) : wallExpectation q μ b L A =
      (c * ∑ i, ∑ j, wallDensity q μ b L i j * X j i).re := by
    rw [wallExpectation,inner_emb_left,inner_emb,wallDensity_hermitian hH]
    rfl
  have hs : (⟪emb b L (wallScore q b L), A⟫_ℂ).re =
      (c * ∑ i, ∑ j, wallScore q b L i j * X j i).re := by
    rw [inner_emb_left,inner_emb,wallScore_herm hH]
    rfl
  simp_rw [he,hs]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((HasDerivAt.fun_sum (u := univ) (fun i _ =>
    HasDerivAt.fun_sum (u := univ) (fun j _ => (wallDensity_derivative_entry q b L i j).mul_const (X j i)))).const_mul c)

end Kpz.Experiment

