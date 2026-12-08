import Kpz.Experiment.FiniteChain
import Kpz.Experiment.CurrentLimit
import Mathlib.Analysis.Calculus.Deriv.Star

/-! A normalized Hilbert–Schmidt comparison for unitary counting cocycles. -/
noncomputable section
open Matrix Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

theorem pad_identity {r L o : ℕ} (h : o+r ≤ L) (b : ℤ) :
    padL d b L o r 1 = 1 := by
  rw [padL_apply,← tpv_one (d:=d) (m:=r),toMat_emb_tpv h]
  have eq : padF L o (fun _ : Fin r => (1 : Matrix (Fin d) (Fin d) ℂ)) = fun _ => 1 := by
    funext j; simp [padF]
  rw [eq,tpv_one]

theorem pad_adjoint {r L o : ℕ} (b : ℤ) (X : Matrix (Cfg d r) (Cfg d r) ℂ) :
    padL d b L o r Xᴴ = (padL d b L o r X)ᴴ := by
  let R := (realPart X : Matrix (Cfg d r) (Cfg d r) ℂ)
  let J := (imaginaryPart X : Matrix (Cfg d r) (Cfg d r) ℂ)
  have hR : Rᴴ = R := (realPart X).property
  have hJ : Jᴴ = J := (imaginaryPart X).property
  have herm (Y : Matrix (Cfg d r) (Cfg d r) ℂ) (hy : Yᴴ = Y) :
      (padL d b L o r Y)ᴴ = padL d b L o r Y :=
    toMat_hermitian (emb_mem_Hset hy) _ _
  have eq : R+Complex.I • J = X := realPart_add_I_smul_imaginaryPart X
  rw [← eq,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hR,hJ,map_add,map_smul,
    map_add,map_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,herm R hR,herm J hJ]

theorem pad_unitary {r L o : ℕ} (h : o+r ≤ L) (b : ℤ) {X : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hX : X ∈ unitary _) : padL d b L o r X ∈ unitary _ := by
  rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,← pad_adjoint,← padL_mul h,← padL_mul h]
  have hp := Unitary.mem_iff.mp hX
  simp only [Matrix.star_eq_conjTranspose] at hp
  rw [hp.1,hp.2,pad_identity h]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 450000 in
/-- Two interaction-picture propagators can be compared using the normalized
Hilbert–Schmidt distance of their generators, independently of the volume. -/
theorem compare_counting (b : ℤ) {L : ℕ}
    (W V A B : ℝ → Matrix (Cfg d L) (Cfg d L) ℂ)
    (hW : ∀ s, W s ∈ unitary _) (hV : ∀ s, V s ∈ unitary _)
    (hW₀ : W 0 = 1) (hV₀ : V 0 = 1) (hB : ∀ s, (B s)ᴴ = B s)
    (hAcont : Continuous A) (hBcont : Continuous B)
    (hWd : ∀ s, HasDerivAt W (Complex.I • (W s * A s)) s)
    (hVd : ∀ s, HasDerivAt V (Complex.I • (V s * B s)) s)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖emb b L (W t) - emb b L (V t)‖ ≤
      ∫ s in (0:ℝ)..t, ‖emb b L (A s) - emb b L (B s)‖ := by
  let S : Matrix (Cfg d L) (Cfg d L) ℂ →ₗ[ℝ] Matrix (Cfg d L) (Cfg d L) ℂ :=
    { toFun := star, map_add' := star_add, map_smul' := fun c x => by simp }
  let adj := S.toContinuousLinearMap
  let e := ((embL (d:=d) b L).toContinuousLinearMap).restrictScalars ℝ
  let F := fun s : ℝ => e (W s * (V s)ᴴ)
  let G := fun s : ℝ => e (Complex.I • ((W s * (A s - B s)) * (V s)ᴴ))
  have hF (s : ℝ) : HasDerivAt F (G s) s := by
    have hv := adj.hasFDerivAt.comp_hasDerivAt s (hVd s)
    change HasDerivAt (fun r => (V r)ᴴ) (Complex.I • (V s*B s))ᴴ s at hv
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hB] at hv
    have hprod := (hWd s).mul hv
    have hder : HasDerivAt (fun r => W r*(V r)ᴴ) (Complex.I • ((W s*(A s-B s))*(V s)ᴴ)) s := by
      apply hprod.congr_deriv
      simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
        Matrix.mul_assoc,smul_sub,Complex.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg,
        Matrix.mul_neg,Matrix.neg_mul,Matrix.add_mul,Matrix.mul_add,smul_add,smul_neg]
    exact e.hasFDerivAt.comp_hasDerivAt s hder
  have cW : Continuous W := continuous_iff_continuousAt.mpr fun s => (hWd s).continuousAt
  have cV : Continuous V := continuous_iff_continuousAt.mpr fun s => (hVd s).continuousAt
  have hi : IntervalIntegrable G volume 0 t := by
    apply Continuous.intervalIntegrable
    have cv : Continuous fun s => (V s)ᴴ := adj.continuous.comp cV
    have cp : Continuous fun s => (W s*(A s-B s))*(V s)ᴴ := (cW.mul (hAcont.sub hBcont)).mul cv
    exact e.continuous.comp (cp.const_smul Complex.I)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) hi
  have hi' := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=G) ht
  rw [heq] at hi'
  have hG (s : ℝ) : ‖G s‖ = ‖emb b L (A s) - emb b L (B s)‖ := by
    change ‖emb b L (Complex.I • _)‖ = ‖embL b L (A s) - embL b L (B s)‖
    rw [emb_smul,norm_smul,Complex.norm_I,one_mul,← map_sub]
    change ‖emb b L (_ * (V s)ᴴ)‖ = ‖emb b L _‖
    rw [norm_emb_mul_right b (by simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem (hV s)),
      norm_emb_mul_left b (Unitary.star_mul_self_of_mem (hW s))]
  simp_rw [hG] at hi'
  change ‖e (W t*(V t)ᴴ)-e (W 0*(V 0)ᴴ)‖ ≤ _ at hi'
  rw [hW₀,hV₀,Matrix.conjTranspose_one,Matrix.one_mul,← map_sub] at hi'
  have he : (W t - V t) * (V t)ᴴ = W t*(V t)ᴴ-1 := by
    rw [Matrix.sub_mul,show V t*(V t)ᴴ=1 from Unitary.mul_star_self_of_mem (hV t)]
  change ‖emb b L (W t*(V t)ᴴ-1)‖ ≤ _ at hi'
  rw [← he,norm_emb_mul_right b (by simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem (hV t))] at hi'
  change ‖embL b L (W t)-embL b L (V t)‖ ≤ _
  rwa [← map_sub]
end Kpz.Experiment
