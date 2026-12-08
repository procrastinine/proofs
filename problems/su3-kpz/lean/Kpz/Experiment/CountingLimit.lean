import Kpz.Experiment.CountingComparison
import Kpz.Experiment.CountingTwist
import Kpz.Experiment.MeasurementVariance

/-! Thermodynamic limit of the unitary counting cocycle along bond-centered open chains. -/
noncomputable section
open Matrix Filter MeasureTheory
open scoped Topology InnerProductSpace Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private lemma heisenberg_cont {L : ℕ} (X : Matrix (Cfg d L) (Cfg d L) ℂ) :
    Continuous (fun s => heisenberg s X) := by
  have h : Continuous (spinUnitary d L) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_exp_smul_const (Complex.I • HI d L) s).continuousAt
  exact (h.mul continuous_const).mul (h.comp continuous_neg)

private lemma evolved_twist_hermitian (hH : qᴴ = q) (n : ℕ) (u s : ℝ) :
    (heisenberg s (twistDifference q n u))ᴴ = heisenberg s (twistDifference q n u) := by
  simp only [heisenberg,twistDifference,twistAction,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
    rotation_adjoint (leftCharge_hermitian hH n),HI_conjTranspose,spinUnitary_adjoint,neg_neg,Matrix.mul_assoc]

/-- Comparing two volumes costs only the integrated Hilbert–Schmidt difference in
the ordinary evolutions of the fixed two-site twist. -/
theorem counting_volume_comparison (hH : qᴴ=q) {n m : ℕ} (hn : 0<n) (hnm : n ≤ m) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let b (N : ℕ) := (1:ℤ)-(N:ℤ)
    let X := emb 0 2 (cutTwistLocal q u)
    ‖emb (b n) (2*n) (countingCocycle q n u t) - emb (b m) (2*m) (countingCocycle q m u t)‖ ≤
      ∫ s in (0:ℝ)..t, ‖UΛ (b n) (2*n) s X - UΛ (b m) (2*m) s X‖ := by
  dsimp only
  let b := (1:ℤ)-(m:ℤ)
  let P := padL d b (2*m) (m-n) (2*n)
  let D := twistDifference q n u
  let W := countingCocycle q n u
  have hL : m-n+2*n ≤ 2*m := by omega
  have hb : b + ((m-n:ℕ):ℤ) = 1-(n:ℤ) := by dsimp [b]; omega
  have embed (Y : Matrix (Cfg d (2*n)) (Cfg d (2*n)) ℂ) :
      emb b (2*m) (P Y) = emb (1-(n:ℤ)) (2*n) Y := by
    rw [show P = _ from rfl, emb_padL hL,hb]
  have dW (s : ℝ) : HasDerivAt (fun r => P (W r))
      (Complex.I • (P (W s) * P (heisenberg s D))) s := by
    let p := P.toContinuousLinearMap.restrictScalars ℝ
    apply (p.hasFDerivAt.comp_hasDerivAt s (countingCocycle_deriv q n u s)).congr_deriv
    change P (Complex.I • (W s * heisenberg s D)) = _
    rw [map_smul,padL_mul hL]
  have compare := compare_counting (d:=d) b (fun s => P (W s)) (countingCocycle q m u)
    (fun s => P (heisenberg s D)) (fun s => heisenberg s (twistDifference q m u))
    (fun s => pad_unitary hL b (countingCocycle_mem_unitary hH n u s))
    (countingCocycle_mem_unitary hH m u)
    (by change P (countingCocycle q n u 0) = _; rw [countingCocycle_zero]; exact pad_identity hL b)
    (countingCocycle_zero q m u) (evolved_twist_hermitian hH m u)
    (P.continuous_of_finiteDimensional.comp (heisenberg_cont D)) (heisenberg_cont _)
    dW (countingCocycle_deriv q m u) ht
  simp_rw [embed,← UΛ_emb_heisenberg] at compare
  simpa only [D,W,b,emb_twistDifference q n hn,emb_twistDifference q m (hn.trans_le hnm)] using compare

theorem countingCocycle_tendsto (hH : qᴴ=q) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ W : Hs d, Tendsto (fun n : ℕ => emb (1-(n:ℤ)) (2*n) (countingCocycle q n u t)) atTop (𝓝 W) := by
  let X := emb 0 2 (cutTwistLocal q u)
  let f (n : ℕ) (s : ℝ) := UΛ (1-(n:ℤ)) (2*n) s X
  let g (n : ℕ) (s : ℝ) := ‖f n s - U s X‖
  let e (n : ℕ) := ∫ s in (0:ℝ)..t, g n s
  have cf (n : ℕ) : Continuous (f n) := ((swapBond d).analytic_KΛloc _ _).continuous_U X
  have cg (n : ℕ) : Continuous (g n) := ((cf n).sub ((swapBond d).continuous_U X)).norm
  have elim : Tendsto e atTop (𝓝 0) := by
    have conv : Tendsto (fun n => ∫ s in (0:ℝ)..t, g n s) atTop (𝓝 (∫ _s in (0:ℝ)..t, (0:ℝ))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖X‖+‖X‖)
      · exact Eventually.of_forall fun n => (cg n).aestronglyMeasurable
      · refine Eventually.of_forall fun n => ae_of_all _ fun s _ => ?_
        change ‖‖UΛ _ _ _ X-U _ X‖‖ ≤ _
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simpa only [(swapBond d).norm_UΛ,(swapBond d).norm_U] using norm_sub_le (UΛ (1-(n:ℤ)) (2*n) s X) (U s X)
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun s _ => ?_
        simpa only [sub_self,norm_zero] using (((swapBond d).tendsto_UΛ_open s X).sub_const (U s X)).norm
    simpa only [intervalIntegral.integral_zero] using conv
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (elim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max 1 N,fun m hm => ?_⟩
  let n := max 1 N
  have hnm : n ≤ m := hm
  have hn : 0 < n := Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _))
  have bound := counting_volume_comparison hH hn hnm u ht
  rw [dist_comm,dist_eq_norm]
  apply bound.trans_lt
  calc _ ≤ ∫ s in (0:ℝ)..t, g n s + g m s := by
           apply intervalIntegral.integral_mono_on ht (((cf n).sub (cf m)).norm.intervalIntegrable _ _)
             (((cg n).add (cg m)).intervalIntegrable _ _)
           intro s _
           simpa only [g,Pi.sub_apply,Pi.add_apply,dist_eq_norm, norm_sub_rev (U s X) (f m s)] using dist_triangle (f n s) (U s X) (f m s)
       _ = e n + e m := intervalIntegral.integral_add ((cg n).intervalIntegrable _ _) ((cg m).intervalIntegrable _ _)
       _ < ε := by linarith [hN n (le_max_right _ _),hN m ((le_max_right _ _).trans hnm)]

end Kpz.Experiment
