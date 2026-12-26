import Kpz.ThermalCorrected.OpenSlope
import Kpz.YangianEnergy.Geometric

/-!
# Analytic open-chain expectations

A real expectation whose increment is geometrically small has an analytic
limit. The inserted observable may grow polynomially with the volume.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalHierarchy Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace Kpz.Yangian.Thermodynamic
open Periodic Metric

variable {α : Type*} [Fintype α] [DecidableEq α]

def shiftedMean (H W A : Matrix α α ℂ) (z : ℂ) :=
  trace (weight (H+z • W) 1 * A) / partition H 1

theorem shiftedMean_entire (H W A : Matrix α α ℂ) : Differentiable ℂ (shiftedMean H W A) := by
  have hl : Differentiable ℂ (fun z : ℂ => -(H + z • W)) :=
    ((differentiable_id.smul_const W).const_add H).neg
  have he := (show Differentiable ℂ (NormedSpace.exp (𝔸 := Matrix α α ℂ)) from fun z =>
    (NormedSpace.exp_analytic z).differentiableAt).comp hl
  unfold shiftedMean
  simp only [weight,one_smul]
  exact ((Matrix.traceLinearMap α ℂ ℂ).toContinuousLinearMap.differentiable.comp
    (he.mul_const A)).div_const _

variable [Nonempty α]

theorem shiftedMean_bound {H : Matrix α α ℂ} (hh : Hᴴ = H) (W A : Matrix α α ℂ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖shiftedMean H W A z‖ ≤ Real.exp (‖H‖ + (‖H‖+‖W‖)) * ‖A‖ := by
  let K := H + z • W
  have hk : ‖K‖ ≤ ‖H‖ + ‖W‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  have h : shiftedMean H W A z = gibbs H 1 (weight H (-1) * weight K 1 * A) := by
    rw [gibbs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, weight_mul_neg, Matrix.one_mul]
    rfl
  rw [h, Real.exp_add]
  refine (norm_gibbs_le _ _ _ hh).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)))
  simp only [weight, neg_smul, one_smul, neg_neg]
  exact mul_le_mul (Kpz.Experiment.norm_exp_le _)
    ((Kpz.Experiment.norm_exp_le (-K)).trans (by rw [norm_neg]; exact Real.exp_le_exp.mpr hk))
    (norm_nonneg _) (Real.exp_pos _).le

theorem shiftedMean_real {H W A : Matrix α α ℂ} (hh : Hᴴ = H) (hw : Wᴴ = W)
    (ha : Aᴴ = A) (x : ℝ) :
    shiftedMean H W A x = ((gibbs (H+(x:ℂ) • W) 1 A).re:ℂ) *
      (partition (H+(x:ℂ) • W) 1 / partition H 1) := by
  have hk : (H+(x:ℂ) • W)ᴴ = H+(x:ℂ) • W := by
    rw [Complex.coe_smul,conjTranspose_add,conjTranspose_smul,star_trivial,hh,hw]
  rw [gibbs_ofReal hk 1 ha, gibbs, shiftedMean]
  exact (div_mul_div_cancel₀ (partition_ne_zero _ _ hk)).symm

variable {d : ℕ} [NeZero d] (η θ : Bond d) {A : ∀ n, Obs d (n+1)}

theorem shiftedMean_growth {D : ℝ} (hD : 0 ≤ D) (p : ℕ)
    (ha : ∀ᶠ n : ℕ in atTop, ‖A n‖ ≤ D * (n+1:ℝ)^p) :
    Growth (fun n => shiftedMean (η.HZ 0 (n+1)) (θ.HZ 0 (n+1)) (A n)) := by
  let B := ‖η.h‖ + (‖η.h‖ + ‖θ.h‖)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.exp B * ((D+1) * 2^p),
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hB)
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))),?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with n hn hp
  refine ⟨shiftedMean_entire _ _ _,fun z hz =>
    (shiftedMean_bound (η.HZ_conjTranspose _ _) _ _ hz).trans ?_⟩
  rw [mul_pow,mul_pow,← Real.exp_nat_mul]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hn.trans ?_) (norm_nonneg _) (by positivity)
  · unfold B
    simp only [mul_add]
    exact add_le_add (open_norm η n) (add_le_add (open_norm η n) (open_norm θ n))
  · rw [← pow_mul,mul_comm p n,pow_mul]
    have hn' : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n:=n)
    have hd : D ≤ (D+1)^n := (by linarith : D ≤ D+1).trans
      (le_self_pow₀ (by linarith) (by omega : n ≠ 0))
    gcongr

theorem open_analytic_real {D R : ℝ} (hD : 0 ≤ D) (hR : 0 < R) (p : ℕ)
    (hh : ∀ᶠ n : ℕ in atTop, (A n)ᴴ = A n)
    (ha : ∀ᶠ n : ℕ in atTop, ‖A n‖ ≤ D * (n+1:ℝ)^p)
    {f : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (he : ∀ n x, f n x = (gibbs ((affineBond η θ x).HZ 0 (n+1)) 1 (A n)).re)
    (hg : Geometric (Set.Icc (-R) R) f)
    (hu : ∀ x : ℝ, |x| ≤ R → Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    AnalyticAt ℝ u 0 := by
  let N := fun n => shiftedMean (η.HZ 0 (n+1)) (θ.HZ 0 (n+1)) (A n)
  let P := openPartition η θ
  have ht : ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ R → N n x = (f n x:ℂ) * P n x := by
    filter_upwards [hh] with n hn x _
    rw [he, affineBond_HZ]
    exact shiftedMean_real (η.HZ_conjTranspose _ _) (θ.HZ_conjTranspose _ _) hn x
  have hp := openPartition_normalized η θ
  have hn := shiftedMean_growth η θ hD p ha
  obtain ⟨C,q,hC,hq,hr,hd⟩ := hg
  have hs := hp.difference_small hn hR hC hq hr ht
    (hd.mono fun _ h x hx => h x (abs_le.mp hx))
  obtain ⟨r,hr',g,hg',ht'⟩ := (openPartition_regular η θ).quotient hp.entire hn hs
  have hc : AnalyticAt ℝ g (Complex.ofRealCLM 0) :=
    (hg' _ (by simpa using hr')).restrictScalars
  refine ((Complex.reCLM.analyticAt _).comp (hc.comp (Complex.ofRealCLM.analyticAt 0))).congr ?_
  filter_upwards [ball_mem_nhds (0:ℝ) (lt_min hR hr')] with x hx
  have hx' : |x| < min R r := by simpa using hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx'
  have h₃ := ht'.tendsto_at (x := (x:ℂ)) (by simpa using h₂)
  have h₄ : Tendsto (fun n => (N n x / P n x).re) atTop (𝓝 (u x)) := by
    refine (hu x h₁.le).congr' ?_
    filter_upwards [ht] with n h
    have hne : P n x ≠ 0 := fun h₀ => (openPartition_real η θ n x).2.ne'
      (congrArg Complex.re h₀)
    rw [h x h₁.le, mul_div_cancel_right₀ _ hne,Complex.ofReal_re]
  exact tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp h₃) h₄

omit [NeZero d] in
/-- The real part of an expectation is the expectation of the Hermitian part. -/
theorem gibbs_herm_part {n : ℕ} {H : Obs d n} (hH : Hᴴ = H) (β : ℝ) (A : Obs d n) : (gibbs H β ((1/2:ℝ)•(A+Aᴴ))).re = (gibbs H β A).re := by
  have h : gibbs H β Aᴴ = (starRingEnd ℂ) (gibbs H β A) := by
    rw [gibbs,gibbs,map_div₀,partition,← Complex.star_def,← Matrix.trace_conjTranspose,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,weight_conjTranspose H _ hH,Matrix.trace_mul_comm]
  rw [← Complex.coe_smul,gibbs_smul,gibbs_add,h,Complex.re_ofReal_mul,Complex.add_re,Complex.conj_re]
  ring

/-- Local real analyticity of the real part of any open expectation with an exponential
finite-volume error and a polynomial bound on the inserted observable. -/
theorem open_analytic {D R : ℝ} (hD : 0 ≤ D) (hR : 0 < R) (p : ℕ)
    (ha : ∀ᶠ n : ℕ in atTop, ‖A n‖ ≤ D * (n+1:ℝ)^p)
    {f : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (he : ∀ n x, f n x = (gibbs ((affineBond η θ x).HZ 0 (n+1)) 1 (A n)).re)
    (hg : Geometric (Set.Icc (-R) R) f)
    (hu : ∀ x : ℝ, |x| ≤ R → Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    AnalyticAt ℝ u 0 := by
  refine open_analytic_real η θ (A:=fun n => (1/2:ℝ)•(A n+(A n)ᴴ)) hD hR p (Eventually.of_forall fun n => ?_) (ha.mono fun n h => ?_) (fun n x => ?_) hg hu
  · rw [conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,star_trivial]
    exact congrArg _ (add_comm _ _)
  · refine le_trans ?_ h
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    have h₁ := norm_add_le (A n) (A n)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h₁
    linarith
  · rw [gibbs_herm_part ((affineBond η θ x).HZ_conjTranspose _ _),he]

end Kpz.Yangian.Thermodynamic

