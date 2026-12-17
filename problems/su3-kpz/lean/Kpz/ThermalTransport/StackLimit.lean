import Kpz.ThermalTransport.Averaging

/-!
# A stack tested in the open chain

The finite Gibbs state may use exactly the interval on which all
sweeps act. To see this, compare the centered norms on that interval
and in the infinite state by cutting at its two ends. This comparison
is uniform in the length, so a sequence of local matrices converging
in the infinite state can be replaced in the finite covariance by a
fixed local approximation.
-/

noncomputable section
open Matrix Filter Kpz.Setting Kpz.Rows Kpz.Lax Kpz.Yangian Kpz.ThermalState Kpz.CurrentBound
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport
open Auxiliary

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}

theorem inBox_zero (v : Loc d) (n : ℕ) : inBox n 0 v = boxMatrix (n+1) v := by
  unfold inBox
  change _ = toMat (-((n+1:ℕ):ℤ)) (2*(n+1)+1) (v:Hs d)
  simp only [edges,Nat.cast_add,Nat.cast_one,zero_sub]

namespace GibbsLimit

theorem deviation_le_box (G : GibbsLimit η β) (n : ℕ) (X : Obs d (edges n+1)) :
    deviation (chainH η n) β X ≤
      correctionBound η (β/2)^4 * ‖G.form.embed (boxVector (n+1) X)‖ := by
  exact (G.deviation_le_interior X).trans_eq (congrArg (_ * ·)
    (G.norm_translated_interior (-((n+1:ℕ):ℤ)) X).symm)

theorem box_covariance_limit {X : ∀ n, Obs d (edges n+1)} {y : G.form.H}
    (hx : Tendsto (fun n => G.form.embed (boxVector (n+1) (X n))) atTop (𝓝 y)) (v : Loc d) :
    Tendsto (fun n => covariance (chainH η n) (inBox n 0 v) (X n) β)
      atTop (𝓝 ⟪G.form.embed v,y⟫_ℂ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let w (m : ℕ) := boxVector (m+1) (X m)
  let A := correctionBound η (β/2)^4
  have h : Tendsto (fun m => ‖G.form.embed v‖ * (A * ‖y-G.form.embed (w m)‖) +
      dist (G.Q v (w m)) ⟪G.form.embed v,y⟫_ℂ) atTop (𝓝 0) := by
    simp_rw [← G.inner_embed]
    have h₁ := (((tendsto_const_nhds (x := y)).sub hx).norm.const_mul A).const_mul
      ‖G.form.embed v‖
    have h₂ := ((tendsto_const_nhds (x := G.form.embed v)).inner hx).dist
      (tendsto_const_nhds (x := ⟪G.form.embed v,y⟫_ℂ))
    simpa only [sub_self,norm_zero,mul_zero,dist_self,add_zero] using h₁.add h₂
  obtain ⟨m,hm⟩ := (h.eventually (gt_mem_nhds hε)).exists
  have h₁ := (G.deviation_limit v).mul
    ((hx.sub (tendsto_const_nhds (x := G.form.embed (w m)))).norm.const_mul A)
  have h₂ := (G.converges v (w m) 0).dist
    (tendsto_const_nhds (x := ⟪G.form.embed v,y⟫_ℂ))
  filter_upwards [(h₁.add h₂).eventually (gt_mem_nhds hm),eventually_ge_atTop m] with n hn hn'
  refine lt_of_le_of_lt ((dist_triangle _ (covariance (chainH η n)
    (inBox n 0 v) (inBox n 0 (w m)) β) _).trans (add_le_add_left ?_ _)) hn
  rw [dist_eq_norm,← covariance_sub_right]
  refine (deviation_cauchy _ _ _ _ (η.HZ_conjTranspose _ _)).trans
    (mul_le_mul_of_nonneg_left ((G.deviation_le_box _ _).trans_eq ?_) (Real.sqrt_nonneg _))
  have hs : Supported (w m) (m+1) := emb_mem _ _
  rw [map_sub,inBox_zero,boxVector_matrix (hs.grow (by omega)),map_sub]

namespace Row

variable (T : Train η R) (A : G.Row R)

include T in
theorem stack_project (v : Loc d) (n : ℕ) :
    G.ProjectsTo ((R.Trow^n) v) ((A.op^n) (G.form.embed v)) := by
  obtain ⟨r,hr⟩ := v.2
  induction n with
  | zero => simpa using G.projects_embed v
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    exact ih.sweep T A (R.Trow_pow_mem_Iic (HL_mono (Iv_subset_Iic _ _) hr) n)

include T in
theorem stack_limit (v : Loc d) (n : ℕ) :
    Tendsto (fun j => G.form.embed (boxVector (j+1)
      ((R.TcU^[n]) (inBox j 0 v)))) atTop (𝓝 ((A.op^n) (G.form.embed v))) := by
  obtain ⟨r,hr⟩ := v.2
  refine (((A.stack_project T v n) 0).comp (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop r] with j hj
  dsimp only [Function.comp_apply]
  rw [inBox_zero,truncBox,zero_sub]
  exact congrArg G.form.embed (Subtype.ext (R.EL_Trow_pow
    (HL_mono ((Iv_subset_Iic _ _).trans
      (Set.Iic_subset_Iic.mpr (by push_cast; omega))) hr) n))

include T in
theorem stack_covariance (v w : Loc d) (n : ℕ) :
    Tendsto (fun j => covariance (chainH η j) (inBox j 0 v)
      ((R.TcU^[n]) (inBox j 0 w)) β) atTop
      (𝓝 ⟪G.form.embed v,(A.op^n) (G.form.embed w)⟫_ℂ) :=
  box_covariance_limit (A.stack_limit T w n) v

end Row
end GibbsLimit
end Kpz.ThermalTransport
