import Kpz.ThermalPressure.KernelStrand
import Kpz.ThermalPressure.KernelEnd

/-!
# Rows beyond the edge of the strip

The gates of a rectangular row have no singularity before the imaginary
part of the rapidity reaches one. Their end terms at a cut are built from
finitely many derivatives, so they are holomorphic in the same strip and
are bounded in every smaller one, with a constant that does not depend on
the rectangle.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff

namespace Kpz.ThermalPressure.Kernel

lemma wide_open : IsOpen wide := isOpen_lt (Complex.continuous_im.abs) continuous_const

lemma wide_real (z : ℂ) (t : ℝ) (hz : z ∈ wide) : z - t ∈ wide := by
  change |(z-t).im| < 1
  simpa using (show |z.im| < 1 from hz)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A holomorphic function of a rapidity that itself varies in the strip. -/
lemma StripField.comp {f : ℂ → E} (h : DifferentiableOn ℂ f wide) {r : ℂ → ℂ → ℂ}
    (hr : StripField r) (hm : ∀ w ∈ strip, ∀ z ∈ strip, r w z ∈ wide) :
    StripField (fun w z => f (r w z)) :=
  ⟨fun z hz => h.comp (hr.left z hz) fun w hw => hm w hw z hz,
    fun w hw => h.comp (hr.right w hw) fun z hz => hm w hw z hz,
    h.continuousOn.comp hr.continuous fun p hp => hm p.1 hp.1 p.2 hp.2⟩

end

section
variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A holomorphic family of invertible gates on the wide strip, bounded on a smaller one. -/
structure Extended (U : ℂ → Term ι d) (M : ℝ) : Prop where
  large : 1 ≤ M
  smooth : DifferentiableOn ℂ U wide
  unit : ∀ z ∈ wide, IsUnit (U z)
  bound : ∀ z : ℂ, |z.im| ≤ 7/8 → ‖U z‖ ≤ M
  inverse : ∀ z : ℂ, |z.im| ≤ 7/8 → ‖Ring.inverse (U z)‖ ≤ M

namespace Extended
variable {U : ℂ → Term ι d} {M : ℝ} (h : Extended U M)
include h

lemma inverse_smooth : DifferentiableOn ℂ (fun z => Ring.inverse (U z)) wide := fun z hz =>
  ((differentiableAt_inverse (𝕜:=ℂ) (h.unit z hz)).comp z
    ((h.smooth z hz).differentiableAt (wide_open.mem_nhds hz))).differentiableWithinAt

lemma tangent_smooth : DifferentiableOn ℂ (tangent U) wide :=
  h.inverse_smooth.mul (h.smooth.deriv wide_open)

lemma tangent_bound {z : ℂ} (hz : |z.im| ≤ 13/16) : ‖tangent U z‖ ≤ 16*M^2 := by
  have hM := zero_le_one.trans h.large
  have hs (w : ℂ) (hw : w ∈ Metric.closedBall z (1/16)) : |w.im| ≤ 7/8 := by
    have h₁ := (Complex.abs_im_le_norm (w-z)).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im] at h₁
    have h₂ := abs_sub_abs_le_abs_sub w.im z.im
    linarith
  have hc : DiffContOnCl ℂ U (Metric.ball z (1/16)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact h.smooth.mono fun w hw => (hs w hw).trans_lt (show (7/8:ℝ) < 1 by norm_num)
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hc
    (fun w hw => h.bound w (hs w (Metric.sphere_subset_closedBall hw)))
  refine (norm_mul_le _ _).trans ((mul_le_mul (h.inverse z (by linarith)) hd (norm_nonneg _)
    hM).trans_eq ?_)
  ring

/-- The derivatives of the rate that enter the end terms. -/
def jets (U : ℂ → Term ι d) (m : ℕ) (z : ℂ) (j : Fin m) : Term ι d :=
  (-1:ℂ)^j.val • deriv^[j.val] (tangent U) z

lemma jets_smooth (m : ℕ) : DifferentiableOn ℂ (jets U m) wide := by
  have hd (j : ℕ) : DifferentiableOn ℂ (deriv^[j] (tangent U)) wide := by
    induction j with
    | zero => exact h.tangent_smooth
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.deriv wide_open
  exact differentiableOn_pi.mpr fun j => (hd j.val).fun_const_smul ((-1:ℂ)^j.val)

lemma jets_bound {m : ℕ} {z : ℂ} (hz : |z.im| ≤ 3/4) :
    ‖jets U m z‖ ≤ m.factorial * 16^m * (16*M^2) := by
  have hM := zero_le_one.trans h.large
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hs (w : ℂ) (hw : w ∈ Metric.closedBall z (1/16)) : |w.im| ≤ 13/16 := by
    have h₁ := (Complex.abs_im_le_norm (w-z)).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im] at h₁
    have h₂ := abs_sub_abs_le_abs_sub w.im z.im
    linarith
  have hc : DiffContOnCl ℂ (tangent U) (Metric.ball z (1/16)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact h.tangent_smooth.mono fun w hw => (hs w hw).trans_lt (show (13/16:ℝ) < 1 by norm_num)
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j.val (by norm_num) hc
    (fun w hw => h.tangent_bound (hs w (Metric.sphere_subset_closedBall hw)))
  rw [iteratedDeriv_eq_iterate] at hd
  rw [jets,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine hd.trans ?_
  rw [div_eq_mul_inv,mul_right_comm]
  have h₁ : ((1/16:ℝ)^j.val)⁻¹ = 16^j.val := by rw [one_div,inv_pow,inv_inv]
  rw [h₁]
  have h₂ : (j.val.factorial:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le j.isLt.le
  have h₃ : (16:ℝ)^j.val ≤ 16^m := pow_le_pow_right₀ (by norm_num) j.isLt.le
  gcongr

section Entrance
open scoped Matrix.Norms.Operator
variable [NeZero d] {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}

omit [NeZero d] in
lemma entrance_jets (Q : RationalSquare V) {c : Flows} (hc : width c ≤ m) {z : ℂ}
    (hz : z ∈ wide) : entrance Q m U c z = registerMap ι Q m c (jets U m z) := by
  have ha (w : ℂ) (hw : w ∈ wide) : AnalyticAt ℂ (tangent U) w :=
    h.tangent_smooth.analyticAt (wide_open.mem_nhds hw)
  have hs : ContDiff ℝ ∞ (ThermalDefect.field U z) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have he : AnalyticAt ℝ (fun t : ℝ => z - (t:ℂ)) t :=
      analyticAt_const.sub (Complex.ofRealCLM.analyticAt _)
    exact (((ha _ (wide_real z t hz)).restrictScalars (𝕜:=ℝ)).comp
      (f:=fun r : ℝ => z - (r:ℂ)) he).contDiffAt
  have hj : jets U m z = ThermalDefect.inputs m (ThermalDefect.field U z) := by
    funext j
    rw [ThermalDefect.inputs,ThermalDefect.field,displaced_jet (ha z hz),iteratedDeriv_eq_iterate]
    rfl
  rw [hj,registerMap_inputs Q hs hc]
  rfl

end Entrance

end Extended

section Cells
variable [NeZero d] [Nonempty ι] {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}

omit [NeZero d] [Nonempty ι] in
lemma run_inverse {n : ℕ} {X : Term ι d} (hx : IsUnit X) (l : List (Fin n)) :
    run l X * run l.reverse (Ring.inverse X) = 1 := by
  induction l with
  | nil => simp [run]
  | cons i l ih =>
    have hr : run (i::l).reverse (Ring.inverse X) =
        run l.reverse (Ring.inverse X) * thA i (Ring.inverse X) := by
      rw [run,List.reverse_cons,List.map_append,List.prod_append,run]; simp
    rw [run_cons,hr]
    calc
      _ = thA i X * (run l X * run l.reverse (Ring.inverse X)) * thA i (Ring.inverse X) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih,Matrix.mul_one,← map_mul,Ring.mul_inverse_cancel _ hx,map_one]

omit [NeZero d] [NeZero m] [Nonempty ι] in
lemma encode_norm (X : Joint ι d m) : ‖encodeRegister ι d m X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le
    ({ encodeRegister ι d m with map_star' := fun X => encodeRegister_star X } :
      Joint ι d m →⋆ₐ[ℂ] Term ι (d^m)) X

omit [NeZero d] [NeZero m] [Nonempty ι] in
lemma block_inverse {X : Term ι d} (hx : IsUnit X) :
    Ring.inverse (blockGate m X) = encodeRegister ι d m (run (lI m).reverse (Ring.inverse X)) := by
  have h : blockGate m X * encodeRegister ι d m (run (lI m).reverse (Ring.inverse X)) = 1 := by
    rw [blockGate,← map_mul]
    exact (congrArg _ (run_inverse hx (lI m))).trans (map_one _)
  calc
    _ = Ring.inverse (blockGate m X) * (blockGate m X *
        encodeRegister ι d m (run (lI m).reverse (Ring.inverse X))) := by rw [h,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ (block_unit m hx),Matrix.one_mul]

omit [NeZero m] in
lemma block_norm {X : Term ι d} {M : ℝ} (hM : 1 ≤ M) (h : ‖X‖ ≤ M) : ‖blockGate m X‖ ≤ M^m :=
  (encode_norm _).trans (run_norm hM h (lI m) (length_lI m).le)

omit [NeZero m] in
lemma block_inverse_norm {X : Term ι d} {M : ℝ} (hx : IsUnit X) (hM : 1 ≤ M)
    (h : ‖Ring.inverse X‖ ≤ M) : ‖Ring.inverse (blockGate m X)‖ ≤ M^m := by
  rw [block_inverse hx]
  exact (encode_norm _).trans (run_norm hM h _ (by rw [List.length_reverse]; exact (length_lI m).le))

namespace Extended
variable {U : ℂ → Term ι d} {M : ℝ} (h : Extended U M)
include h

omit [NeZero d] [NeZero m] [Nonempty ι] in
lemma block_smooth (m : ℕ) : DifferentiableOn ℂ (fun z => blockGate m (U z)) wide := by
  have hl (l : List (Fin m)) : DifferentiableOn ℂ (fun z => run l (U z)) wide := by
    induction l with
    | nil => exact differentiableOn_const _
    | cons i l ih =>
      simp only [run_cons]
      exact ((thA (α:=ι) (d:=d) i).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn
        h.smooth).mul ih
  exact (encodeRegister ι d m).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn
    (hl (lI m))

omit [NeZero d] [NeZero m] [Nonempty ι] in
lemma block_inverse_smooth (m : ℕ) :
    DifferentiableOn ℂ (fun z => Ring.inverse (blockGate m (U z))) wide := by
  intro z hz
  have hi : DifferentiableAt ℂ Ring.inverse (blockGate m (U z)) :=
    differentiableAt_inverse (𝕜:=ℂ) (block_unit m (h.unit z hz))
  exact (hi.comp z (f:=fun z => blockGate m (U z))
    ((h.block_smooth m z hz).differentiableAt (wide_open.mem_nhds hz))).differentiableWithinAt

omit [NeZero d] [Nonempty ι] in
lemma entrance_smooth (Q : RationalSquare V) {c : Flows} (hc : width c ≤ m) :
    DifferentiableOn ℂ (entrance Q m U c) wide :=
  ((registerMap ι Q m c).toContinuousLinearMap.differentiable.comp_differentiableOn
    (h.jets_smooth m)).congr fun _ hz => h.entrance_jets Q hc hz

omit [NeZero d] [Nonempty ι] in
lemma exit_smooth (Q : RationalSquare V) {c : Flows} (hc : width c ≤ m) :
    DifferentiableOn ℂ (fun z => exitTerm (blockGate m (U z)) (entrance Q m U c z)) wide :=
  ((h.block_smooth m).mul (h.entrance_smooth Q hc)).mul (h.block_inverse_smooth m)

omit [Nonempty ι] [NeZero d] [NeZero m] h in
/-- The bound on the end terms of a cell. -/
def _root_.Kpz.ThermalPressure.Kernel.cellCost (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows)
    (M : ℝ) : ℝ := M^m * (chargeCost Q m c * (m.factorial * 16^m * (16*M^2))) * M^m

/-- The entering term is bounded on the stretched strip, uniformly in the row. -/
lemma entrance_bound (Q : RationalSquare V) {c : Flows} (hc : width c ≤ m) {z : ℂ}
    (hz : |z.im| ≤ 3/4) :
    ‖entrance Q m U c z‖ ≤ chargeCost Q m c * (m.factorial * 16^m * (16*M^2)) := by
  have hw : z ∈ wide := hz.trans_lt (show (3/4:ℝ) < 1 by norm_num)
  rw [h.entrance_jets Q hc hw]
  exact (registerMap_bound Q hc _).trans
    (mul_le_mul_of_nonneg_left (h.jets_bound hz) (chargeCost_nonneg c))

lemma exit_bound (Q : RationalSquare V) {c : Flows} (hc : width c ≤ m) {z : ℂ}
    (hz : |z.im| ≤ 3/4) :
    ‖exitTerm (blockGate m (U z)) (entrance Q m U c z)‖ ≤ cellCost Q m c M := by
  have hM := zero_le_one.trans h.large
  have hw : z ∈ wide := hz.trans_lt (show (3/4:ℝ) < 1 by norm_num)
  have hz' : |z.im| ≤ 7/8 := hz.trans (by norm_num)
  have h₁ := block_norm (m:=m) h.large (h.bound z hz')
  have h₂ := block_inverse_norm (m:=m) (h.unit z hw) h.large (h.inverse z hz')
  have h₃ := h.entrance_bound Q hc hz
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity))) h₂ (norm_nonneg _)
      (mul_nonneg (by positivity) ((norm_nonneg _).trans h₃)))

end Extended
end Cells
end

end Kpz.ThermalPressure.Kernel
