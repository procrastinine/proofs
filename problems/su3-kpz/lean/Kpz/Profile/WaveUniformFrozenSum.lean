import Kpz.Profile.WaveUniformFrozenPath

/-!
# Summing the conditional errors

A single overlap budget for a whole path suffices at every
intermediate vertex. This gives the second moment of the total
error without any dependence on the number of factors.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

def siteCost (n : ℝ) (x y M : ℝ) :=
  48*x^4 + 3*(x-y)^2/(n*(n+1)) + 6*y^2/(n*(n+1))*M

variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n) (c : ℝ)

def pathCost (n M : ℝ) (A : List ι) :=
  (A.map fun i => siteCost n (params hs w i).re (c*(s i).r) M).sum

omit [NeZero n] [Fintype ι] in
lemma moveSum_cons_le (i : ι) (A : List ι) : moveSum hs w A ≤ moveSum hs w (i::A) := by
  rw [moveSum,moveSum,List.map_cons,List.sum_cons]
  exact le_add_of_nonneg_left (by unfold moveSize; positivity)

omit [NeZero n] [Fintype ι] in
lemma moveSum_append (A B : List ι) :
    moveSum hs w (A++B) = moveSum hs w A + moveSum hs w B := by
  simp [moveSum]

lemma cost_affine {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {g : Y → ℝ} (hg : Integrable g ν) {M : ℝ} (h : (∫ y, g y ∂ν) ≤ M)
    {n : ℝ} (hn : 0 < n) (x y : ℝ) :
    Integrable (fun t => siteCost n x y (g t)) ν ∧
    (∫ t, siteCost n x y (g t) ∂ν) ≤ siteCost n x y M := by
  let a := 48*x^4 + 3*(x-y)^2/(n*(n+1))
  let b := 6*y^2/(n*(n+1))
  refine ⟨(integrable_const a).add (hg.const_mul b),?_⟩
  change (∫ t, a+b*g t ∂ν) ≤ a+b*M
  rw [integral_add (integrable_const _) (hg.const_mul b),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by unfold b; positivity))

variable [IsProbabilityMeasure μ]

theorem Draw.remainder_variance (h : Draw μ p U V) (hn : 1 < n) (B A : List ι)
    (hd : (A++B).Nodup) {M : ℝ} (hm : moveSum hs w A / n ≤ M) :
    MemLp (fun x => remainder hs w j c B A (p x,U x)) 2 μ ∧
    (∫ x, remainder hs w j c B A (p x,U x)^2 ∂μ) ≤ pathCost hs w c n M A := by
  induction A with
  | nil =>
    have he (q : Trial n ι) : remainder hs w j c B [] q = 0 := by
      simp [remainder,current,scalar]
    simp [he,pathCost]
  | cons i A ih =>
    obtain ⟨hi,hA⟩ := List.nodup_cons.mp hd
    have hm₀ := (div_le_div_of_nonneg_right (moveSum_cons_le hs w i A)
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans hm
    obtain ⟨ha,he⟩ := ih hA hm₀
    have hf := h.frozenStep_mem hs w j c B A i
    let G := frozenStep hs w j c B A i
    have ht (q : Trial n ι) : trace (held hs w j B q) = 1 := slit_trace (unit _) j
    have hv := h.variance hi (remainder_local hs w j c B A) (remainder_measurable hs w j c B A)
      ha G (frozenStep_local hs w j c B A i) (frozenStep_measurable hs w j c B A i) hf
      (fun q => frozenError_mean hn (unit _) (ht q) _ _ _)
    have hw' : (fun x => remainder hs w j c B (i::A) (p x,U x)) =ᵐ[μ]
        (fun x => remainder hs w j c B A (p x,U x) + G (p x,U x) (p x i)) :=
      ((h.line i).quasiMeasurePreserving.ae lineLaw_line).mono
        (fun x hx => remainder_next hs w j c B A i (p x,U x) hx)
    refine ⟨(ha.add hf).ae_eq hw'.symm,?_⟩
    refine (integral_congr_ae (hw'.mono (fun _ h => congrArg (· ^ 2) h))).trans_le
      (hv.trans_le ?_)
    let f := fun q => ∫ P, G q P^2 ∂lineLaw n
    have hL := (h.lineLoss_bound hs w j hn B A hA).trans hm₀
    let k := (params hs w i).re
    let y := c*(s i).r
    obtain ⟨hc,hc'⟩ := cost_affine (h.loss_integrable hs w j B (A++B)) hL
      (Nat.cast_pos.mpr (NeZero.pos n)) k y
    have hp x : f (p x,U x) ≤ siteCost n k y (lineLoss hs w j B (A++B) (p x,U x)) :=
      frozenError_square hn (unit ((side n hs (A++B) w).basis (p x,U x)))
        (slit_star (unit ((side n hs B w).basis (p x,U x))) j) (ht (p x,U x)) k y j
    have hfi : Integrable (fun x => f (p x,U x)) μ := by
      have hm' : Measurable f := (StronglyMeasurable.integral_prod_right' (ν:=lineLaw n)
        ((frozenStep_measurable hs w j c B A i).pow_const 2).stronglyMeasurable).measurable
      refine Integrable.mono' hc (hm'.comp h.seed).aestronglyMeasurable (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f (p x,U x) by
        exact integral_nonneg fun _ => sq_nonneg _)]
      exact hp x
    rw [pathCost,List.map_cons,List.sum_cons,add_comm]
    exact add_le_add ((integral_mono hfi hc hp).trans hc') he
end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
