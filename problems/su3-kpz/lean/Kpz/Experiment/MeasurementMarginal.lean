import Kpz.Experiment.MeasurementMarginalState

/-! Coordinate laws of normalized tracial Lüders measurement records. -/
noncomputable section
open Matrix Finset MeasureTheory
namespace Kpz.Experiment
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ}

private def label (hA : A.IsHermitian) (x : ι) : outcomeValues hA :=
  ⟨hA.eigenvalues x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩

private theorem spectral_adjacentWeight (hA : A.IsHermitian) (V : Matrix ι ι ℂ)
    (b c : outcomeValues hA) :
    adjacentWeight (fun r : outcomeValues hA => outcomeProj hA r) V b c =
      ∑ x, ∑ y, if label hA x=b ∧ label hA y=c then twoWeight (inChargeBasis hA V) x y else 0 := by
  classical
  let B := outcomeProj hA b
  let C := outcomeProj hA c
  let K := C*V*B
  let F := inChargeBasis hA
  have he : K*Kᴴ=(C*V)*B*(C*V)ᴴ := by
    change (C*V*B)*(C*V*B)ᴴ=_
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B,show Bᴴ=B from outcomeProj_herm hA _,
      show B*B=B from outcomeProj_idem hA _,←Matrix.mul_assoc]
  have hk (y x : ι) : F K y x = if label hA x=b ∧ label hA y=c then F V y x else 0 := by
    change inChargeBasis hA (outcomeProj hA c*V*outcomeProj hA b) y x=_
    rw [map_mul,map_mul,outcomeProj_inBasis,outcomeProj_inBasis,Matrix.mul_diagonal,Matrix.diagonal_mul]
    have eb : label hA x=b ↔ hA.eigenvalues x=(b:ℝ) := Subtype.ext_iff
    have ec : label hA y=c ↔ hA.eigenvalues y=(c:ℝ) := Subtype.ext_iff
    by_cases hb : label hA x=b <;> by_cases hc : label hA y=c <;> simp_all [F]
  have tr : trace ((F K)ᴴ*F K)=trace (K*Kᴴ) := by
    change trace (star (F K)*F K)=trace (K*Kᴴ)
    rw [←map_star,←map_mul,inChargeBasis_trace,Matrix.trace_mul_comm]
    rfl
  change (trace ((C*V)*((Fintype.card ι:ℝ)⁻¹ • B)*(C*V)ᴴ)).re = _
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,←he,←tr,trace_adjoint_mul_re]
  simp only [hk,Finset.mul_sum, twoWeight]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp [F,div_eq_inv_mul]

private lemma sum_adjacentWeight_spectral (hA : A.IsHermitian) (V : Matrix ι ι ℂ)
    (f : outcomeValues hA → outcomeValues hA → ℝ) :
    (∑ b, ∑ c, adjacentWeight (fun r : outcomeValues hA => outcomeProj hA r) V b c * f b c) =
    ∑ x, ∑ y, twoWeight (inChargeBasis hA V) x y * f (label hA x) (label hA y) := by
  classical
  simp_rw [spectral_adjacentWeight, Finset.sum_mul,ite_mul,zero_mul]
  conv_lhs => enter [2,b]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  conv_lhs => enter [2,b]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  simp [ite_and]

private lemma atomic_measure_apply {β γ : Type*} [Fintype β] [MeasurableSpace γ]
    (w : β → ℝ) (hw : ∀ a, 0 ≤ w a) (Y : β → γ) {s : Set γ} (hs : MeasurableSet s) :
    (∑ a, ENNReal.ofReal (w a) • Measure.dirac (Y a)) s =
      ENNReal.ofReal (∑ a, w a * s.indicator (fun _ => (1:ℝ)) (Y a)) := by
  classical
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hw a) (by simp [Set.indicator]; positivity))]
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply' _ hs,smul_eq_mul]
  apply Finset.sum_congr rfl; intro a _
  by_cases h : Y a ∈ s <;> simp [h]

/-- Every coordinate of an arbitrary-length tracial record has the same law as two projective
measurements separated by the intervening unitary, including when the observable is degenerate. -/
theorem measured_record_marginal (hA : A.IsHermitian) {m : ℕ} (V : Fin m → Matrix ι ι ℂ)
    (hl : ∀ i, (V i)ᴴ*V i=1) (hr : ∀ i, V i*(V i)ᴴ=1) (i : Fin m) :
    let P := fun b : outcomeValues hA => outcomeProj hA b
    (recordLaw (traceDensity ι) P Subtype.val V).map (fun v => v i) = chargeLaw hA (V i) := by
  classical
  let P := fun b : outcomeValues hA => outcomeProj hA b
  have ht (b : outcomeValues hA) : (P b)ᴴ*P b=P b := by
    simp [P,outcomeProj_herm,outcomeProj_idem]
  have hp (b : outcomeValues hA) : P b*(P b)ᴴ=P b := by
    simp [P,outcomeProj_herm,outcomeProj_idem]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  unfold recordLaw chargeLaw twoLaw
  rw [atomic_measure_apply _ (fun a => recordWeight_nonneg traceDensity_pos P V a) _ ((measurable_pi_apply i) hs),
      atomic_measure_apply (fun p : ι × ι => twoWeight (inChargeBasis hA (V i)) p.1 p.2)
        (fun p => twoWeight_nonneg _ p.1 p.2) (fun p => hA.eigenvalues p.1 - hA.eigenvalues p.2) hs]
  apply congrArg ENNReal.ofReal
  let f := fun b c : outcomeValues hA => s.indicator (fun _ => (1:ℝ)) ((b:ℝ)-c)
  have e (a : Fin (m+1) → outcomeValues hA) :
      ((fun v : Fin m → ℝ => v i) ⁻¹' s).indicator (fun _ => (1:ℝ)) (recordIncrements Subtype.val a) =
        f (a i.castSucc) (a i.succ) := by
    simp [f,Set.indicator, recordIncrements]
  simp only [e,Fintype.sum_prod_type]
  exact (sum_record_adjacent P ht hp (outcomeProj_sum hA) V hl hr i f).trans
    (sum_adjacentWeight_spectral hA (V i) f)

end Kpz.Experiment
