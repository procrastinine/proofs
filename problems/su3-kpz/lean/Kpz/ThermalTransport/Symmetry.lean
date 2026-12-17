import Kpz.ThermalTransport.Ward

/-!
# Symmetrizing a thermal spectrum

The anticommutator reverses both momentum and frequency in the second
term. No separate momentum reflection symmetry of the Hamiltonian is
required. Since the current window is symmetric about zero, its mass is
the average of the two unsymmetrized masses at opposite momenta.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace Kpz.ThermalTransport

/-- Average the measure at $k$ with the frequency reflection at $-k$. -/
def symmetrize (μ : ℝ → Measure ℝ) (k : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • (μ k + (μ (-k)).map Neg.neg)

instance symmetrize_finite (μ : ℝ → Measure ℝ) [∀ k, IsFiniteMeasure (μ k)] (k : ℝ) :
    IsFiniteMeasure (symmetrize μ k) := Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem charFun_symmetrize (μ : ℝ → Measure ℝ) [∀ k, IsFiniteMeasure (μ k)] (k t : ℝ) :
    charFun (symmetrize μ k) t = (charFun (μ k) t + conj (charFun (μ (-k)) t)) / 2 := by
  have h : charFun ((μ (-k)).map Neg.neg) t = charFun (μ (-k)) (-t) := by
    rw [charFun_apply_real,integral_map measurable_neg.aemeasurable (by fun_prop),
      charFun_apply_real]
    simp only [Complex.ofReal_neg,mul_neg,neg_mul]
  rw [symmetrize,Fibre.charFun_smul',Fibre.charFun_add_measure,h,charFun_neg,
    ENNReal.toReal_ofReal (by norm_num)]
  push_cast
  ring

private theorem withDensity_neg (μ : Measure ℝ) :
    (μ.map Neg.neg).withDensity (fun ω => ENNReal.ofReal (ω^2)) =
      (μ.withDensity (fun ω => ENNReal.ofReal (ω^2))).map Neg.neg := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs,withDensity_apply _ hs,
    withDensity_apply _ (measurable_neg hs),setLIntegral_map hs (by fun_prop) measurable_neg]
  simp only [neg_sq]

theorem mass_symmetrize (μ : ℝ → Measure ℝ) [∀ k, IsFiniteMeasure (μ k)]
    (k : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hneg : Neg.neg ⁻¹' s = s) :
    (symmetrize μ k).real s = ((μ k).real s + (μ (-k)).real s) / 2 := by
  rw [symmetrize,measureReal_ennreal_smul_apply,measureReal_add_apply,
    map_measureReal_apply measurable_neg hs,hneg,ENNReal.toReal_ofReal (by norm_num)]
  ring

namespace Spectrum

variable (X : Spectrum)

/-- Multiply both measures by the same nonnegative scalar. In the
application the scalar is the inverse static susceptibility. -/
def scale (c : ℝ) : Spectrum where
  S k := ENNReal.ofReal c • X.S k
  I k := ENNReal.ofReal c • X.I k
  finiteS _ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  finiteI _ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  ward k := by rw [withDensity_smul_measure,X.ward,smul_comm]
  spinBound := by
    obtain ⟨B,hB⟩ := X.spinBound
    refine ⟨(ENNReal.ofReal c).toReal * B,fun k => ?_⟩
    rw [measureReal_ennreal_smul_apply]
    exact mul_le_mul_of_nonneg_left (hB k) ENNReal.toReal_nonneg
  currentEven n := by
    obtain ⟨M,hM⟩ := X.currentEven n
    refine ⟨(ENNReal.ofReal c).toReal * M,fun k =>
      ⟨(hM k).1.smul_measure ENNReal.ofReal_ne_top,?_⟩⟩
    rw [integral_smul_measure,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hM k).2 ENNReal.toReal_nonneg

/-- In the symmetrized spectrum the Ward multiplier and the even
frequency moment bounds are unchanged. -/
def symm : Spectrum where
  S := symmetrize X.S
  I := symmetrize X.I
  finiteS _ := inferInstance
  finiteI _ := inferInstance
  ward k := by
    have h : Dk (-k)^2 = Dk k ^ 2 := by rw [Fibre.Dk_sq,Fibre.Dk_sq,Real.cos_neg]
    rw [symmetrize,symmetrize,withDensity_smul_measure,withDensity_add_measure,
      withDensity_neg, X.ward,X.ward,h,Measure.map_smul,← smul_add,smul_comm]
    exact measurable_neg.aemeasurable
  spinBound := by
    obtain ⟨B,hB⟩ := X.spinBound
    refine ⟨B,fun k => ?_⟩
    rw [mass_symmetrize _ _ MeasurableSet.univ (by simp)]
    linarith [hB k,hB (-k)]
  currentEven n := by
    obtain ⟨M,hM⟩ := X.currentEven n
    refine ⟨M,fun k => ?_⟩
    have hneg : Integrable (fun ω : ℝ => |ω|^(2*n)) ((X.I (-k)).map Neg.neg) := by
      rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
      simpa only [Function.comp_def,abs_neg] using (hM (-k)).1
    refine ⟨((hM k).1.add_measure hneg).smul_measure ENNReal.ofReal_ne_top,?_⟩
    rw [symmetrize,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num),
      integral_add_measure (hM k).1 hneg,integral_map measurable_neg.aemeasurable (by fun_prop)]
    simp only [abs_neg]
    linarith [(hM k).2,(hM (-k)).2]

theorem symm_currentMass (k w : ℝ) :
    X.symm.currentMass k w = (X.currentMass k w + X.currentMass (-k) w)/2 := by
  apply mass_symmetrize _ _ measurableSet_Icc
  ext x
  simp only [mem_preimage,mem_Icc,neg_le_neg_iff,neg_le]
  tauto

theorem symm_upper (h : UpperArc X.currentMass) : UpperArc X.symm.currentMass := by
  intro δ hδ
  obtain ⟨C,w₀,hC,h₀,hbound⟩ := h δ hδ
  refine ⟨C,w₀,hC,h₀,fun k w hw hw₀ => ?_⟩
  rw [X.symm_currentMass]
  linarith [hbound k w hw hw₀,hbound (-k) w hw hw₀]

theorem symm_lower (h : LowerArc X.currentMass) : LowerArc X.symm.currentMass := by
  intro δ hδ
  obtain ⟨c,w₀,hc,h₀,hbound⟩ := h δ hδ
  refine ⟨c,w₀,hc,h₀,fun k w hw hw₀ hk => ?_⟩
  rw [X.symm_currentMass]
  linarith [hbound k w hw hw₀ hk,hbound (-k) w hw hw₀ (by rwa [abs_neg])]

theorem symm_arcs (h : Arcs X.currentMass) : Arcs X.symm.currentMass :=
  ⟨X.symm_upper h.upper,X.symm_lower h.lower⟩

end Spectrum
end Kpz.ThermalTransport
