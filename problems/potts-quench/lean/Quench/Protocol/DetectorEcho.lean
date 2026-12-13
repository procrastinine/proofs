module

public import Quench.Protocol.FreeDisplacement

/-!
# A signed detector echo in finite dimension

The common derivative modulus now has the exponent one half minus b
in both terms. A free displacement bound and a field expectation
bound suffice. All propagators in the estimate are the spectral
unitaries of the given Hamiltonians.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {T : H →ₗ[ℂ] H}
    {v : Columns J H} {C b D M : ℝ}

def detectorEcho (ρ : Density H) (hT : T.IsSymmetric) (v : Columns J H) (s : ℝ) :=
  ⟪pulse ρ LinearMap.IsSymmetric.zero s v,pulse ρ hT s v⟫_ℂ

def insertedReading (ρ : Density H) (hT : T.IsSymmetric) (v : Columns J H) (s : ℝ) :=
  ⟪pulse ρ LinearMap.IsSymmetric.zero s v,leftAction J T (pulse ρ hT s v)⟫_ℂ

theorem detectorEcho_deriv (ρ : Density H) (hT : T.IsSymmetric) (v : Columns J H) (s : ℝ) :
    HasDerivAt (detectorEcho ρ hT v) (-I * insertedReading ρ hT v s) s := by
  have hh := pulse_overlap_deriv ρ LinearMap.IsSymmetric.zero hT s v v
  rw [sub_zero] at hh
  exact hh

theorem detectorEcho_zero (ρ : Density H) (hT : T.IsSymmetric) (hv : ‖v‖ = 1) :
    detectorEcho ρ hT v 0 = 1 := by
  rw [detectorEcho,pulse_zero,pulse_zero,inner_self_eq_norm_sq_to_K,hv]
  simp

def coherentScale (D C b : ℝ) := C * (16*D+40)^b

def endpointScale (D C b M : ℝ) :=
  C * mixedScale (probeCap D C b) b * (Real.sqrt (displacementScale D C b))^(1-2*b) +
    detectorScale (probeCap D C b) C b M

theorem endpointScale_nonnegative (hd : 0 ≤ D) (hc : 0 ≤ C) (b M : ℝ) :
    0 ≤ endpointScale D C b M := by
  have hh := mixedScale_nonnegative (show 0 ≤ probeCap D C b from le_max_of_le_left hd) b
  unfold endpointScale detectorScale
  positivity

theorem ReadingBound.vectorProbe (h : ReadingBound ρ T C b) (hv : BoundedState ρ D v)
    (hm : 0 ≤ M) (hf : FreeDisplacement ρ M v) {s : ℝ} (hs : 0 ≤ s) :
    VectorProbe (Columns J H) (detectorEcho ρ h.symmetry v) (detector T v)
      (coherentScale (probeCap D C b) C b) (displacementScale D C b)
      (detectorScale (probeCap D C b) C b M) (1-2*b) ((1-2*b)/2) s := by
  have hx := (h.free.pulse_bound hv s).mono (show _ ≤ probeCap D C b from le_max_right _ _)
  have hy := (h.pulse_bound hv s).mono (show _ ≤ probeCap D C b from le_max_right _ _)
  refine ⟨leftAction J T,_,_,hx.1.le,hy.1.le,?_,?_,?_,detectorEcho_deriv _ _ _ _⟩
  · simpa only [abs_of_nonneg hs] using h.displacement hv s
  · exact h.estimate.coherent h.nonnegative h.exponent h.faithful hx.1.le hx.1.le hy.1.le
      hx.2 hx.2 hy.2
  · simpa only [abs_of_nonneg hs,detector] using h.free_increment hv hm hf s

theorem ReadingBound.inserted (h : ReadingBound ρ T C b) (hv : BoundedState ρ D v)
    (hm : 0 ≤ M) (hf : FreeDisplacement ρ M v) (s : ℝ) :
    ‖insertedReading ρ h.symmetry v s - detector T v‖ ≤
      endpointScale D C b M * |s|^((1-2*b)/2) := by
  have hx := (h.free.pulse_bound hv s).mono (show _ ≤ probeCap D C b from le_max_right _ _)
  have hy := (h.pulse_bound hv s).mono (show _ ≤ probeCap D C b from le_max_right _ _)
  have he := h.cross hx hy hx
  rw [map_sub,inner_sub_right] at he
  have hd := Real.le_sqrt_of_sq_le (h.displacement hv s)
  have hn := displacementScale_nonnegative (hv.nonnegative h.faithful) h.nonnegative b
  rw [Real.sqrt_mul hn] at hd
  rw [endpointScale,add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (detector T (pulse ρ LinearMap.IsSymmetric.zero s v)) _).trans
  refine add_le_add (he.trans ?_) (h.free_increment hv hm hf s)
  rw [Real.rpow_div_two_eq_sqrt _ (abs_nonneg s),mul_assoc _ ((Real.sqrt _) ^ _),
    ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd (by linarith [h.threshold]))
    (mul_nonneg h.nonnegative (mixedScale_nonnegative (hx.nonnegative h.faithful) b))

end Quench.Protocol
end
