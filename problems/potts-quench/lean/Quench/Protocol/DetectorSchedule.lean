module

public import Quench.Protocol.Concatenation

/-!
# A detector test as a longer signed schedule

Append the detector pulse, its free compensation and the reversed
drive. The total time is zero. This schedule realizes the detector
echo exactly and depends continuously on the original settings.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {κ Y : Type*} [TopologicalSpace Y] {n : ℕ}

def twoFields (a : κ → ℝ) (i : ℕ) : κ → ℝ := if i = 1 then a else 0

def twoTimes (s : ℝ) (i : ℕ) : ℝ := if i = 1 then s else -s

def detectorControls (n : ℕ) (c : ℕ → κ → ℝ) (a : κ → ℝ) :=
  followed (n+2) (followed n c (twoFields a)) (reverseSteps n c)

def detectorTimes (n : ℕ) (t : ℕ → ℝ) (s : ℝ) :=
  followed (n+2) (followed n t (twoTimes s)) (reverseTimes n t)

theorem detectorControls_initial (n : ℕ) (c : ℕ → κ → ℝ) (a : κ → ℝ) :
    detectorControls n c a 0 = c 0 := by simp [detectorControls,followed]

theorem continuous_detectorControls {c : Y → ℕ → κ → ℝ} (hc : Continuous c)
    (n : ℕ) (a : κ → ℝ) : Continuous fun y => detectorControls n (c y) a := by
  unfold detectorControls
  exact continuous_followed (continuous_followed hc continuous_const _)
    (by unfold reverseSteps; fun_prop) _

theorem continuous_detectorTimes {t : Y → ℕ → ℝ} (ht : Continuous t)
    (n : ℕ) (s : ℝ) : Continuous fun y => detectorTimes n (t y) s := by
  unfold detectorTimes
  exact continuous_followed (continuous_followed ht continuous_const _)
    (by unfold reverseTimes reverseSteps; fun_prop) _

theorem detector_elapsed (t : ℕ → ℝ) (s : ℝ) :
    elapsed (detectorTimes n t s) (n+2+n) = 0 := by
  rw [detectorTimes,elapsed_followed,elapsed_followed,elapsed_reverse]
  have he : elapsed (twoTimes s) 2 = 0 := by simp [elapsed,Finset.sum_range_succ,twoTimes]
  rw [he,add_zero,add_neg_cancel]

variable [Fintype κ] {H J : Type*} [Fintype J] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ρ : Density H)
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (t : ℕ → ℝ) (v : Columns J H) (a : κ → ℝ) (s : ℝ)

theorem detector_two :
    ⟪v,train ρ hX (twoFields a) (twoTimes s) v 2⟫_ℂ =
      detectorEcho ρ (field_symmetric hX a) v s := by
  simp only [train,twoFields,twoTimes,show ¬2=1 by decide,ite_false,ite_true]
  rw [pulse_congr (field_symmetric hX 0) LinearMap.IsSymmetric.zero
    (show field X 0 = 0 by simp [field])]
  have he := (pulse ρ (J := J) LinearMap.IsSymmetric.zero s).inner_map_map v
    (pulse ρ LinearMap.IsSymmetric.zero (-s) (pulse ρ (field_symmetric hX a) s v))
  rw [← pulse_add,add_neg_cancel,pulse_zero] at he
  exact he.symm

theorem detector_schedule (n : ℕ) :
    trainEcho ρ hX (detectorControls n c a) (detectorTimes n t s) v (n+2+n) =
      detectorEcho ρ (field_symmetric hX a) (train ρ hX c t v n) s := by
  rw [trainEcho,detector_elapsed,pulse_zero,detectorControls,detectorTimes,
    train_followed,train_followed,train_adjoint]
  exact detector_two _ _ _ _ _

end Quench.Protocol
end
