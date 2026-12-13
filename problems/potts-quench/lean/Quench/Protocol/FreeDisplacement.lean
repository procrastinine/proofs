module

public import Quench.Protocol.DetectorChange

/-!
# Free increments at the endpoint exponent

Start a second trajectory in a preparation evolved by the extra
duration s under its own generator. It differs only by phases of
its columns. These phases persist after every common step. Moving
the initial pulse to the far end and changing its field to zero
costs order |s| in squared distance, including for many switches.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Finset

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {v : Columns J H}
    {κ : Type*} [Fintype κ] {K : κ → ℝ} {b R D V : ℝ}
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    {c : ℕ → κ → ℝ} (t : ℕ → ℝ) {n : ℕ}

def FreeDisplacement (ρ : Density H) (M : ℝ) (v : Columns J H) :=
  ∀ s : ℝ, ∃ w, ColumnPhases v w ∧
    ‖pulse ρ LinearMap.IsSymmetric.zero s v - w‖^2 ≤ M * |s|

omit [Fintype J] [FiniteDimensional ℂ H] in
theorem SourceBound.insertionScale_nonnegative (h : SourceBound ρ X K b)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hv : 0 ≤ V) : 0 ≤ insertionScale K b R D V :=
  mul_nonneg (h.switchScale_nonnegative hr hd) (add_nonneg hv hr)

theorem train_displacement (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    (hv : ∀ i ≤ n, BoundedState ρ D (train ρ hX c t v i))
    (hs : ∀ s, ColumnPhases v (pulse ρ (field_symmetric hX (c 0)) s v)) :
    FreeDisplacement ρ (insertionScale K b R D V) (train ρ hX c t v n) := by
  intro s
  let w := pulse ρ (field_symmetric hX (c 0)) s v
  have hp (i) : ColumnPhases (train ρ hX c t v i) (train ρ hX c t w i) :=
    (hs s).train hX _ _ _
  refine ⟨_,hp n,?_⟩
  simpa [w] using insertion_distance hX t h hc hv (fun i hi => (hp i).bounded (hv i hi)) s

omit [Fintype J] in
theorem prepared_displacement (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    {σ : Density H} {p P : ℝ} (hd : ‖c 0‖ ≤ P)
    (hg : GibbsShift ρ σ (field X (c 0)) (-1) p) :
    FreeDisplacement ρ (insertionScale K b R (drivenCap K b P R V) V)
      (train ρ hX c t σ.purify n) :=
  train_displacement hX t h hc (h.prepared_train hX t hc hd hg)
    (hg.stationary (field_symmetric hX _))

def probeCap (D C b : ℝ) := max D (pulseCap D C b)

variable {M C : ℝ} {T : H →ₗ[ℂ] H}

theorem ReadingBound.free_increment (h : ReadingBound ρ T C b)
    (hv : BoundedState ρ D v) (hm : 0 ≤ M) (hf : FreeDisplacement ρ M v)
    (s : ℝ) :
    ‖detector T (pulse ρ LinearMap.IsSymmetric.zero s v) - detector T v‖ ≤
      detectorScale (probeCap D C b) C b M * |s|^((1-2*b)/2) := by
  obtain ⟨w,hp,hd⟩ := hf s
  have hw : BoundedState ρ (probeCap D C b) w := (hp.bounded hv).mono (le_max_left _ _)
  have hx : BoundedState ρ (probeCap D C b) (pulse ρ LinearMap.IsSymmetric.zero s v) :=
    (h.free.pulse_bound hv s).mono (le_max_right _ _)
  have he := h.detector_error hx hw hm (abs_nonneg s) hd
  unfold detector at he ⊢
  rwa [hp.expect] at he

end Quench.Protocol
end
