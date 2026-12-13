module

public import Quench.Protocol.PreparationChange

/-!
# Comparing time schedules

If one schedule is ahead of the other by a signed duration, insert
a pulse for this difference. At the next step, only the change in
its field needs to be estimated. A field error on the step itself
adds the integrated change. For scalar tests these bounds are
linear, using mixed elements before taking any square root.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

def elapsed (t : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, t (i+1)

def offset (t u : ℕ → ℝ) (n : ℕ) := elapsed u n - elapsed t n

theorem offset_step (t u : ℕ → ℝ) (n : ℕ) :
    offset t u (n+1) + t (n+1) = u (n+1) + offset t u n := by
  simp only [offset,elapsed,Finset.sum_range_succ]
  ring

variable {κ : Type*} [Fintype κ] {K : κ → ℝ} {b R D : ℝ}
    {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {x y v : Columns J H}
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric) {a d p : κ → ℝ}

theorem control_test (h : SourceBound ρ X K b) (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R)
    (hy : BoundedState ρ D y) (hv : BoundedState ρ (switchCap K b R D) v) (s : ℝ) :
    ‖⟪y,pulse ρ (field_symmetric hX a) s v⟫_ℂ -
      ⟪y,pulse ρ (field_symmetric hX d) s v⟫_ℂ‖ ≤
        switchScale K b R D / 2 * (|s| * ‖a-d‖) := by
  have hu : BoundedState ρ (switchCap K b R D) (pulse ρ (field_symmetric hX d) (-s) y) :=
    ((h.strength hX hd).pulse_bound hy (-s)).mono (le_max_right _ _)
  have hh := h.field hX (a-d)
  rw [field_sub] at hh
  have he := (h.strength hX hd).overlap (h.strength hX ha) hh hu hv s
  have hf : pulse ρ (field_symmetric hX d) s (pulse ρ (field_symmetric hX d) (-s) y) = y := by
    rw [← pulse_add,add_neg_cancel,pulse_zero]
  have hg := (pulse ρ (field_symmetric hX d) s).inner_map_map
    (pulse ρ (field_symmetric hX d) (-s) y) v
  rw [hf] at hg he
  rw [hg]
  exact he.trans_eq (by unfold switchScale stepScale; ring)

theorem schedule_step (h : SourceBound ρ X K b) (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R)
    (hp : ‖p‖ ≤ R) (hx : BoundedState ρ D x) (hy : BoundedState ρ D y)
    (hv : BoundedState ρ D v) (δ ε t u : ℝ) (ht : ε + t = u + δ)
    (hxy : pulse ρ (field_symmetric hX d) u x = y) :
    ‖⟪y,pulse ρ (field_symmetric hX a) ε (pulse ρ (field_symmetric hX a) t v)⟫_ℂ -
      ⟪x,pulse ρ (field_symmetric hX p) δ v⟫_ℂ‖ ≤
        switchScale K b R D / 2 * (|u| * ‖a-d‖ + |δ| * ‖a-p‖) := by
  let w := pulse ρ (field_symmetric hX a) δ v
  have hw : BoundedState ρ (switchCap K b R D) w :=
    ((h.strength hX ha).pulse_bound hv δ).mono (le_max_right _ _)
  have hb := control_test hX h ha hd hy hw u
  have he := (pulse ρ (field_symmetric hX d) u).inner_map_map x w
  rw [hxy] at he
  rw [he] at hb
  rw [← pulse_add,ht,pulse_add,mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,w⟫_ℂ _).trans
    (add_le_add hb (control_test hX h ha hp hx (hv.mono (le_max_left _ _)) δ))

end Quench.Protocol
end
