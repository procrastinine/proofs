module

public import Quench.Protocol.ArcPlan

/-!
# The unprepared ray as a finite trace

Dilation multiplies all free and controlled durations by one
number. Imaginary dilation gives the source partition function,
including the free final gap. On the real boundary this is
precisely the interference amplitude of the original Gibbs state.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {κ H : Type*} {m n : ℕ} {u : Angles n} {s B : ℝ}

def scaled (u : Angles n) (z : ℂ) (j : Fin n) := z*(u j:ℂ)

theorem scaled_actual (u : Angles n) (s : ℝ) :
    scaled u s = actual (fun j => s*u j) := by
  funext j
  simp [scaled,actual]

theorem scaled_imaginary (u : Angles n) (s : ℝ) :
    scaled u (down s) = imaginary (fun j => s*u j) := by
  funext j
  simp only [scaled,imaginary,down,ofReal_mul]
  ring

theorem scaled_budget (hu : ∀ j, 0 ≤ u j) (hb : B * (∑ j, u j) ≤ 1)
    {z : ℂ} (hz : z ∈ slab (-B) 0) : scaled u z ∈ budget (Fin n) 1 := by
  have he (j : Fin n) : depth (scaled u z) j = -z.im * u j := by simp [depth,scaled]
  refine ⟨fun j => by rw [he]; exact mul_nonneg (neg_nonneg.mpr hz.2) (hu j),?_⟩
  simp only [he,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (neg_le.mp hz.1) (Finset.sum_nonneg fun j _ => hu j)).trans hb

theorem Arcs.Terminal.dilated {A : Arcs m} {r : ℝ} (h : A.Terminal r) : (2-r)*r < 1 := by
  nlinarith [sq_pos_of_pos (sub_pos.mpr h.margin)]

theorem Arcs.Terminal.off {A : Arcs m} {r : ℝ} (h : A.Terminal r) (a : Fin m → κ)
    (hs : 0 < s) {t : ℝ} (ht : s*r < t) : dilate (pulses A a) s t = 0 := by
  have hh : r < t/s := (lt_div_iff₀ hs).mpr (by rwa [mul_comm])
  have he (j) : t/s ∉ A.band j := fun hj => hh.not_ge (h.upper j _ hj)
  ext i
  simp [dilate,pulses,he]

def Arcs.lengths (A : Arcs m) (a : Fin m → κ) := (A.plan a).choose

theorem Arcs.segments (A : Arcs m) (a : Fin m → κ) :
    Segments (pulses A a) (pulseControls a) (A.lengths a) := (A.plan a).choose_spec.1

theorem Arcs.terminal (A : Arcs m) (a : Fin m → κ) :
    A.Terminal (∑ j, A.lengths a j) := (A.plan a).choose_spec.2

variable [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {X : κ → H →ₗ[ℂ] H}
    (hX : ∀ i, (X i).IsSymmetric)

theorem arcs_expansion (hρ : ρ.Faithful) (A : Arcs m) (a : Fin m → κ)
    (hs : 0 < s) (hs' : s ≤ 2 - ∑ j, A.lengths a j) :
    fractionalTrace ρ ρ hX (pulseControls a) 1 (scaled (A.lengths a) (down s)) =
      partition (records ρ X) (dilate (pulses A a) s) := by
  have ht := A.terminal a
  have hp := ((A.segments a).dilate hs).program ρ hX
  have h₁ : (∑ j, s*A.lengths a j) ≤ 1 := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_right hs' ht.nonneg).trans ht.dilated.le
  have h₂ : ∀ t ∈ Ioo (∑ j, s*A.lengths a j) 1, sourceMap X (dilate (pulses A a) s) t = 0 := by
    intro t h
    rw [← Finset.mul_sum] at h
    simp [sourceMap,ht.off a hs h.1]
  rw [(hp.free h₁ h₂).partition hρ ((pulses_field A a).dilate s),scaled_imaginary,
    fractionalTrace,imaginary_duration,ofReal_one,sub_self,State.heat_zero,one_mul,
    ofReal_sub,ofReal_one]

theorem original_real (hρ : ρ.Faithful) (c : ℕ → κ → ℝ) (u : Angles n) (s : ℝ) :
    fractionalTrace ρ ρ hX c 1 (scaled u s) =
      ρ.echo (echoUnitary ρ hX c (extendTimes (fun j => s*u j)) n) := by
  have he (z : Fin n → ℂ) : fractionalTrace ρ ρ hX c 1 z = fractionalTrace ρ ρ hX c 0 z := by
    simp only [fractionalTrace,← State.heat_add]
    rw [sub_add_sub_cancel,sub_add_sub_cancel]
  rw [scaled_actual,he,← State.mixedEcho_zero ρ ρ,← fractionalTrace_real hX _ _ hρ hρ,
    times_extend]

omit [FiniteDimensional ℂ H] in
theorem original_shift (hρ : ρ.Faithful) :
    GibbsShift ρ ρ (field X 0) (-1) 1 where
  faithful := hρ
  positive := one_pos
  change x := by simp [field]

end Quench.Protocol
end
