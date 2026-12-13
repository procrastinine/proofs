module

public import Quench.Three.Spin.FourierLimit

/-!
# Changing the circumference by an integer factor

The second table in a rotated torus has a different circumference
but the same spin normalization. These rescalings keep the original
spectrum at factor one and use all positive integer circumferences.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {ι : Type*} {l : Filter ι} {n k : ι → ℕ}
  {x r θ : ℝ} {a b : Label} {w v : Weights} {A : ι → ℝ} {f : Colour → ℝ}

def stretch (j n : ℕ) := n + n*j

instance {n : ℕ} [NeZero n] (j : ℕ) : NeZero (stretch j n) :=
  ⟨by unfold stretch; have := NeZero.pos n; omega⟩

theorem stretch_cast (j n : ℕ) : (stretch j n:ℝ) = (j+1:ℝ)*n := by
  unfold stretch
  push_cast
  ring

theorem stretch_large (j : ℕ) (hn : Tendsto n l atTop) :
    Tendsto (fun i => stretch j (n i)) l atTop :=
  tendsto_atTop_mono (fun i => Nat.le_add_right (n i) (n i*j)) hn

variable [∀ i, NeZero (n i)]

theorem stretch_ratio (j : ℕ) (n : ℕ) [NeZero n] :
    (stretch j n:ℝ)/n = j+1 := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [stretch_cast,mul_div_cancel_right₀ _ hp]

omit [∀ i, NeZero (n i)] in
theorem divided (j : ℕ) (hk : Tendsto (fun i => (k i:ℝ)/n i) l (𝓝 (x/(2*π)))) :
    Tendsto (fun i => (k i:ℝ)/stretch j (n i)) l (𝓝 ((x/(j+1))/(2*π))) := by
  rw [div_right_comm]
  refine (hk.div_const ((j:ℝ)+1)).congr fun i => ?_
  rw [stretch_cast,div_div,mul_comm (n i:ℝ)]

theorem mark (j : ℕ) (hn : Tendsto n l atTop) (hr : 0 < r) (hr' : r < 2*π*(j+1)) :
    ∃ t : ∀ i, Fin (stretch j (n i)),
      Tendsto (fun i => ((t i).val:ℝ)/n i) l (𝓝 (r/(2*π))) := by
  have hp : 0 < r/(2*π) := by positivity
  have hu : r/(2*π) < j+1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hl (i : ι) : ⌊r/(2*π) * (n i:ℝ)⌋₊ < stretch j (n i) := by
    have hn' : 0 < (n i:ℝ) := by exact_mod_cast NeZero.pos _
    have h := (Nat.floor_le (by positivity : 0 ≤ r/(2*π) * (n i:ℝ))).trans_lt
      (mul_lt_mul_of_pos_right hu hn')
    rw [← stretch_cast] at h
    exact_mod_cast h
  exact ⟨fun i => ⟨_,hl i⟩,
    (tendsto_nat_floor_mul_div_atTop hp.le).comp (tendsto_natCast_atTop_atTop.comp hn)⟩

theorem stretch_inverse (j : ℕ) (n : ℕ) [NeZero n] :
    (n:ℝ)/stretch j n = 1/(j+1) := by
  rw [one_div,← stretch_ratio j n,inv_div]

omit [∀ i, NeZero (n i)] in
theorem time_vertical (j : ℕ) (hn : Tendsto n l atTop) (hr : 0 < r) :
    ∃ t : ι → ℕ, Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 (r/(2*π))) ∧
      Tendsto (fun i => (t i:ℝ)/stretch j (n i)) l (𝓝 ((r/(j+1))/(2*π))) := by
  have h : Tendsto (fun i => (⌊r/(2*π) * (n i:ℝ)⌋₊:ℝ)/n i) l (𝓝 (r/(2*π))) :=
    (tendsto_nat_floor_mul_div_atTop (show 0 ≤ r/(2*π) by positivity)).comp
      (tendsto_natCast_atTop_atTop.comp hn)
  exact ⟨_,h,divided j h⟩

end Quench.Potts.Three.Magnetic
