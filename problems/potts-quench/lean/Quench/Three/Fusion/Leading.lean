module

public import Quench.Three.Fusion.Scaling
public import Quench.Three.Fusion.Drive

/-!
# The first harmonic of the normalized three-state row

Translation by one half takes the full strip coordinate to the
coordinate centered at zero. The logarithm of the squared eigenvalue
then has two explicit exponential coefficients.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Complex
open Interpolation (stripCos)

def harmonic (r p : ℝ) (t : ℂ) :=
  -(r:ℂ) * stripSin (t+1/2) - ((p:ℂ)*I) * stripCos (t+1/2)

def forwardCoeff (r p : ℝ) := -((r:ℂ)+p)/4

def backwardCoeff (r p : ℝ) := ((p:ℂ)-r)/4

theorem harmonic_scale (r p : ℝ) (n : ℕ) (t : ℂ) :
    (n:ℂ)*harmonic r p t = harmonic (n*r) (n*p) t := by
  rw [harmonic,harmonic]
  push_cast
  ring

theorem harmonic_limit {ι : Type*} {l : Filter ι} {R P : ι → ℝ} {r p : ℝ}
    {T : ι → ℂ} {t : ℂ} (hr : Tendsto R l (𝓝 r)) (hp : Tendsto P l (𝓝 p))
    (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => harmonic (R i) (P i) (T i)) l (𝓝 (harmonic r p t)) := by
  have hs := (show Continuous (fun z => stripSin (z+1/2)) by unfold stripSin;fun_prop)
    |>.continuousAt.tendsto.comp ht
  have hc := (show Continuous (fun z => stripCos (z+1/2)) by unfold stripCos;fun_prop)
    |>.continuousAt.tendsto.comp ht
  exact ((hr.ofReal.neg).mul hs).sub ((hp.ofReal.mul_const I).mul hc)

theorem mode_cos (z : ℂ) : mode z + (mode z)⁻¹ = 2*cos (Real.pi*z) := by
  rw [mode,frequency,← exp_neg,show (Real.pi:ℂ)*I*z = Real.pi*z*I by ring,
    ← neg_mul,exp_mul_I,exp_mul_I,cos_neg,sin_neg]
  ring

theorem mode_sin (z : ℂ) : mode z - (mode z)⁻¹ = 2*I*sin (Real.pi*z) := by
  rw [mode,frequency,← exp_neg,show (Real.pi:ℂ)*I*z = Real.pi*z*I by ring,
    ← neg_mul,exp_mul_I,exp_mul_I,cos_neg,sin_neg]
  ring

theorem harmonic_mode (r p : ℝ) (z : ℂ) :
    harmonic r p z / 2 = forwardCoeff r p / mode z + backwardCoeff r p * mode z := by
  rw [harmonic,stripSin,stripCos,show (Real.pi:ℂ)*(z+1/2) = Real.pi*z+Real.pi/2 by ring,
    sin_add,cos_add,cos_pi_div_two,sin_pi_div_two,div_eq_mul_inv (forwardCoeff _ _),
    forwardCoeff,backwardCoeff]
  linear_combination (r:ℂ)/4 * mode_cos z - (p:ℂ)/4 * mode_sin z

namespace Level

open Cubic

variable {n : ℕ} (L : Level n) {β : Bulk ell} {m : ℝ} {t : ℂ}

theorem harmonic_estimate (hw : β.Wide) (hn : 0 < n) (hm : 0 < m) (hr : m ≤ radius 1)
    (hs : L.small β ≤ m) (ht : t ∈ strip) (hi : |t.im| ≤ 1) :
    ∃ g : ℂ, exp g = L.B β t ^ 2 ∧
      ‖g-harmonic (L.rate β) L.momentum t‖ ≤ bound 1 * m^3 := by
  have h₁ : 1+21 ≤ height m := height_ge hm hr
  have h₂ : L.toRowLine.Window β (height m) :=
    ⟨hn,ell_three,ell_pos.le,ell_upper,hw,by linarith,
      (mul_le_mul_of_nonneg_right (show L.small β ≤ 8*m by linarith)
        (Real.exp_pos _).le).trans (Cubic.scale hm)⟩
  obtain ⟨R⟩ := h₂.log_row
  have hc := compact_mem (B := 1) (central_band ht) (by simpa using hi)
  refine ⟨R.g (t+1/2),?_,R.cubic zero_le_one hm hr hc⟩
  rw [L.B_twice β,R.value _ (RowLine.LogRow.compact_tube (by linarith) hc)]

end Level

end Quench.Potts.Three.Spectral
end
