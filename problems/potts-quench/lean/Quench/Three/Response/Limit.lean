module

public import Quench.Three.Response.Length
public import Quench.Three.Response.Reading

/-!
# Absolute susceptibility and the universal curve in the microscopic chain
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {κ T : ℝ} {L : ℕ → ℕ} {β p U : ℕ → ℝ}

/-- Calibration by an independently defined zero-temperature matrix element. -/
def susceptibilityScale (β : ℝ) (f : Colour → ℝ) :=
  β * units (reference β) f

theorem scale_pos (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop) :
    ∀ᶠ i in atTop, 0 < susceptibilityScale (β i) f := by
  have hu := units_pos hf hv (ring_length hβ) (fun i => reference_orthonormal (β i))
  filter_upwards [hu,hβ.eventually (eventually_gt_atTop 0)] with i hi h
  exact mul_pos h hi

def susceptibility (β : ℝ) (f : Colour → ℝ) := Kubo.lineResponse β 0 0 f

theorem line_scale (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hp : Tendsto (fun i => p i * (velocity ell * β i)) atTop (𝓝 (2*π*κ)))
    (hU : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => Kubo.lineResponse (β i) (p i) (U i) f / susceptibilityScale (β i) f)
      atTop (𝓝 (Thermal.profile x₀ (κ,T))) :=
  line_absolute hf hv (ring_length hβ) (fun i => reference_orthonormal (β i))
    (ring_close hβ) (ring_momentum hβ hp) hU

theorem susceptibility_limit (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop) :
    Tendsto (fun i => susceptibility (β i) f / susceptibilityScale (β i) f)
      atTop (𝓝 1) := by
  have h := line_scale hf hv hβ (p := fun _ => 0) (κ := 0) (by simp)
    (tendsto_const_nhds (x := 0))
  rw [Thermal.profile_origin (by norm_num) (by norm_num)] at h
  exact h

theorem normalized_limit {g h A : ℕ → ℝ} {a : ℝ} (hA : ∀ᶠ i in atTop, 0 < A i)
    (hg : Tendsto (fun i => g i / A i) atTop (𝓝 a))
    (hh : Tendsto (fun i => h i / A i) atTop (𝓝 1)) :
    Tendsto (fun i => g i / h i) atTop (𝓝 a) := by
  have ht := hg.div hh one_ne_zero
  rw [div_one] at ht
  exact ht.congr' (hA.mono fun _ hi => div_div_div_cancel_right₀ hi.ne' _ _)

/-- The derivative in the thermodynamic limit, relative to its uniform
static susceptibility. The momentum and the scaled age may both move. -/
theorem line_quench (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hp : Tendsto (fun i => p i * (velocity ell * β i)) atTop (𝓝 (2*π*κ)))
    (hU : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => Kubo.lineResponse (β i) (p i) (U i) f / susceptibility (β i) f)
      atTop (𝓝 (Thermal.profile x₀ (κ,T))) :=
  normalized_limit (scale_pos hf hv hβ) (line_scale hf hv hβ hp hU)
    (susceptibility_limit hf hv hβ)

/-- Same conclusion from a single sequence of finite rings in the
thermodynamic regime, with the derivative taken before passing to the limit. -/
theorem joint_scale (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hp : Tendsto (fun i => p i * (velocity ell * β i)) atTop (𝓝 (2*π*κ)))
    (hP : ∀ᶠ i in atTop, ∃ j : ℤ, p i * L i = 2*π*j) (hU : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => deriv (Kubo.release (β i) (p i) (β i*U i/(2*π)) f (L i)) 0 /
      susceptibilityScale (β i) f) atTop (𝓝 (Thermal.profile x₀ (κ,T))) :=
  joint_absolute hf hv (ring_length hβ) (fun i => reference_orthonormal (β i))
    (ring_close hβ) (ring_aspect hβ hl) (ring_momentum hβ hp) hP hU

theorem finite_static (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop) :
    Tendsto (fun i => deriv (Kubo.release (β i) 0 0 f (L i)) 0 / susceptibilityScale (β i) f)
      atTop (𝓝 1) := by
  have h := joint_scale hf hv hβ hl (p := fun _ => 0) (κ := 0) (by simp)
    (.of_forall fun _ => ⟨0,by simp⟩) (tendsto_const_nhds (x := 0))
  simpa only [mul_zero,zero_div,Thermal.profile_origin (by norm_num : 0 < x₀) (by norm_num)] using h

/-- Only finite Potts preparations, their measured slopes and the explicit
limiting curve occur in this statement. -/
theorem joint_quench (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hp : Tendsto (fun i => p i * (velocity ell * β i)) atTop (𝓝 (2*π*κ)))
    (hP : ∀ᶠ i in atTop, ∃ j : ℤ, p i * L i = 2*π*j) (hU : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => deriv (Kubo.release (β i) (p i) (β i*U i/(2*π)) f (L i)) 0 /
      deriv (Kubo.release (β i) 0 0 f (L i)) 0) atTop (𝓝 (Thermal.profile x₀ (κ,T))) :=
  normalized_limit (scale_pos hf hv hβ) (joint_scale hf hv hβ hl hp hP hU)
    (finite_static hf hv hβ hl)

end Quench.Potts.Three.Magnetic
end
