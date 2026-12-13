module

public import Quench.Potts.Columns.ArcProbe

/-!
# An infinite-chain quench at fixed temperature and nonzero field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Spatial.Arcs
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {u g : ℤ → C → ℝ} {v : ℤ → ℝ} {k : ℕ} {β : ℝ}

/-- A product of finitely many diagonal detectors after release. The time
is measured here in units of β, and g already contains the factor β. -/
def productReading (β t : ℝ) (u g : ℤ → C → ℝ) (n : ℕ) :=
  (signal β (cutField u n) (cutField g n) t).re /
    (signal β (cutField (fun _ _ => 1) n) (cutField g n) 0).re

theorem product_limit (hβ : 0 ≤ β) (hu : Supported (fun _ => 1) u k)
    (hv : Summable v) (hg : ∀ j i, |g j i| ≤ v j) (t : ℝ) :
    ∃ x, Tendsto (productReading β t u g) atTop (𝓝 x) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty C)
  have h (j : ℤ) := (abs_nonneg _).trans (hg j i)
  obtain ⟨x,hx⟩ := signal_limit hβ hu hv h hg t
  have h₁ : Supported (fun _ : C => (1:ℝ)) (fun _ _ => 1) 0 := fun _ _ => rfl
  obtain ⟨y,hy⟩ := signal_limit hβ h₁ hv h hg 0
  have he := (Complex.continuous_re.tendsto y).comp hy
  have hp := (Real.exp_pos _).trans_le (ge_of_tendsto' he (ratio_floor β hv h hg))
  exact ⟨x.re/y.re,((Complex.continuous_re.tendsto x).comp hx).div he hp.ne'⟩

/-- The physical reading on the line, at physical time t and with
preparing Hamiltonian $H-h\sum_j g_j$. -/
def lineSpatial (β t : ℝ) (f : C → ℝ) (g : ℤ → C → ℝ) (h : ℝ) :=
  atTop.limUnder (fun n => spatial β t f n (cutField g n) h)

/-- Existence for arbitrary finite temperature, field strength and time.
No assumptions on critical exponents or the signs of the spins are needed. -/
theorem lineSpatial_limit (hβ : 0 < β)
    (hv : Summable v) (hg : ∀ j i, |g j i| ≤ v j)
    (t : ℝ) (f : C → ℝ) (h : ℝ) :
    Tendsto (fun n => spatial β t f n (cutField g n) h) atTop
      (𝓝 (lineSpatial β t f g h)) := by
  let G (j : ℤ) (i : C) := (β*h)*g j i
  have he (j : ℤ) (i : C) : |G j i| ≤ |β*h| * v j := by
    unfold G
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _ _) (abs_nonneg _)
  obtain ⟨x,hx⟩ := product_limit hβ.le (spot_support f) (hv.mul_left _) he (t/β)
  refine tendsto_nhds_limUnder ⟨x,hx.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  have hh := physical_ratio β (t/β) h f (cutField g n)
  rw [mul_div_cancel₀ _ hβ.ne'] at hh
  exact hh.symm

end Quench.Potts.Kubo
end
