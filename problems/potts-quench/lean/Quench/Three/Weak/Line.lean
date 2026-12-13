module

public import Quench.Three.Weak.Vague
public import Quench.Kubo.SpatialLine

/-!
# Taking the thermodynamic limit before cooling and removing a weak field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Thermal
local notation "x₀" => (2/15:ℝ)
variable {B U Z : ℕ → ℝ} {L : ℕ → ℕ} {T z ε : ℝ}

open Spatial.Arcs MeasureTheory
variable {G : ℕ → ℤ → Colour → ℝ} {F : ℕ → Colour → ℝ}

def lineWeak (β T : ℝ) (f : Colour → ℝ) (g : ℤ → Colour → ℝ) (z : ℝ) :=
  (fieldAmplitude β)⁻¹ *
    lineSpatial β (β*T/(2*π)) f g (fieldCoupling β*z)

/-- Absolute mass per site in a spatially varying preparation. -/
def siteSize (g : ℤ → Colour → ℝ) (j : ℤ) := ∑ a, |g j a|

theorem siteSize_nonneg (g : ℤ → Colour → ℝ) (j : ℤ) : 0 ≤ siteSize g j :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem fieldSize_le {g : ℤ → Colour → ℝ} (hg : Summable (siteSize g)) (n : ℕ) :
    fieldSize (cutField g n) ≤ ∑' j, siteSize g j :=
  sample_sum hg (siteSize_nonneg _) _

theorem lineWeak_limit (hβ : 0 < β) {g : ℤ → Colour → ℝ} (hg : Summable (siteSize g))
    (T z : ℝ) (f : Colour → ℝ) :
    Tendsto (fun n => weakReading β T f n (cutField g n) z) atTop (𝓝 (lineWeak β T f g z)) :=
  (lineSpatial_limit (g := g) hβ hg (fun j _ => single_le_sum
    (f := fun i => |g j i|) (fun _ _ => abs_nonneg _) (mem_univ _)) _ _ _).const_mul _

theorem infinite_from_rings (hβ : Tendsto B atTop atTop)
    (hg : ∀ᶠ i in atTop, Summable (siteSize (G i)))
    (ha : ∀ L : ℕ → ℕ, Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop →
      Tendsto (fun i => weakReading (B i) (U i) (F i) (L i) (cutField (G i) (L i)) (Z i) /
        Z i) atTop (𝓝 b)) :
    Tendsto (fun i => lineWeak (B i) (U i) (F i) (G i) (Z i) / Z i) atTop (𝓝 b) := by
  let A (i : ℕ) (n : ℕ) :=
    weakReading (B i) (U i) (F i) n (cutField (G i) n) (Z i) / Z i
  let H (i : ℕ) := lineWeak (B i) (U i) (F i) (G i) (Z i) / Z i
  have he (i : ℕ) : ∃ n : ℕ, 0 < B i → Summable (siteSize (G i)) →
      (i:ℝ) ≤ n/(velocity ell * B i) ∧ dist (A i n) (H i) < 1/(i+1:ℝ) := by
    by_cases hh : 0 < B i ∧ Summable (siteSize (G i))
    · have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (mul_pos speed_pos hh.1)
      have ht : Tendsto (A i) atTop (𝓝 (H i)) :=
        (lineWeak_limit hh.1 hh.2 _ _ _).div_const _
      obtain ⟨n,hn⟩ := ((hl.eventually (eventually_ge_atTop (i:ℝ))).and
        (Metric.tendsto_nhds.mp ht (1/(i+1:ℝ)) (by positivity))).exists
      exact ⟨n,fun _ _ => hn⟩
    exact ⟨0,fun h₁ h₂ => (hh ⟨h₁,h₂⟩).elim⟩
  choose L hL using he
  have hh := ((hβ.eventually (eventually_gt_atTop 0)).and hg).mono fun i hi =>
    hL i hi.1 hi.2
  have hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop :=
    tendsto_atTop_mono' atTop (hh.mono fun _ h => h.1) tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hh,Metric.tendsto_nhds.mp (ha L hl) _ (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))]
    with i hi h₁ h₂
  rw [dist_comm]
  refine (dist_triangle _ (A i (L i)) _).trans_lt ?_
  rw [dist_comm b]
  exact (add_lt_add h₁ (hi.2.trans h₂)).trans_eq (add_halves ε)

end Quench.Potts.Three.Magnetic
end
