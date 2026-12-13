module

public import Quench.Three.Weak.LineVague

/-!
# Thermodynamic limit and cooling with a moving point source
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

variable {u : Colour → ℝ} {J : ℕ → ℤ} {r : ℝ}

/-- Source profile for an atom of fixed scaled mass. -/
def lineAtom (β : ℝ) (u : Colour → ℝ) (j k : ℤ) :=
  if k = j then fieldLength β • u else 0

theorem lineAtom_zero (hu : ∑ a, u a = 0) (β : ℝ) (j k : ℤ) :
    ∑ a, lineAtom β u j k a = 0 := by
  by_cases h : k = j <;> simp [lineAtom,h,← mul_sum,hu]

theorem lineAtom_summable (β : ℝ) (u : Colour → ℝ) (j : ℤ) :
    Summable (siteSize (lineAtom β u j)) := by
  refine summable_of_ne_finset_zero (s := {j}) ?_
  intro k hk
  simp only [mem_singleton] at hk
  simp [siteSize,lineAtom,hk]

theorem lineAtom_size (hβ : 0 < β) (u : Colour → ℝ) (j : ℤ) :
    ∑' k, siteSize (lineAtom β u j) k = (∑ a, |u a|) * fieldLength β := by
  rw [tsum_eq_single j (fun k hk => by simp [siteSize,lineAtom,hk])]
  simp [siteSize,lineAtom,abs_mul,abs_of_pos (fieldLength_pos hβ),← mul_sum]
  rw [mul_comm]

theorem lineAtom_sample (hβ : 0 < β) (f u : Colour → ℝ) (j : ℤ) (φ : ℝ → ℝ) :
    lineSample β f (lineAtom β u j) φ = spinDot f u * φ (j/fieldLength β) := by
  rw [lineSample,tsum_eq_single j (fun k hk => by simp [lineAtom,hk,spinDot])]
  have he : spinDot f (lineAtom β u j j) = fieldLength β * spinDot f u := by
    simp [spinDot,lineAtom,mul_left_comm (f _),← mul_sum,mul_div_assoc]
  rw [he,mul_assoc,inv_mul_cancel_left₀ (fieldLength_pos hβ).ne']

theorem line_weak_point (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto B atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0) (hu' : ∑ a, u a = 0)
    (hj : Tendsto (fun i => (J i:ℝ)/fieldLength (B i)) atTop (𝓝 r)) :
    Tendsto (fun i => lineWeak (B i) (U i) f (lineAtom (B i) u (J i)) (Z i) / Z i)
      atTop (𝓝 (spinDot f u * pointProfile x₀ (r,T))) := by
  let w := spinDot f u
  let μ := ENNReal.ofReal (max w 0) • Measure.dirac r
  let ν := ENNReal.ofReal (max (-w) 0) • Measure.dirac r
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have he (φ : ℝ → ℝ) : (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) = w * φ r := by
    unfold μ ν
    rw [integral_smul_measure,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal (le_max_right _ _),ENNReal.toReal_ofReal (le_max_right _ _),
      smul_eq_mul,smul_eq_mul,← sub_mul]
    congr 1
    rcases le_total 0 w with h|h <;> simp [h]
  have ht := hβ.eventually (eventually_gt_atTop 0)
  have h : LineProjectedLimit B (fun _ => f) (fun i => lineAtom (B i) u (J i)) μ ν := by
    intro φ hc _
    rw [he]
    refine (((hc.tendsto r).comp hj).const_mul w).congr' ?_
    filter_upwards [ht] with i hi
    exact (lineAtom_sample hi _ _ _ _).symm
  change Tendsto _ _ (𝓝 (w * pointProfile x₀ (r,T)))
  rw [← he (fun x => pointProfile x₀ (x,T))]
  refine line_weak_vague hβ hu hz hne (fun _ => hf) (fun _ => hv)
    (fun i k => lineAtom_zero hu' (B i) (J i) k) (K := ∑ a, |u a|) (by positivity)
    (.of_forall fun i => lineAtom_summable _ _ _) ?_ h
  exact ht.mono fun i hi => (lineAtom_size hi _ _).le

end Quench.Potts.Three.Magnetic
end
