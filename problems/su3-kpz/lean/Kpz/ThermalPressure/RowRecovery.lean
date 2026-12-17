import Kpz.ThermalPressure.RowBudget

/-!
# Tested thermal recovery with an explicit aperture and fusion discrepancy
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}
attribute [local irreducible] stripPhase

open ThermalHierarchy
variable {site : RowIndex d} {c : Flows}

def budget (μ : Measure Ω) (site : RowIndex d) (c : Flows)
    (M A E K D T B L : ℝ) (J : ℂ) (r : ℕ) :=
  ((rowSupport d M).card : ℝ)*(E*(1-T)*momentCost μ T B) +
    (loss T L + K+11)*D^2*bill d M A J r +
    |c 0| *((π^3/24)*D^2*width site^4)

lemma weighted_charge {E : ℝ} (hw : Window μ F M R D T B)
    (hs : WeightLaw P W r J) (Z : Jet.Test Ω) (C : Cutoff) (hm : width site ≤ M)
    (hh : ∀ i ∈ rowSupport d M,
      |(∫ x, g W r i x * paired μ Z (F i) T x) -
        (∫ x, regularDrift P W r i x * realLift μ Z (F i) x) -
        (if i = site then ∫ w, Z.z w * frequency (F i) c r w ∂μ else 0)| ≤
          E*(1-T)*momentCost μ T B + loss T L * D^2 * (π * price A J i / width i ^ r)) :
    |sumTest C M (chargeTerm μ Z F P W r T) -
      ∫ w, Z.z w * frequency (F site) c r w ∂μ| ≤
        ((rowSupport d M).card : ℝ)*(E*(1-T)*momentCost μ T B) + loss T L * D^2*bill d M A J r :=
    by
  let f := fun i =>
    (if i = site then ∫ w, Z.z w * frequency (F i) c r w ∂μ else 0)
  have hp := (width_pos site).trans_le hm
  have ht : ∑ i ∈ rowSupport d M, C.atScale M (width i) * f i =
      ∫ w, Z.z w * frequency (F site) c r w ∂μ := by
    rw [sum_eq_single_of_mem site (active hm)]
    · simp [f,C.scale_left hp hm]
    · intro i _ hi
      simp [f,hi]
  rw [← ht,sumTest,←sum_sub_distrib,bill,mul_sum,← nsmul_eq_mul,←Finset.sum_const,
    ←sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hq := (hw.energy i hi).bounds (hw.regular i).lift Z hw.aperture
  have hr : Integrable (fun x => regularDrift P W r i x * realLift μ Z (F i) x) :=
    hq.2.1.integrable (drift_linear hs i)
  simp only [chargeTerm,integral_sub (hw.paired_integrable hs Z hi) hr,←mul_sub]
  exact (mask_cost _ _ _ _).trans (hh i hi)

lemma absorb_three {a b c d e g m x u v : ℝ} (hx : |a-b| ≤ x)
    (hu : |a-c+e-d| ≤ u) (hv : |e| ≤ v) (he : x+u+v = g) (hm : m = b-c-d) :
    |m| ≤ g := by
  rw [hm,← he]
  rw [abs_le] at hx hu hv ⊢
  constructor <;> linarith

/-- Width summation leaves only one linear observation of the fusion error.
The constant E is independent of the momentum interval and the aperture. -/
theorem recovery (hk : KernelIdentity site P W c r) (hs : WeightLaw P W r J)
    {Ω : Type*} [MeasurableSpace Ω] :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {μ : Measure Ω} [IsFiniteMeasure μ], ∀ ⦃A : ℝ⦄, Shape P W r J A →
    ∀ {F : RowIndex d → Ω → ℂ → ℂ} {M R D T B L K : ℝ} {C : Cutoff},
      Window μ F M R D T B → MaskStep C K → width site ≤ M →
      1 ≤ L → (2/L)*B ≤ D^2 → ∀ Z : Jet.Test Ω,
      |(∫ w, Z.z w * frequency (F site) c r w ∂μ) -
        sumTest C M (discrepancy μ Z F P W r T) -
        boundaryTest μ Z F P W r C M| ≤ budget μ site c M A E K D T B L J r := by
  obtain ⟨E,hE,he⟩ := row_charge (Ω:=Ω) hk hs
  refine ⟨E,hE,?_⟩
  intro μ _ A ha F M R D T B L K C hw hc hm hl hd Z
  have hh := weighted_charge hw hs Z C hm (he ha hw hl hd Z)
  have hr := hw.sum_estimate ha hk hs Z hc ((width_one site).trans hm)
  rw [hw.integral_identity hk hs Z C hm] at hr
  have hv : |(if r = 0 then -c 0 else 0) * axisError μ Z (F site) 0| ≤
      |c 0| *((π^3/24)*D^2*width site^4) := by
    rw [abs_mul]
    refine mul_le_mul ?_ (hw.origin Z (active hm)) (abs_nonneg _) (abs_nonneg _)
    split <;> simp
  exact absorb_three hh hr hv (by unfold budget; ring) rfl

end RowSum

end Kpz.ThermalPressure
