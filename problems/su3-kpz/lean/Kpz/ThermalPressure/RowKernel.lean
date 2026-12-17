import Kpz.ThermalPressure.RowMask

/-!
# An integrable majorant for each charge and each nonlinear remainder
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}

variable {D T L B : ℝ}

def density (A : ℝ) (J : ℂ) (r : ℕ) (i : RowIndex d) (x : ℝ) :=
  price A J i * width i / (width i + |x|)^(2+r)

lemma density_nonneg (hA : 0 ≤ A) (J : ℂ) (r : ℕ) (i : RowIndex d) (x : ℝ) :
    0 ≤ density A J r i x := by
  have hw := width_pos i
  have hp := price_nonneg hA J i
  unfold density
  positivity

lemma density_integral (hA : 0 ≤ A) (J : ℂ) (r : ℕ) (i : RowIndex d) :
    Integrable (density A J r i) ∧
    (∫ x : ℝ, density A J r i x) ≤ π * price A J i / width i ^ r := by
  have hw := width_pos i
  have hp := price_nonneg hA J i
  obtain ⟨ha,hb⟩ := cauchy_kernel hw
  have hf := ha.const_mul (price A J i * width i / width i ^ r)
  have he (x : ℝ) : density A J r i x ≤
      price A J i * width i / width i ^ r * (1 / (width i+|x|)^2) := by
    rw [density,pow_add,div_mul_div_comm,mul_one,mul_comm (width i ^ r)]
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg x)
  have hd : Integrable (density A J r i) := by
    have ht : Continuous (density A J r i) := by unfold density; fun_prop (disch := intros; positivity)
    refine hf.mono' ht.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg hA J r i x)]
    exact he x
  refine ⟨hd,(integral_mono hd hf he).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp)

def loss (T L : ℝ) := 8 * ((log L+2)/2+1) * (-log (1-T))

lemma loss_nonneg (ht : 1/2 ≤ T) (hu : T < 1) (hl : 1 ≤ L) : 0 ≤ loss T L := by
  have h₁ := log_nonneg hl
  have h₂ := neg_nonneg.mpr (log_nonpos (by linarith : 0 ≤ 1-T) (by linarith))
  unfold loss
  positivity

lemma loss_bound (ht : 1/2 ≤ T) (hu : T < 1)
    (he : (2/L)*B ≤ D^2) {U : ℝ} (hU : 1 ≤ U) :
    chordLoss T L B ((D*U)^2) ≤ loss T L * (D*U)^2 := by
  have ha := neg_nonneg.mpr (log_nonpos (by linarith : 0 ≤ 1-T) (by linarith))
  have hv : (2/L)*B ≤ (D*U)^2 :=
    he.trans ((le_mul_of_one_le_right (sq_nonneg D) (one_le_pow₀ hU (n:=2))).trans_eq
      (mul_pow D U 2).symm)
  unfold chordLoss loss
  linear_combination 8 * (-log (1-T)) * hv

lemma Shape.chord (hw : Shape P W r J A) (ht : 1/2 ≤ T) (hu : T < 1) (hl : 1 ≤ L)
    (hb : 1 ≤ B) (he : (2/L)*B ≤ D^2) (i : RowIndex d) (x : ℝ) :
    ‖|g W r i x| * chordLoss T L B ((D*(width i+|x|))^2)‖ ≤
      loss T L * D^2 * density A J r i x := by
  have hv : 1 ≤ width i + |x| := (width_one i).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hp := price_nonneg hw.nonneg J i
  have hs := width_pos i
  have hh : 0 ≤ chordLoss T L B ((D*(width i+|x|))^2) := by
    have ha := neg_nonneg.mpr (log_nonpos (by linarith : 0 ≤ 1-T) (by linarith))
    have hh := log_nonneg hl
    unfold chordLoss
    positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) hh)]
  exact (mul_le_mul (hw.main i x) (loss_bound ht hu he hv) hh
    (by positivity)).trans_eq (by unfold density; rw [pow_add,pow_add]; field_simp)

lemma Shape.chord_integral (hw : Shape P W r J A) (hs : SmoothAxis W)
    (ht : 1/2 ≤ T) (hu : T < 1) (hl : 1 ≤ L)
    (hb : 1 ≤ B) (he : (2/L)*B ≤ D^2) (i : RowIndex d) :
    let f := fun x => |g W r i x| * chordLoss T L B ((D*(width i+|x|))^2)
    Integrable f ∧ (∫ x, f x) ≤ loss T L * D^2 * (π * price A J i / width i ^ r) := by
  intro f
  have hg : Continuous (g W r i) := ((hs.jet r).smul _).real_continuous _
  have hf : Continuous f := by unfold f chordLoss; fun_prop
  obtain ⟨hc,hc'⟩ := density_integral hw.nonneg J r i
  have hi := hc.const_mul (loss T L * D^2)
  have hd : ∀ x, ‖f x‖ ≤ loss T L * D^2 * density A J r i x := hw.chord ht hu hl hb he i
  have ha := hi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hd)
  refine ⟨ha,(integral_mono ha hi fun x => (le_norm_self _).trans (hd x)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc' (mul_nonneg (loss_nonneg ht hu hl) (sq_nonneg D))

open ThermalHierarchy PhaseEnergy

variable {site : RowIndex d} {c : Flows}

/-- Each row contributes one aperture error and one explicit summable kernel. -/
theorem row_charge (hk : KernelIdentity site P W c r) (hw : WeightLaw P W r J)
    {Ω : Type*} [MeasurableSpace Ω] :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {μ : Measure Ω} [IsFiniteMeasure μ], ∀ ⦃A : ℝ⦄, Shape P W r J A →
    ∀ {F : RowIndex d → Ω → ℂ → ℂ} {M R D T B L : ℝ},
      Window μ F M R D T B → 1 ≤ L → (2/L)*B ≤ D^2 →
      ∀ (Z : Jet.Test Ω) (i : RowIndex d), i ∈ rowSupport d M →
      |(∫ x, g W r i x * paired μ Z (F i) T x) -
        (∫ x, regularDrift P W r i x * realLift μ Z (F i) x) -
        (if i = site then ∫ w, Z.z w * frequency (F i) c r w ∂μ else 0)| ≤
          E*(1-T)*momentCost μ T B + loss T L * D^2 * (π * price A J i / width i ^ r) := by
  obtain ⟨E,hE,he⟩ := hk.charge (Ω:=Ω) hw
  refine ⟨E,hE,?_⟩
  intro μ _ A hs F M R D T B L H hl hd Z i hi
  have hf := H.energy i hi
  have ht := H.aperture
  obtain ⟨hc,hc'⟩ := hs.chord_integral hw.smooth ht hf.closed hl hf.large hd i
  exact (he ht hl hf (H.regular i).lift Z _ (H.chord_all hi) i hc).trans
    (add_le_add le_rfl hc')

end RowSum

end Kpz.ThermalPressure
