import Kpz.Profile.WaveSegmentEnergy

/-!
# Quadratic loss and conditional averages
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square.Resampling

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]


variable {g : X × Y → ℂ}

lemma loss_limit (h : MemLp g 2 (μ.prod ν)) {b : Y → ℂ} (hb : MemLp b 2 ν) :
    energy (μ.prod ν) (fun p => g p - b p.2) =
      loss μ ν g + energy ν (fun y => mean μ g y - b y) := by
  have hh := (mean_le h).1
  have hd : MemLp (fun p => g p - b p.2) 2 (μ.prod ν) :=
    h.sub (hb.comp_measurePreserving measurePreserving_snd)
  have hf : MemLp (fun y => mean μ g y - b y) 2 ν := hh.sub hb
  unfold energy loss
  unfold energy
  rw [integral_prod_symm _ (energy_integrable hd),
    integral_prod_symm _ (energy_integrable h),
    ← integral_sub' (energy_integrable h).integral_prod_right (energy_integrable hh),
    ← integral_add' ((energy_integrable h).integral_prod_right.sub (energy_integrable hh))
      (energy_integrable hf)]
  apply integral_congr_ae
  filter_upwards [slices h] with y hy
  change energy μ (fun x => g (x,y) - b y) =
    energy μ (fun x => g (x,y)) - ‖mean μ g y‖^2 + ‖mean μ g y - b y‖^2
  rw [energy_sub hy,norm_sub_sq_real,real_inner_comm]
  unfold mean
  ring

lemma loss_le (h : MemLp g 2 (μ.prod ν)) {b : Y → ℂ} (hb : MemLp b 2 ν) :
    loss μ ν g ≤ energy (μ.prod ν) (fun p => g p - b p.2) := by
  rw [loss_limit h hb]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

lemma loss_eq (h : MemLp g 2 (μ.prod ν)) :
    loss μ ν g = energy (μ.prod ν) (fun p => g p - mean μ g p.2) := by
  rw [loss_limit h (mean_le h).1]
  simp [energy]

lemma loss_pull (h : MemLp g 2 (μ.prod ν)) {F : Z → Y} (hp : MeasurePreserving F ρ ν) :
    loss μ ρ (fun p => g (p.1,F p.2)) = loss μ ν g := by
  have ht := (MeasurePreserving.id μ).prod hp
  exact congrArg₂ (· - ·) (energy_pull h ht) (energy_pull (mean_le h).1 hp)

lemma loss_resample (h : MemLp g 2 (μ.prod ν)) :
    loss μ ν g ≤ energy (μ.prod (μ.prod ν))
      (fun p => g (p.1,p.2.2) - g p.2) := by
  have hp := measurePreserving_snd (μ:=μ) (ν:=ν)
  rw [← loss_pull h hp]
  exact loss_le (h.comp_measurePreserving ((MeasurePreserving.id μ).prod hp)) h

end Kpz.Profile.UniformColour.Certificate.Square.Resampling
