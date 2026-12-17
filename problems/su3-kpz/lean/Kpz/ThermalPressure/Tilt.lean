import Kpz.ThermalPressure.Far

/-!
# The nonlinear remainder of the centered fusion identity
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G : Family d} {p q : ℕ}

def increment (F : Family d) := priorWeight * expm F
def rate (F : Family d) := (1-priorWeight) * increment F * (1+increment F)⁻¹
def correction (F : Family d) := logp (increment F) - priorWeight * F
def mixedWeight (F : Family d) := priorWeight + rate F

lemma weight_hol (d : ℕ) : Hol (priorWeight (d:=d)) := Hol.const _

lemma unit_hol (d : ℕ) : Hol (1 : Family d) := Hol.const _

lemma weight_bounded (d : ℕ) : Remote fun (i : RowIndex d) z =>
    ‖priorWeight i z‖ ≤ 1 ∧ ‖1-priorWeight i z‖ ≤ 1 := by
  refine Remote.all fun i z => ?_
  have hp := base_mem i
  rw [priorWeight,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp.1,abs_of_pos (sub_pos.mpr hp.2)]
  exact ⟨hp.2.le,sub_le_self _ hp.1.le⟩

lemma Far.inc_size (h : Far F) : Growth 0 4 (increment F) :=
  (h.size.expm (by decide)).prior

lemma Far.inc_hol (h : Far F) : Hol (increment F) :=
  (weight_hol d).mul h.hol.expm

lemma Far.corr_size (h : Far F) : Growth 0 6 (correction F) := by
  have h₀ := (h.inc_size.log_tail (by decide)).relax (r:=0) (s:=6) (by decide) (by decide)
  have h₁ := ((h.size.exp_tail (by decide)).prior (p:=2)).relax
    (r:=0) (s:=6) (by decide) (by decide)
  unfold correction
  rw [←sub_add_sub_cancel _ (increment F),show increment F - priorWeight*F =
    priorWeight*(expm F-F) by rw [mul_sub];rfl]
  exact h₀.add h₁

lemma Far.corr_hol (h : Far F) : Hol (correction F) :=
  (h.inc_hol.logp h.inc_size (by decide)).sub ((weight_hol d).mul h.hol)

lemma Far.rate_hol (h : Far F) : Hol (rate F) := by
  refine (((unit_hol d).sub (weight_hol d)).mul h.inc_hol).mul ?_
  exact (Remote.and ((unit_hol d).add h.inc_hol) (h.inc_size.reciprocal (by decide))).mono
    fun _ _ he => he.1.inv he.2.1

lemma Far.rate_size (h : Far F) : Growth 0 4 (rate F) := by
  rw [rate,mul_comm]
  exact (h.inc_size.bounded (G:=1-priorWeight) 1 zero_le_one
    ((weight_bounded d).mono fun _ _ he => he.2)).bounded 2 (by norm_num)
    ((h.inc_size.reciprocal (by decide)).mono fun _ _ he => he.2)

lemma Far.mix_size (h : Far F) :
    Remote fun i z => ‖1-mixedWeight F i z‖ ≤ 2 := by
  refine ((weight_bounded d).and (h.rate_size.small (by decide) one_pos)).mono fun i z he => ?_
  rw [mixedWeight,Pi.add_apply,Pi.add_apply,←sub_sub]
  exact (norm_sub_le ..).trans (by linarith [he.1.2,he.2])

lemma Far.rate_linear (h : Far F) (g : Far G) : Growth 0 6 (rate F * G) :=
  (h.rate_size.mul g.size).relax (by decide) (by decide)

lemma Far.rate_square (h : Far F) (g : Far G) :
    Growth 0 6 (mixedWeight F * (1-mixedWeight F) * G^2) := by
  have hg := g.size.power 2
  have ht : Growth 0 6 (priorWeight * G^2) :=
    (hg.prior (p:=2)).relax (by decide) (by decide)
  have hv : Growth 0 6 (rate F * G^2) :=
    (h.rate_size.mul hg).relax (by decide) (by decide)
  rw [mul_comm (mixedWeight F),mul_assoc]
  apply Growth.bounded _ 2 (by norm_num) h.mix_size
  rw [mixedWeight,add_mul]
  exact ht.add hv

end Kpz.ThermalPressure
