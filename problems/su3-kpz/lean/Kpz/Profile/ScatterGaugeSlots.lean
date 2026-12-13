import Kpz.Profile.ScatterGaugeSpatial

/-!
# Distinct copies of the spatial rows

Giving each copy a slightly different positive rapidity turns the
translation product into an ordinary finite list. No multiplicities
are needed in the subsequent comparison with plane scattering.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

namespace Ruler

variable (P : Ruler d m Z δ)

abbrev Slot := Σ i : Fin m, Fin (P.count i)

lemma count_pos (i : Fin m) : 0 < P.count i := by
  have hp := P.length
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from P.levels)
  by_contra! h
  have he := P.allocation i
  rw [show P.count i = 0 by omega,Nat.cast_zero,zero_mul] at he
  exact ne_of_gt (by positivity : 0 < (d+1:ℝ)*Z/m) he.symm

instance : Nonempty P.Slot := by
  let i : Fin m := ⟨0,P.levels⟩
  exact ⟨⟨i,0,P.count_pos i⟩⟩

lemma slot_sum : (∑ j : P.Slot, P.width j.1 ^ 2) = (d+1:ℝ)*Z := by
  rw [Fintype.sum_sigma]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using P.total

def labels (v : P.Slot → ℝ) (j : P.Slot) : RowLabel :=
  ⟨v j * P.width j.1,P.width j.1,P.pos j.1⟩

def word : List P.Slot := Finset.univ.toList

lemma word_nodup : P.word.Nodup := Finset.nodup_toList _

lemma band {v : P.Slot → ℝ} (hv : ∀ j, v j ∈ Icc (0:ℝ) (1/8)) (j : P.Slot) :
    Narrow (P.labels v j) δ :=
  ⟨P.upper _,P.small,mul_nonneg (hv j).1 (P.pos _).le,by
    change v j * P.width j.1 ≤ P.width j.1 / 8
    linarith only [mul_le_mul_of_nonneg_right (hv j).2 (P.pos j.1).le]⟩

def slotSample {v : P.Slot → ℝ} (hv : ∀ j, v j ∈ Icc (0:ℝ) (1/8)) :
    P.Sample P.Slot where
  label i j := ⟨v j * P.width i,P.width i,P.pos i⟩
  mult i j := if j.1 = i then 1 else 0
  count i := by
    rw [Fintype.sum_sigma,Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    simp
  width _ _ := rfl
  narrow i j := ⟨P.upper i,P.small,mul_nonneg (hv j).1 (P.pos i).le,by
    change v j * P.width i ≤ P.width i / 8
    linarith only [mul_le_mul_of_nonneg_right (hv j).2 (P.pos i).le]⟩

def height (hd : 2 ≤ d) : P.Slot → Fin (d-1) := fun _ => ⟨0,by omega⟩

theorem slot_product {v : P.Slot → ℝ} (hv : ∀ j, v j ∈ Icc (0:ℝ) (1/8))
    (hd : 2 ≤ d) {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ) (N t : ℝ) :
    multiplier J ((P.slotSample hv).marks hd N t) (P.slotSample hv).exponent =
      J.listFactor (P.height hd) (fun j => moved (P.labels v j) t) N P.word := by
  funext p
  rw [multiplier,Finset.prod_comm,JointRows.listFactor,word,Finset.prod_map_toList]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Finset.prod_eq_single j.1]
  · rw [show (P.slotSample hv).exponent j.1 j = 1 by simp [Sample.exponent,slotSample],
      zpow_one]
    rfl
  · intro i _ hi
    rw [show (P.slotSample hv).exponent i j = 0 by simp [Sample.exponent,slotSample,Ne.symm hi],
      zpow_zero]
  simp

end Ruler
end Kpz.Profile.Gauge
