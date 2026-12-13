import Kpz.Profile.LimitSpectrum
import Kpz.Profile.ScatterSampling

/-!
# Spectral action of signed samples

A signed sample selects two lists of physical rows. Reversing the
orientation of the negative marks conjugates their eigenvalues.
Each tracial list therefore acts by the corresponding product of
spectral multipliers.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory

namespace Kpz.Profile.Cut

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Scatter
variable {X : Type*} [MeasurableSpace X] {D : ChargeSpectrum q κ}
  {F : ℝ × Ω → X → ℂ} {A P : Set X} {s : Sample X}

omit [MeasurableSpace X] [MeasurableSpace Ω] in
lemma positive_product (A P : Set X) (F : ℝ × Ω → X → ℂ) (p : ℝ × Ω)
    (h : ∀ i : Fin s.1, s.2 i.val ∉ A → F p (s.2 i.val) = 1) :
    (List.map (fun i => F p (s.2 i.val)) (positiveList A P s)).prod =
      leftProduct P F s p := by
  classical
  rw [positiveList,leftProduct,sampleProduct,← Fin.prod_univ_eq_prod_range,
    ← List.toFinset_finRange s.1,List.prod_toFinset _ (List.nodup_finRange s.1)]
  have hm := List.prod_map_ite (fun i : Fin s.1 => s.2 i.val ∈ A ∩ P)
    (fun i => F p (s.2 i.val)) (fun _ => (1:ℂ)) (List.finRange s.1)
  have he (i : Fin s.1) :
      maskRows P F p (s.2 i.val) =
        if s.2 i.val ∈ A ∩ P then F p (s.2 i.val) else 1 := by
    by_cases ha : s.2 i.val ∈ A
    · simp [maskRows,ha]
    simp [maskRows,ha,h i ha]
  unfold selection
  simpa [he] using hm.symm

omit [MeasurableSpace X] [MeasurableSpace Ω] in
lemma negative_product (A P : Set X) (F : ℝ × Ω → X → ℂ) (p : ℝ × Ω)
    (h : ∀ i : Fin s.1, s.2 i.val ∉ A → F p (s.2 i.val) = 1) :
    (List.map (fun i => conj (F p (s.2 i.val))) (negativeList A P s)).prod =
      rightProduct P F s p := by
  change _ = conj (leftProduct Pᶜ F s p)
  rw [← positive_product _ _ F p h,map_list_prod,List.map_map]
  rfl

variable {R : Fin s.1 → Hs d →L[ℂ] Hs d}

omit [MeasurableSpace X] in
lemma positive_diagonal
    (h : ∀ᵐ p ∂brillouin ⊗ₘ κ, ∀ i : Fin s.1, s.2 i.val ∉ A → F p (s.2 i.val) = 1)
    (hu : ∀ i : Fin s.1, s.2 i.val ∈ A → s.2 i.val ∈ P →
      Diagonal D (R i) (fun p => F p (s.2 i.val))) :
    Diagonal D (applyRows R (positiveList A P s)) (leftProduct P F s) := by
  refine Diagonal.congr
    (Diagonal.list (f := fun i p => F p (s.2 i.val)) ?_) ?_
  · exact fun i hi => hu i (mem_positiveList.mp hi).1 (mem_positiveList.mp hi).2
  filter_upwards [h] with p hp
  exact positive_product A P F p hp

omit [MeasurableSpace X] in
lemma negative_diagonal
    (h : ∀ᵐ p ∂brillouin ⊗ₘ κ, ∀ i : Fin s.1, s.2 i.val ∉ A → F p (s.2 i.val) = 1)
    (hu : ∀ i : Fin s.1, s.2 i.val ∈ A → s.2 i.val ∉ P →
      Diagonal D (R i) (fun p => conj (F p (s.2 i.val)))) :
    Diagonal D (applyRows R (negativeList A P s)) (rightProduct P F s) := by
  refine Diagonal.congr
    (Diagonal.list (f := fun i p => conj (F p (s.2 i.val))) ?_) ?_
  · exact fun i hi => hu i (mem_negativeList.mp hi).1 (mem_negativeList.mp hi).2
  filter_upwards [h] with p hp
  exact negative_product A P F p hp

end Kpz.Profile.Cut
