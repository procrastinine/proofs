import Kpz.ThermalPressure.WidthBounds

/-!
# The full leading coefficient for a finite hierarchy direction
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy

variable {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

lemma green_source (h : SourceModel site atoms edge) (c : Flows) :
    WidthBounds 5 (rationalSource (siteSource site atoms edge) c -
      (ratio d (site.1.val+1) (site.2+1) * c 0) • greenFamily) := by
  let F := siteSource site atoms edge
  let ρ := ratio d (site.1.val+1) (site.2+1)
  let M := fun j => ((c j:ℂ)*(-1)^j) • species F j
  have ht : WidthBounds 5 (∑ j ∈ c.support.erase 0, M j) := by
    refine WidthBounds.sum _ _ fun j hj => WidthBounds.smul ?_ _
    have hs : WidthBounds (4+j) (species F j) := WidthBounds.from_tail fun a => h.decay a j
    exact hs.relax (by have := (Finset.mem_erase.mp hj).1;omega)
  by_cases hn : 0 ∈ c.support
  · have h₀ : WidthBounds 5 (F - ρ • greenFamily) := by
      apply WidthBounds.from_tail
      intro a
      refine (h.asymptotic 0 a).congr (Large.of_forall fun n z => ?_)
      rw [iteratedDeriv_zero]
      rfl
    change WidthBounds 5 ((∑ j ∈ c.support, M j) - (ρ * c 0) • greenFamily)
    rw [← Finset.sum_erase_add _ _ hn,add_sub_assoc]
    refine ht.add ?_
    have he : M 0 = (c 0:ℂ) • F := by
      have e : species F 0 = F := by funext i;simp [species]
      simp [M,e]
    rw [he,mul_comm, mul_smul,←smul_sub]
    exact h₀.smul _
  · rw [Finset.erase_eq_of_notMem hn] at ht
    rw [Finsupp.notMem_support_iff.mp hn,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero]
    exact ht

variable {F M : Family d} {J μ : ℂ}

lemma charge_balance (h : WidthBounds 5 (F - J • leading))
    (g : WidthBounds 5 (M - μ • greenFamily)) :
    WidthBounds 5 (charge F M - (μ-2/d*J) • greenFamily) := by
  have h₀ : WidthBounds 5 (harmonic (d:=d) - leading) := WidthBounds.from_tail principal_tail
  have h₁ : WidthBounds 5 (F-J • harmonic) := by
    rw [show F-J • harmonic = F-J • leading - J • (harmonic - leading) by
      rw [smul_sub]; abel]
    exact h.sub (h₀.smul _)
  have h₂ : WidthBounds 5 (ver (harmonic (d:=d)) - hor harmonic -
      (-2/(d:ℂ)) • greenFamily) := WidthBounds.from_tail harmonic_remainder
  convert (h₁.charge g).add (h₂.smul J) using 1
  funext i z
  simp only [charge,ver,hor,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring


end Kpz.ThermalPressure
