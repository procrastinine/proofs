module

public import Quench.Kubo.Brillouin
public import Quench.Response.LatticeCells

/-!
# Turning the centred discrete transform into a Lebesgue integral
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} {p : ℝ} {k : ℤ}

open MeasureTheory

variable {Q ε : ℝ} {F : ℤ → ℝ}

def cells (n : ℕ) (Q : ℝ) (F : ℤ → ℝ) (κ : ℝ) :=
  if Spatial.included n (site Q κ) then F (site Q κ) else 0

theorem cells_eq (hQ : 0 < Q) (F : ℤ → ℝ) (n : ℕ) :
    cells n Q F =
    ∑ j ∈ univ.image (signedIndex (n := n)),
      (Set.Ico ((j:ℝ)/Q) ((j+1)/Q)).indicator (fun _ : ℝ => F j) := by
  ext κ
  simp only [Finset.sum_apply,Set.indicator,← site_eq hQ]
  rw [sum_ite_eq]
  by_cases h : Spatial.included n (site Q κ)
  · rw [cells,ite_eq_left h,ite_eq_left (signedIndex_mem h)]
  · have hh : site Q κ ∉ univ.image (signedIndex (n := n)) := by
      intro hm
      obtain ⟨j,_,hj⟩ := mem_image.mp hm
      exact h (hj ▸ signedIndex_included j)
    rw [cells,ite_eq_right h,ite_eq_right hh]

theorem cells_integrable (hQ : 0 < Q) (F : ℤ → ℝ) (n : ℕ) :
    Integrable (cells n Q F) := by
  rw [cells_eq hQ]
  refine integrable_finsetSum' _ fun j _ => ?_
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

theorem cells_integral (hQ : 0 < Q) (F : ℤ → ℝ) (n : ℕ) :
    ∫ κ, cells n Q F κ = Q⁻¹ * ∑ j : Fin n, F (signedIndex j) := by
  let G : ℤ → ℝ := fun k => if Spatial.included n k then F k else 0
  change ∫ κ, G (site Q κ) = _
  rw [integral_sites (F := G) hQ (cells_integrable hQ F n),
    sum_signedIndex (n := n) (fun _ h => ite_eq_right h)]
  simp only [RCLike.ofReal_real_eq_id,id_eq,signedIndex_included,ite_true]

theorem cells_tail (hQ : 1 ≤ Q) (F : ℤ → ℝ) (n : ℕ) (R : ℝ) :
    (∫ κ in (Set.Icc (-(R+1)) (R+1))ᶜ, |cells n Q F κ|) ≤
      Q⁻¹ * ∑ j : Fin n, if R ≤ |(signedIndex j:ℝ)/Q| then |F (signedIndex j)| else 0 := by
  let H (k : ℤ) := if R ≤ |(k:ℝ)/Q| then |F k| else 0
  have hq : 0 < Q := by linarith
  rw [← cells_integral hq H n,← integral_indicator measurableSet_Icc.compl]
  refine integral_mono (((cells_integrable hq F n).abs).indicator measurableSet_Icc.compl)
    (cells_integrable hq H n) fun κ => ?_
  have h₀ : 0 ≤ cells n Q H κ := by
    unfold cells H
    split_ifs <;> positivity
  rw [Set.indicator]
  split
  · rename_i hk
    have hr : R+1 < |κ| := lt_of_not_ge fun h => hk (abs_le.mp h)
    have hs : R ≤ |(site Q κ:ℝ)/Q| := by
      change R ≤ |sitePoint Q κ|
      linarith [abs_le_sitePoint hq κ,inv_le_one_of_one_le₀ hQ]
    unfold cells H
    rw [ite_eq_left hs]
    split <;> simp
  · exact h₀

end Quench.Potts.Kubo
end
