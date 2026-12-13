module

public import Quench.Three.Characters.LeadSeries

/-!
# The leading term of each slice and its vacuum normalization

One chiral exponent can equal the vacuum exponent with arbitrarily
many descendants in the opposite chirality. Repeating the extraction
in that opposite variable leaves exactly the vacuum.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase

variable {z t : ℂ}

theorem rho_offset (i : Index) (m : ℕ) :
    rho i + m = rho 0 ∨ 0 < rho i + m := by
  by_cases hm : m = 0
  · subst m
    fin_cases i <;> norm_num [rho,number]
  have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  right
  fin_cases i <;> norm_num [rho,number] <;> linarith

theorem left_coeffs (ht : 0 < t.im) :
    Summable (fun a : Label => count a * turn a.chiralR t * turn a.chiralL I) := by
  refine (mode_summable (z := I) (by simp) ht).congr fun a => ?_
  unfold mode
  ring

def leftHead (t : ℂ) :=
  ∑' a : Label, headCoeff Label.chiralL (fun b => count b * turn b.chiralR t) a

def rightHead (z : ℂ) :=
  ∑' a : Label, headCoeff Label.chiralR (fun b => count b * turn b.chiralL z) a

theorem series_lead_left (ht : 0 < t.im) :
    Lead (fun z => series z t) (leftHead t) := by
  have h := lead_series (u := Label.chiralL) (c := fun a => count a * turn a.chiralR t)
    (fun _ => rho_offset _ _) (left_coeffs ht)
  exact h.congr (.of_forall fun _ => tsum_congr fun a => by unfold mode;ring)

theorem series_lead_right (hz : 0 < z.im) :
    Lead (series z) (rightHead z) := by
  exact lead_series (u := Label.chiralR) (c := fun a => count a * turn a.chiralL z)
    (fun _ => rho_offset _ _) (mode_summable hz (t := I) (by simp))

theorem lead_leftHead : Lead leftHead 1 := by
  let c := headCoeff Label.chiralL (fun a => (count a:ℂ))
  have h (t : ℂ) (a : Label) :
      headCoeff Label.chiralL (fun b => count b * turn b.chiralR t) a = c a * turn a.chiralR t := by
    simp only [c,headCoeff,ite_mul,zero_mul]
  have hs := (head_summable (u := Label.chiralL) (c := fun a => count a * turn a.chiralR I)
    (left_coeffs (t := I) (by simp))).congr (h I)
  have he : (∑' a, headCoeff Label.chiralR c a) = 1 := by
    rw [tsum_eq_single origin]
    · have h₁ : origin.chiralL = rho 0 := by simp [origin,Label.chiralL]
      have h₂ : origin.chiralR = rho 0 := by simp [origin,Label.chiralR]
      simp [headCoeff,c,h₁,h₂,count_origin]
    intro a ha
    have hn : ¬ (a.chiralL = rho 0 ∧ a.chiralR = rho 0) := fun hh =>
      ha (Label.chiral_injective (by simpa [origin,Label.chiralL] using hh.1)
        (by simpa [origin,Label.chiralR] using hh.2))
    by_cases hr : a.chiralR = rho 0
    · simp [headCoeff,c,hr,show a.chiralL ≠ rho 0 from fun h => hn ⟨h,hr⟩]
    simp [headCoeff,hr]
  rw [← he]
  exact (lead_series (u := Label.chiralR) (c := c) (fun _ => rho_offset _ _) hs).congr
    (.of_forall fun t => tsum_congr fun a => (h t a).symm)

end Quench.Potts.Three.Modular
end
