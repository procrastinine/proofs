module

public import Quench.Rapidities.Critical
public import Quench.Bethe.Least
public import Quench.Potts.Rectangles.FirstEnergy

/-!
# The four-colour constants from the two half-filled arrow chains
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

namespace Four

open Potts FK.Network.Fourier
open scoped Classical

/-- Both endpoints are measured on the doubled arrow chain. The factor of
two converts its dimensionless transfer value to the Potts Hamiltonian. -/
def Endpoints (α : ℕ → ℝ → ℝ) :=
  ∀ᶠ n in atTop, ∀ [NeZero n],
    IsLeast (realLevels (arrowChain n 0)) (2*n-2*α n 0) ∧
    IsLeast (realLevels (arrowChain n 1)) (2*n-2*α n (1/2))

theorem ring_least (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) :
    IsLeast (realLevels (H (C := C) (finRotate n))) (ringVacuum C n).energy := by
  let Ω := ringVacuum C n
  refine ⟨⟨Ω.line.v,Ω.line.ne,?_⟩,?_⟩
  · simpa only [Ω.line_energy] using Ω.line.H_action
  rintro e ⟨ψ,hψ,hh⟩
  obtain ⟨S⟩ := row_spectrum C n
  obtain ⟨i,hi⟩ := S.energy_index hψ hh
  exact ((S.line i).above_ground Ω).trans_eq hi

theorem Endpoints.energy {α : ℕ → ℝ → ℝ} (he : Endpoints α) :
    ∀ᶠ n in atTop, (ringVacuum Colour n).energy = 2*n-2*α n 0 ∧
      ringFirst Colour n = 2*n-2*α n (1/2) := by
  filter_upwards [he,eventually_gt_atTop 0] with n he hn
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,b,ha,hb,ha',hb'⟩ := arrow_levels n
  have h₀ := (ring_least Colour n).unique ha
  refine ⟨h₀.trans (ha'.unique he.1),?_⟩
  rw [ringFirst,h₀]
  exact hb.csInf_eq.trans (hb'.unique he.2)

/-- Once the filled branch is identified with the two arrow ground states,
the four-colour ground and first-excited energies have the following limits. -/
theorem constants {α : ℕ → ℝ → ℝ} (g : CriticalKernel ξ K R (1/2))
    (hb : Branch ξ K R 1 α) (he : Endpoints α)
    (hi : (∫ x, ξ x * density x) = log 2/π) :
    bulkEnergy Colour = 2-8*log 2 ∧
    Tendsto (fun n : ℕ => n*((n:ℝ)*(2-8*log 2) - (ringVacuum Colour n).energy))
      atTop (𝓝 (π^2/6)) ∧
    Tendsto (fun n : ℕ => n*(ringFirst Colour n - (ringVacuum Colour n).energy))
      atTop (𝓝 (π^2/4)) := by
  have h₀ : |(0:ℝ)| ≤ 1/2 := by norm_num
  have h₁ : |(1/2:ℝ)| ≤ 1/2 := by norm_num
  have hB : bulk ξ 2 1 = 2-8*log 2 := by
    unfold bulk
    rw [hi]
    field_simp
    ring
  have hA : 2*velocity 2 1*twistTerm (1/2) 0 = π^2/6 := by
    unfold velocity twistTerm;ring
  have hG : 2*velocity 2 1*(twistTerm (1/2) 0 - twistTerm (1/2) (1/2)) = π^2/4 := by
    unfold velocity twistTerm;ring
  refine ⟨?_,?_,?_⟩
  · rw [← hB]
    refine tendsto_nhds_unique (Vacuum.energy_limit (ringVacuum Colour))
      ((hb.bulk_limit g 2 (C := fun _ => 0) (.of_forall fun _ => h₀)).congr' ?_)
    filter_upwards [he.energy] with n hn
    rw [hn.1]
  · rw [← hA,← hB]
    refine (hb.fixed g 2 h₀).congr' ?_
    filter_upwards [he.energy] with n hn
    rw [hn.1,shift]
  · rw [← hG]
    refine (hb.gap g 2 h₀ h₁).congr' ?_
    filter_upwards [he.energy] with n hn
    rw [hn.1,hn.2];ring

end Four

end Quench.Bethe
end
