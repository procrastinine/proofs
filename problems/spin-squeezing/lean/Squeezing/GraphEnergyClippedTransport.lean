module

public import Squeezing.GraphEnergyClippedEnergy
public import Squeezing.GraphEnergyClippedFlat

@[expose] public section

/-!
# A bound determined by the conserved quantities

On the symmetric subspace the nonzero intensities agree for all
coupling profiles. A state with the same energy and mean square charge
inherits both a small exchange cost and a small change in spectral mass.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)


theorem zero_cost (q : Fin N ≃ Γ) (hs : Exchange.Symmetric v) :
    Radius.singletCost (p.matrix q) v = 0 := by
  have hu (i j : Fin N) : permute (Equiv.swap i j) v = v :=
    PiLp.ext fun x => hs _ x
  simp [Radius.singletCost,Radius.separation_norm,hu]

theorem symmetric_flat (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) (hs : Exchange.Symmetric v) :
    ∀ k : Mode Γ, k ≠ 0 →
      structureFactor q v k = p.average (structureFactor q v) := by
  have he := p.full.estimate q hv
  rw [p.full.zero_cost q hs] at he
  have hh := p.full.flat he p.full_rate
  rw [p.flat_average hh]
  exact hh

theorem symmetric_mass (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) (hs : Exchange.Symmetric v) :
    (volume Γ-1)*p.average (structureFactor q v) = volume Γ/4-structureFactor q v 0 :=
  flat_mass (structure_valid q hv) (p.symmetric_flat q hv hs)

theorem transport (q : Fin N ≃ Γ) {u : Space N} (hu : ‖u‖ = 1)
    (hs : Exchange.Symmetric u) (hv : ‖v‖ = 1) (hg : 0 < g)
    (hQ : ‖jz N v‖ = ‖jz N u‖)
    (hH : expval (Radius.H (p.matrix q) (1-g)) v = expval (Radius.H (p.matrix q) (1-g)) u) :
    Radius.singletCost (p.matrix q) v ≤ 410*g^2*p.trace g ∧
      ∑ k, |structureFactor q v k - structureFactor q u k| ≤ 425*g*p.trace g := by
  have h0 : structureFactor q v 0 = structureFactor q u 0 := by
    rw [zero_mode,zero_mode,hQ]
  have hb := p.symmetric_mass q hu hs
  rw [←h0] at hb
  have he : Radius.singletCost (p.matrix q) v =
      g * (volume Γ * (p.average (structureFactor q v)-p.average (structureFactor q u))) := by
    have ha := p.energy_identity q hv g
    rw [hH,p.energy_identity q hu g,p.zero_cost q hs] at ha
    linarith only [ha]
  have ht := p.conserved (p.estimate q hv) hb hg he
  refine ⟨ht.1,le_trans (le_of_eq ?_) ht.2⟩
  rw [←sum_erase_add _ _ (mem_univ (0:Mode Γ)),h0,sub_self,abs_zero,add_zero]
  exact sum_congr rfl fun k hk => by rw [p.symmetric_flat q hu hs k (mem_erase.mp hk).1]

theorem energy_form (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) (hg : 0 < g) :
    Radius.singletCost (p.matrix q) v +
      g*(expval (component Z (p.matrix q)) v - (‖jz N v‖^2-N/4)/(N-1:ℝ)) ≥
      Radius.singletCost (p.matrix q) v / 2 - 205*g^2*p.trace g := by
  let b := (volume Γ/4 - structureFactor q v 0)/(volume Γ-1)
  have hn : 0 < volume Γ-1 := by linarith only [p.two_le]
  have hb : (volume Γ-1)*b = volume Γ/4-structureFactor q v 0 :=
    mul_div_cancel₀ _ hn.ne'
  refine (p.coercive (p.estimate q hv) hb hg).trans_eq ?_
  rw [p.axial_energy q hv,←volume_eq q]
  unfold b
  rw [zero_mode]
  have h := vol_pos Γ
  field_simp
  ring

end Walk


end Squeezing.GraphEnergy.Clipped
