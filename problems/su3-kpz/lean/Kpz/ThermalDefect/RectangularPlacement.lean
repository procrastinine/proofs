import Kpz.Profile.ScatterHighestRange
import Kpz.ThermalState.FusionPathExistence
import Kpz.ThermalDefect.SlotMatrices

/-!
# A rectangular spin in the tensor power of the defining module

The inclusion is isometric. Its image is exactly the prescribed
joint content space and it intertwines every elementary matrix,
so no choice of a Young projection is needed as input.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker ComplexConjugate Topology

namespace Kpz.ThermalDefect.Slots

variable {d k a s b m n : ℕ}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {P : Placement k d b m}

theorem path_embedding (D : RectangleModule κ k b m) (hb : b ≤ k) :
    ∃ j : Matrix (Cfg k (b*m)) κ ℂ, jᴴ * j = 1 ∧
      (∀ v, (j * jᴴ) *ᵥ v = v ↔ OnPath v) ∧
      (∀ i r, j * D.X i r = slotSpin k (b*m) i r * j) := by
  let y := rowVector (m:=m) hb
  obtain ⟨c,hc⟩ := vector_rescale (show y ≠ 0 from rowVector_ne hb)
  have hy : c • y ∈ paths k b m := (paths k b m).smul_mem c (rowVector_path hb)
  obtain ⟨j,hj,he,hw⟩ := linear_embedding D.herm (slotSpin_herm k (b*m))
    D.bracket (slotSpin_brackets k (b*m)) D.unit hc
    D.toPrimitive.highest ((rowVector_highest hb).scale c) D.cyclic hy (paths_stable k b m)
  have hn : D.ξ ≠ 0 := by
    intro hz
    have ht := D.unit
    rw [hz,dotProduct_zero] at ht
    exact zero_ne_one ht
  let f : (Cfg k (b*m) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (row hb)
  have hf : ∀ v ∈ paths k b m, v ≠ 0 →
      (∀ i r, r < i → slotSpin k (b*m) i r *ᵥ v = 0) → f v ≠ 0 := by
    intro v hv h₀ hk
    exact OnPath.highest_nonzero hv hb h₀ (fun i r h => hk r i h)
  have hh := highest_range D.herm (slotSpin_herm k (b*m)) (slotSpin_brackets k (b*m))
    (paths_stable k b m) hj he hw hn D.toPrimitive.highest.kill f hf
  exact ⟨j,hj,hh,he⟩

theorem placement_exists (D : RectangleModule (Fin d) k b m) (hb : b ≤ k) :
    ∃ P : Placement k d b m, P.p = P.jᴴ ∧ P.IsPath ∧ P.Units D := by
  obtain ⟨j,hj,hh,he⟩ := path_embedding D hb
  exact ⟨⟨j,jᴴ,hj⟩,rfl,hh,fun i r => (he r i).symm⟩

end Kpz.ThermalDefect.Slots
