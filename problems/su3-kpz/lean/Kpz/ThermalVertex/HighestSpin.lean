import Kpz.Yangian.PeakScalar
import Kpz.ThermalVertex.SpinSymmetry

/-!
# A single spin copy from the local test

Pairing the highest-root line against a general covariant map
determines the spin copy from the two-site equation. No restriction
on the other multiplicities in the tensor square is necessary.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

open Kpz.Yangian

namespace Kpz

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K}
    {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ} {f : K → ℕ} {v : One d}

theorem ThermalCurrent.Covariant.on_lie {T : Module.End ℂ (One d)}
    (ht : ThermalCurrent.Covariant V T) (A : One d) (ha : A ∈ lieImage V)
    (B : One d) : T (adM A B) = adM A (T B) := by
  obtain ⟨u,rfl⟩ := ha
  simp only [V.lc_apply, ad_sum_left, ad_smul_left, map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (fun X : One d => u b • X) (LinearMap.congr_fun (ht b) B)

namespace ThermalVertex

theorem singleSpin_of_support (hV : V.cT ≠ 0) (H : D.HighestWeight f v)
    (k : K) (hk : 0 < f k) (hu : ∀ j, 0 < f j → j = k) :
    SingleSpin V := by
  intro T ht
  obtain ⟨z, hz⟩ := H.scalar hV k hk hu (T := T) (fun A ha B _ => ht.on_lie A ha B)
  exact ⟨z, fun w => hz _ (act_mem V w)⟩

theorem singleSpin_of_test [Nonempty J] {h : Two d} {σ : ℝ} {y : Fin N → ℝ}
    (ht : Test V h σ (V.act y)) (hi : Invariant V h) (hh : hᴴ = h) (hV : 0 < V.cT)
    (hy : y ≠ 0) (hσ : σ ≠ 0) (hx : R.HighestColumn ν x)
    (hr : ∀ j, R.E j ≠ 0) (hp : ∃ u, ∀ j, 0 < R.values u j) :
    SingleSpin V := by
  have hc := R.commuting_root_operators hi hh hV.ne' hy hσ ht
  intro T ht'
  obtain ⟨z,hz⟩ := hx.scalar_of_commuting hV.ne' hr hp hc
    (T:=T) (fun A ha B _ => ht'.on_lie A ha B)
  exact ⟨z, fun w => hz _ (act_mem V w)⟩

end ThermalVertex

end Kpz
