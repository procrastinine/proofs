module

public import Quench.Kubo.SpatialField

/-!
# Independence of the response scale from the detector direction
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

variable [NeZero n] [Nontrivial C] {g : C → ℝ}

theorem unit_localized (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hg : ∑ i, g i = 0) (hw : FK.spinVariance g = 1)
    (β t : ℝ) (j : Fin n) :
    deriv (localized β t f f n j.val) 0 = deriv (localized β t g g n j.val) 0 := by
  obtain ⟨D,h⟩ := spin_scalar (C := C) β t j
  rw [h _ _ hf,h _ _ hg,show spinDot f f = 1 from hv,show spinDot g g = 1 from hw]

theorem unit_mode (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hg : ∑ i, g i = 0) (hw : FK.spinVariance g = 1) (β p t : ℝ) :
    deriv (release β p t f n) 0 = deriv (release β p t g n) 0 := by
  rw [response_sum,response_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [unit_localized hf hv hg hw _ _ j]

end Quench.Potts.Kubo
end
