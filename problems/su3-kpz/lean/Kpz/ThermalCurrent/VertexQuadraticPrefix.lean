import Kpz.ThermalCurrent.VertexQuadraticDensity

/-!
# Stability of the entrance perturbation under extension to the right

Truncating the interaction around site zero to the first n bonds
gives precisely the perturbation on the shorter chain, with identity
on all additional spins. The norm error is geometric in n.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {V : Fin N → One d}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}

open Kpz.Experiment

private def embed (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) [NeZero d]
    (h : n ≤ m) : Joint α d n →ₐ[ℂ] Joint α d m :=
  AlgHom.ofLinearMap (pad m 0) pad_one (fun A B => pad_mul A B (by omega))

private theorem transport (h : n ≤ m) (H : Joint α d n) (t : ℝ) :
    pad m 0 (ThermalState.weight H t) = ThermalState.weight (pad m 0 H) t := by
  have hc : Continuous (embed α d h) := (embed α d h).toLinearMap.continuous_of_finiteDimensional
  have he := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (embed α d h) hc
    (t • -H) ((NormedSpace.expSeries_radius_eq_top ℂ (Joint α d n)).symm ▸ edist_lt_top _ _)
  rw [← Complex.coe_smul,map_smul,map_neg,Complex.coe_smul] at he
  exact he

private theorem endpoint (h : n ≤ m) (X : PairM α (Fin d)) :
    pad (m+1) 0 (thA (endSite false n) X) = thA (endSite false m) X := by
  have he {l : ℕ} (i : Fin l) (a b : α) : block a b (thA i X) = loc i (block a b X) := rfl
  refine ext_blocks fun a b => ?_
  rw [block_pad,he,he,padL_loc (by omega) 0 _ (endSite false m) (by simp [endSite])]

private theorem energy (η : Bond d) (h : n ≤ m) :
    pad (m+1) 0 (free η α n) = patch η (endSite false m) 0 n := by
  rw [free,pad_site,pad_energy η (by omega),patch,add_zero,nearH]
  congr 2
  ext j
  simp only [untilSite,fromSite,mem_filter,mem_univ,true_and,mem_ballBonds]
  simp [endSite]

theorem front_ratio (η : Bond d) (β : ℝ) (E : Bool → PairM α (Fin d)) (h : n ≤ m) :
    pad (m+1) 0 (cocycle η β E false (n+1)) =
      ratio η (endSite false m) 0 (thA (endSite false m) (E false)) (-β) n := by
  rw [cocycle,relative,pad_mul _ _ (by omega),transport (by omega),transport (by omega),
    map_add,energy η h,endpoint h,ratio,neg_neg,patch,patch,add_zero]

namespace Ends
variable (h : Ends η R T V L ε a E)
include h

theorem local_term (n : ℕ) (t : Bool) :
    Perturbation (endSite t n) (thA (endSite t n) (E t)) a :=
  ⟨on_site _ _,by rw [← thA_conjTranspose,h.herm],(lift_at _ (h.bound t)).norm⟩

theorem approximation [Nonempty α] (β : ℝ) (h₁ : 1 ≤ n) (h₂ : n ≤ m) :
    ‖cocycle η β E false m - pad m 0 (cocycle η β E false n)‖ ≤
      price η (-β) a * (1/2)^(n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      rw [front_ratio η β E (Nat.le_of_succ_le_succ h₂)]
      exact (h.local_term m false).relative_tail η β (by omega)

end Ends
end Endpoint
end Quadratic
end Kpz.ThermalCurrent
