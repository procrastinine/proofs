import Kpz.ThermalCurrent.VertexQuadraticMarked

/-!
# Evaluation in an entrance Gibbs state

The cocycle normalization is the ratio of two partition functions.
A bound on the inverse cocycle makes its limiting value nonzero.
In particular, the numerator and denominator in a marked expectation
can be passed to the limit separately.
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


open Filter Topology Kpz.Rows.Finite
variable [Nonempty α] {D : ∀ n : ℕ, Joint α d n} {C : ℝ} {δ : ℕ → ℝ}

def unperturbed (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) (n : ℕ) :
    Joint α d n := 1

theorem free_localized : Localized (unperturbed α d) 1 (fun _ => 0) := by
  refine ⟨fun n => by rw [unperturbed,norm_one],fun hn hm => ?_,tendsto_const_nhds⟩
  rw [unperturbed,unperturbed,pad_one,sub_self,norm_zero]

theorem free_mass (η : Bond d) (β : ℝ) (n : ℕ) :
    mass η β (unperturbed α d) n = 1 := by
  rw [mass,tested_apply,unperturbed,← map_one (auxHom α _),contract_aux,
    freeState_normalized,one_smul,ntr_one]

theorem free_observe (η : Bond d) (β : ℝ) (M : Joint α d n) :
    observe η β (unperturbed α d) M = ntr (freeState η β n * ptrA M) := by
  rw [observe,free_mass,div_one,unperturbed,Matrix.one_mul]
  rfl

omit [Nonempty α] in
lemma perturbed_mass (η : Bond d) (β : ℝ) (E : Bool → PairM α (Fin d)) (n : ℕ) :
    mass η β (cocycle η β E false) (n+1) =
      partition (Auxiliary.free η α n + thA (endSite false n) (E false)) β /
        partition (Auxiliary.free η α n) β := by
  rw [mass,tested_apply,contract_ntr,freeState_eval,← gibbs_joint,cocycle,
    ← show Auxiliary.free η α n = siteHom α _ (η.HZ 0 (n+1)) from rfl,
    Auxiliary.normalizer]

lemma perturbed_observe (η : Bond d) (β : ℝ) (E : Bool → PairM α (Fin d))
    (M : Joint α d (n+1)) :
    observe η β (cocycle η β E false) M =
      gibbs (Auxiliary.free η α n + thA (endSite false n) (E false)) β M := by
  rw [observe,perturbed_mass,tested_apply,contract_ntr,freeState_eval,← gibbs_joint,
    ← show Auxiliary.free η α n = siteHom α _ (η.HZ 0 (n+1)) from rfl,cocycle,gibbs,gibbs,
    ← Matrix.mul_assoc,relative_mul,div_div_div_cancel_right₀ (partition_ne_zero _ _ (free_herm η))]

theorem Ends.mass_limit (h : Ends η R T V L ε a E) (β : ℝ) :
    ∃ z : ℂ, Tendsto (mass η β (cocycle η β E false)) atTop (𝓝 z) ∧ z ≠ 0 := by
  obtain ⟨z,hz⟩ := (h.localized β).mass_limit η β
  refine ⟨z,hz,fun he => ?_⟩
  have hf : 1 ≤ ‖z‖ * (2 * price η (-β) a) := by
    refine ge_of_tendsto (hz.norm.mul_const _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n =>
      let H := Auxiliary.free η α n
      let K := H + thA (endSite false n) (E false)
      have hh := partition_ne_zero H β (free_herm η)
      have hb := h.local_term n false
      have hk := partition_ne_zero K β (hb.hermitian η)
      have hd := norm_gibbs_le K (relative K H β) β (hb.hermitian η)
      rw [Auxiliary.normalizer] at hd
      rw [perturbed_mass]
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
        (hd.trans (hb.relative_inv η β)) (norm_nonneg _))
      rw [← norm_mul,div_mul_div_cancel₀ hh,div_self hk,norm_one]
  norm_num [he] at hf

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
