import Kpz.ThermalCurrent.VertexQuadraticMixing
import Kpz.ThermalCurrent.VertexQuadraticTest
import Kpz.ThermalState.MarkFree
import Kpz.ThermalState.BlockOutput

/-!
# Local entrance weights

An operator at the entrance may couple the register to the physical
chain. It suffices that truncations to the first k sites approximate
this operator uniformly in every longer volume. This condition gives
the thermodynamic limit of the normalization without any assumption
on the spin representation.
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

/-- Locality of a family of entrance weights, with no restriction on
the rate of approximation. -/
structure Localized (D : ∀ n : ℕ, Joint α d n) (C : ℝ) (δ : ℕ → ℝ) : Prop where
  bound : ∀ n, ‖D n‖ ≤ C
  tail : ∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ‖D n - pad n 0 (D k)‖ ≤ δ k
  limit : Tendsto δ atTop (𝓝 0)

theorem Ends.localized (H : Ends η R T V L ε a E) (β : ℝ) :
    Localized (cocycle η β E false) (1+2*price η (-β) a)
      (fun k => price η (-β) a * (1/2)^(k-1)) := by
  have hp := price_pos η (-β) a
  refine ⟨?_,H.approximation β,?_⟩
  · rintro (_|n)
    · rw [cocycle,norm_one]; linarith
    exact ((H.local_term n false).relative_norm η β).trans (le_add_of_nonneg_left zero_le_one)
  · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).comp
      (tendsto_sub_atTop_nat 1)
    simpa only [mul_zero,Function.comp_def] using ht.const_mul (price η (-β) a)

def tested (M : Joint α d n) : Obs d n →ₗ[ℂ] ℂ where
  toFun A := ntr (A * ptrA M)
  map_add' _ _ := by rw [Matrix.add_mul,ntr_add]
  map_smul' x A := by rw [RingHom.id_apply,smul_eq_mul,Matrix.smul_mul,ntr_smul]

omit [NeZero d] [Nonempty α] in
lemma tested_apply (M : Joint α d n) (A : Obs d n) :
    tested M A = ntr (contract A M) := by rw [contract_ntr]; rfl

omit [NeZero d] in
lemma tested_bound {P : Obs d n} (hp : 0 ≤ P) (hn : ntr P = 1) (M : Joint α d n) :
    ‖tested M P‖ ≤ ‖M‖ := by
  rw [tested_apply]
  exact (trace_bound _).trans (contract_norm hp hn M)

omit [NeZero d] in
lemma tested_dist {P : Obs d n} (hp : 0 ≤ P) (hn : ntr P = 1) (M N : Joint α d n) :
    dist (tested M P) (tested N P) ≤ ‖M - N‖ := by
  rw [dist_eq_norm,tested_apply,tested_apply,← ntr_sub,← map_sub]
  exact (trace_bound _).trans (contract_norm hp hn _)

def mass (η : Bond d) (β : ℝ) (D : ∀ n : ℕ, Joint α d n) (n : ℕ) : ℂ :=
  tested (D n) (freeState η β n)

namespace Localized

variable (h : Localized D C δ)
include h

omit [Nonempty α] in
lemma nonneg : 0 ≤ C := (norm_nonneg _).trans (h.bound 0)

/-- The normalization of the changed state has a limit. -/
theorem mass_limit (η : Bond d) (β : ℝ) :
    ∃ z, Tendsto (mass η β D) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro e he
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and
    (h.limit.eventually (gt_mem_nhds (show 0 < e/3 by positivity)))).exists
  let F : ℕ → ℂ := fun n => tested (D k) (marginal 0 k (freeState η β n))
  have hg (n : ℕ) (hn : k ≤ n) : dist (mass η β D n) (F n) ≤ δ k := by
    have ht : F n = tested (pad n 0 (D k)) (freeState η β n) := by
      change ntr (_ * _) = ntr (_ * _)
      rw [ptrA_pad,marginal_eval]
    rw [ht]
    exact (tested_dist (freeState_nonnegative _ _ _) (freeState_normalized _ _ _) ..).trans
      (h.tail hk hn)
  have hf : CauchySeq F := (output_tendsto η β (fun n => tested (D n)) k).cauchySeq
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hf (e/3) (by positivity)
  refine ⟨max M k, fun n hn m hm => ?_⟩
  have h₁ := hg n (by omega)
  have h₂ := hg m (by omega)
  rw [dist_comm] at h₂
  have h₃ := hM n (by omega) m (by omega)
  exact (dist_triangle4 _ (F n) (F m) _).trans_lt (by linarith)

end Localized
end Endpoint
end Quadratic
end Kpz.ThermalCurrent
