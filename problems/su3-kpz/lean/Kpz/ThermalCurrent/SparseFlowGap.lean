import Kpz.ThermalVertex.Strict
import Kpz.ThermalCurrent.SparseFlow
import Kpz.ThermalCurrent.VertexPairFlow
import Kpz.ThermalCurrent.VertexGradePhase

/-!
# From a rational gate to contraction on arbitrary finite supports

The local contraction is uniform once the register spin variance
dominates the site variance. The dependence on the number of sites
comes solely from the comparison to the joint rotation.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalTransport Kpz.Rows.Finite
namespace Sparse

open Turn
open scoped MatrixOrder ComplexOrder

variable {X : Fin N → Obs d n} {E : Finset (Fin n)} {M ε : ℝ}
  {H : Fin N → Matrix α α ℂ} {c : ℂ} {R : Gate α d}

open Kpz.ThermalVertex

variable {A : Rep G α} [Nonempty α] [NeZero d]
    {σ B : ℝ} {J : Type*} [Fintype J] {S : PairSpectrum A V J}
    {g : J → ℕ} {L : ℕ}

def supportCost (V : Rep G (Fin d)) (B : ℝ) :=
  flowCost V * (Real.pi*B + pairFlowCost V B)

omit [NeZero d] in
theorem supportCost_nonneg (V : Rep G (Fin d)) (hB : 0 ≤ B) : 0 ≤ supportCost V B :=
  mul_nonneg (flowCost_nonneg V) (add_nonneg (mul_nonneg Real.pi_pos.le hB)
    (pairFlowCost_nonneg V hB))

theorem GradeClusters.compare (h : GradeClusters S g R σ B L)
    (hB : 0 ≤ B) (hσ : 0 < σ) (hv : 0 < V.cT) {a : ℝ} (hM : Mode V R a)
    (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖X a‖ ≤ M) (b : Fin N) :
    ‖sweep R E (X b) - ((1-a:ℝ):ℂ) • X b‖ ≤
      supportCost V B * (1+(E.card:ℝ))^2 / σ * M := by
  obtain ⟨z,hz,he'⟩ := h.approx hB hσ
  have hp := (pair_flow A V σ).compare_flow h.valid (pair_flow_skew A V σ)
    hz he' hv (flowCoeff_comm hv.ne' hσ (h.bound_pair hB))
    (div_nonneg (pairFlowCost_nonneg V hB) hσ.le) ha he hm hx b
  have hq : ptrA (R.Rᴴ * siteHom α _ (V.T b) * R.R) = ((1-a:ℝ):ℂ) • V.T b := hM b
  rw [sweep_apply,← amplify_mode hv X b hq,← ptrA_sub']
  exact (norm_ptrA _).trans (hp.trans_eq (by unfold supportCost; ring))

theorem GradeClusters.gap (h : GradeClusters S g R σ B L)
    (hB : 0 ≤ B) (hσ : 0 < σ) (hv : 0 < V.cT) (hV : SingleSpin V)
    (hA : V.cT ≤ A.cT) (hR : GateAt A V 0 R.R) (i : Fin N)
    {m : ℕ} (hsize : supportCost V B * (1+(m:ℝ))^2 ≤ margin V / 2 * σ) :
    Gap R V m (1 - margin V / 2) := by
  obtain ⟨a,hM,hz⟩ := ThermalVertex.strict hV hv hA hR i
  intro n E he X ha ho M hm hx b
  have ht := h.compare hB hσ hv hM ha ho hm hx b
  have hc := supportCost_nonneg V hB
  refine (norm_le_norm_sub_add _ (((1-a:ℝ):ℂ) • X b)).trans ((add_le_add ht
    ((norm_smul _ _).le.trans (mul_le_mul_of_nonneg_left (hx b) (norm_nonneg _)))).trans ?_)
  rw [← add_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ hm
  have hs : supportCost V B * (1+(E.card:ℝ))^2 / σ ≤ margin V / 2 := by
    rw [div_le_iff₀ hσ]
    exact (show _ ≤ supportCost V B * (1+(m:ℝ))^2 by gcongr).trans hsize
  linarith only [hs,hz]

end Sparse
end Kpz.ThermalCurrent
