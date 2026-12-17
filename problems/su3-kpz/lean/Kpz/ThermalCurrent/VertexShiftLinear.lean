import Kpz.ThermalCurrent.VertexShiftInsert

/-!
# Finite averages of approximated physical vectors
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


variable {G : GibbsLimit η β} {x y : G.form.H} {K : ℕ}

def leftLinear (R : Gate α d) : Loc d →ₗ[ℂ] CutSeries α d where
  toFun := physicalLeft R
  map_add' v w := by
    funext n
    simp only [physicalLeft,siteBox,inBox,Submodule.coe_add,toMat_add,turnBy,
      map_add,Matrix.mul_add,Matrix.add_mul,Pi.add_apply]
  map_smul' z v := by
    funext n
    simp only [physicalLeft,siteBox,inBox,Submodule.coe_smul_of_tower,toMat_smul,turnBy,
      map_smul,Matrix.mul_smul,Matrix.smul_mul,Pi.smul_apply,RingHom.id_apply]

lemma Approximates.zero (U : Train η R) (G : GibbsLimit η β) :
    U.Approximates G 0 0 0 := by
  apply Approximates.of_dense
  intro ε hε
  refine ⟨0,by simpa using hε.le,?_⟩
  rw [show physicalLeft R 0 = 0 from (leftLinear R).map_zero,sub_zero]
  apply NormBound.dev
  intro δ hδ
  filter_upwards with n
  exact (U.rms_le β n 0).trans (by rw [norm_zero]; positivity)

lemma Approximates.add (h : U.Approximates G A x D) (g : U.Approximates G Y y M) :
    U.Approximates G (A+Y) (x+y) (D+M) := by
  apply Approximates.of_dense
  intro ε hε
  obtain ⟨v,hv,ha⟩ := h.dense (show 0 < ε/2 by positivity)
  obtain ⟨w,hw,hy⟩ := g.dense (show 0 < ε/2 by positivity)
  refine ⟨v+w,?_,?_⟩
  · rw [map_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith)
  rw [show physicalLeft R (v+w) = physicalLeft R v + physicalLeft R w from
    (leftLinear R).map_add v w,add_sub_add_comm]
  exact (ha.add hy).mono (by linarith)

lemma Approximates.smul (h : U.Approximates G A x D) (z : ℂ) :
    U.Approximates G (z • A) (z • x) (‖z‖*D) := by
  apply Approximates.of_dense
  intro ε hε
  let δ := ε / (1+‖z‖)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (1+‖z‖) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨v,hv,ha⟩ := h.dense hd
  refine ⟨z • v,?_,?_⟩
  · rw [map_smul,← smul_sub,norm_smul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg z)).trans (by linarith)
  rw [show physicalLeft R (z • v) = z • physicalLeft R v from
    (leftLinear R).map_smul z v,← smul_sub]
  exact (ha.smul z).mono (by linarith)

lemma Approximates.sum {ι : Type} {f : ι → G.form.H} {X : ι → CutSeries α d} {C : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, U.Approximates G (X i) (f i) (C i)) :
    U.Approximates G (∑ i ∈ s, X i) (∑ i ∈ s, f i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Approximates.zero U G
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Approximates.average {f : ℕ → G.form.H} {X : ℕ → CutSeries α d}
    (hK : 0 < K) (h : ∀ i < K, U.Approximates G (X i) (f i) D) :
    U.Approximates G (avgCut K X) ((K:ℂ)⁻¹ • ∑ i ∈ Finset.range K, f i) D := by
  have hs := (Approximates.sum (C:=fun _ => D) (X:=X) (f:=f) (Finset.range K)
    (fun i hi => h i (mem_range.mp hi))).smul (K:ℂ)⁻¹
  rw [norm_inv,Complex.norm_natCast,sum_const,card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)] at hs
  exact hs

end Train
end Kpz.ThermalTransport
