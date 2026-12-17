import Kpz.ModeExclusion.GaugePairEstimate

/-!
# Integrating the cell comparison

The error bound only uses the time estimate at the two endpoints.
The number of cells can be fixed before the accuracy of the sampled
word is prescribed.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Shear
variable (J : JointRows hS q Q κ)
  (a : Index α β j → Fin (d-1)) (l : Index α β j → RowLabel) (b : α → Bool)
  {Z D δ : ℝ}

def pairEntry (N : ℝ) (i k : Fin j) :=
  four ((cuts β j b).factorTable a l N J)
    (false,false,i) (false,true,i) (true,false,k) (true,true,k)

lemma pair_integral (g : Geometry l K N) (i k : Fin j) (he : 0 < ε)
    (hc : Integrable (chord N Z) (brillouin ⊗ₘ κ))
    (hd : cutVariance N κ (offset (Z*N^2)) 1 ≤ D)
    (hi : ∀ r, Integrable (cellCost J a l N Z r) (brillouin ⊗ₘ κ))
    (hδ : ∀ r, cutVariance N κ (J.listFactor a l N (block α β r)) (offset (Z*N^2)) ≤ δ)
    (ht : Integrable (cutDensity (signalPhase (movingTarget J N s))
      (ratioAt J a l b N)) (brillouin ⊗ₘ κ))
    (hu : cutVariance N κ (signalPhase (movingTarget J N s)) (ratioAt J a l b N) ≤ δ) :
    |pairEntry J a l b N i k - matrixEntry J N Z (((k:ℝ)-i)*Z + 4*s)| ≤
      ε*D + price j ε * ((j:ℝ)*δ+δ) := by
  let x := ((k:ℝ)-i)*Z + 4*s
  let E := cutDensity (signalPhase (movingTarget J N s)) (ratioAt J a l b N)
  let G (w : ℝ × Ω) := ∑ r, cellCost J a l N Z r w
  let F := cross (leftDiff J a l b N false i) (leftDiff J a l b N true k)
  let μ := brillouin ⊗ₘ κ
  have hG : Integrable G μ := integrable_finsetSum _ (fun i _ => hi i)
  have hF : Integrable F μ ∧ pairEntry J a l b N i k = (∫ w, F w ∂μ) / N^2 :=
    four_integral J a l b g (false,false,i) (false,true,i) (true,false,k) (true,true,k)
  have hx : Integrable (carrier J N Z x) μ := by
    have hm : Measurable fun w => Real.cos (N^3 * J.ω w + x*N^2*w.1) :=
      ((J.frequency.const_mul _).add (measurable_fst.const_mul _)).cos
    exact hc.mul_bdd hm.aestronglyMeasurable (c:=1)
      (.of_forall fun w => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h₁ : Integrable (fun w => G w + E w) μ := hG.add ht
  have h₂ : Integrable (fun w => ε * chord N Z w + price j ε * (G w + E w)) μ :=
    (hc.const_mul _).add (h₁.const_mul _)
  have h₃ : (∫ w, G w ∂μ) / N^2 ≤ (j:ℝ)*δ := by
    unfold G
    rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_div]
    simpa only [cutVariance,cellCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hδ i)
  rw [hF.2]
  change |(∫ w, F w ∂μ) / N^2 - (∫ w, carrier J N Z x w ∂μ) / N^2| ≤ _
  rw [← sub_div,← integral_sub hF.1 hx,abs_div,abs_of_nonneg (sq_nonneg N),← Real.norm_eq_abs]
  have hm := norm_integral_le_of_norm_le h₂ (.of_forall fun w =>
    show ‖F w - carrier J N Z x w‖ ≤ _ from
      (Real.norm_eq_abs _).trans_le (pair_estimate J a l b he N Z s i k w))
  apply (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans
  rw [integral_add (hc.const_mul _) (h₁.const_mul _),integral_const_mul,integral_const_mul,
    integral_add hG ht,add_div,mul_div_assoc,mul_div_assoc,add_div]
  exact add_le_add (mul_le_mul_of_nonneg_left hd he.le)
    (mul_le_mul_of_nonneg_left (add_le_add h₃ hu) (by unfold price; positivity))

end Kpz.Profile.Gauge.Chain
