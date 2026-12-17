import Kpz.ThermalCurrent.VertexShiftHalfLift

/-!
# Finite linear combinations of localized thermal tests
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


variable {C : ℝ} {ι : Type}

lemma NormBound.mono (h : U.NormBound β A D) (h' : D ≤ M) : U.NormBound β A M := by
  intro ε hε
  exact (h ε hε).mono fun _ hn => hn.trans (by linarith)

lemma HalfBound.mono (h : U.HalfBound β b A D) (h' : D ≤ M) : U.HalfBound β b A M := by
  intro ε hε
  filter_upwards [h ε hε] with n hn X hX
  exact (hn X hX).trans (mul_le_mul_of_nonneg_right (by linarith) (U.rms_nonneg β n X))

lemma NormBound.add (h : U.NormBound β A D) (g : U.NormBound β Y M) :
    U.NormBound β (fun n => A n + Y n) (D+M) := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),g (ε/2) (by positivity)] with n hn gn
  exact (U.rms_add β n _ _).trans (by linarith)

lemma HalfBound.add (h : U.HalfBound β b A D) (g : U.HalfBound β b Y M) :
    U.HalfBound β b (fun n => A n + Y n) (D+M) := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),g (ε/2) (by positivity)] with n hn gn X hX
  rw [Matrix.mul_add,gibbs_add]
  exact (norm_add_le _ _).trans ((add_le_add (hn X hX) (gn X hX)).trans_eq (by ring))

lemma NormBound.sub (h : U.NormBound β A D) (g : U.NormBound β Y M) :
    U.NormBound β (fun n => A n - Y n) (D+M) := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),g (ε/2) (by positivity)] with n hn gn
  rw [sub_eq_add_neg,← neg_one_smul ℂ (Y n)]
  refine (U.rms_add β n _ _).trans ?_
  rw [rms_smul,norm_neg,norm_one,one_mul]
  linarith

lemma HalfBound.sub (h : U.HalfBound β b A D) (g : U.HalfBound β b Y M) :
    U.HalfBound β b (fun n => A n - Y n) (D+M) := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),g (ε/2) (by positivity)] with n hn gn X hX
  rw [Matrix.mul_sub,gibbs_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hn X hX) (gn X hX)).trans_eq (by ring))

lemma NormBound.smul (h : U.NormBound β A D) (z : ℂ) :
    U.NormBound β (fun n => z • A n) (‖z‖ * D) := by
  intro ε hε
  let δ := ε / (1+‖z‖)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (1+‖z‖) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h δ hd] with n hn
  rw [rms_smul]
  exact (mul_le_mul_of_nonneg_left hn (norm_nonneg z)).trans (by linarith)

lemma HalfBound.smul (h : U.HalfBound β b A D) (z : ℂ) :
    U.HalfBound β b (fun n => z • A n) (‖z‖ * D) := by
  intro ε hε
  let δ := ε / (1+‖z‖)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (1+‖z‖) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h δ hd] with n hn B hB
  rw [Matrix.mul_smul,gibbs_smul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (hn B hB) (norm_nonneg z)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (U.rms_nonneg β n B)

lemma NormBound.sum {X : ι → CutSeries α d} {f : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, U.NormBound β (X i) (f i)) :
    U.NormBound β (fun n => ∑ i ∈ s, X i n) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    apply Eventually.of_forall
    intro n
    simp only [sum_empty]
    exact (U.rms_le β n 0).trans (by simpa using hε.le)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma HalfBound.sum {X : ι → CutSeries α d} {f : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, U.HalfBound β b (X i) (f i)) :
    U.HalfBound β b (fun n => ∑ i ∈ s, X i n) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    apply Eventually.of_forall
    intro n B hB
    simp only [sum_empty,mul_zero,gibbs_zero_matrix,norm_zero,zero_add]
    exact mul_nonneg hε.le (U.rms_nonneg β n B)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Train
end Kpz.ThermalTransport
