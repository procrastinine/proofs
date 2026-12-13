import Kpz.Profile.ScatterGaugeSum

/-!
# Dimension dependence of the vector estimate

Fixing coordinates turns the scalar fourth moment into a bound for
any norm on a finite-dimensional range. The bound is independent of
the number of summation indices whenever the sum of the squared
one-spin bounds is bounded.
-/

noncomputable section
open MeasureTheory Finset
namespace Kpz.Profile.Gauge

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

abbrev Coord (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Fin (Module.finrank ℝ V)

def frame (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :=
  (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv

def coord (a : Coord V) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj a).comp (frame V).toContinuousLinearMap

def coordBound (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :=
  ‖(frame V).symm.toContinuousLinearMap‖

lemma fourth_sum (x : V) : ‖x‖^4 ≤ (coordBound V)^4 * ∑ a, (coord a x)^4 := by
  have : Nonempty (Coord V) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨a,ha⟩ := Finite.exists_max (fun a => ‖coord a x‖)
  have h : ‖frame V x‖ ≤ ‖coord a x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ha
  have hm : ‖x‖ ≤ coordBound V * ‖coord a x‖ := by
    have ht := (frame V).symm.toContinuousLinearMap.le_opNorm (frame V x)
    change ‖(frame V).symm (frame V x)‖ ≤ _ at ht
    rw [ContinuousLinearEquiv.symm_apply_apply] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) hm 4).trans
  rw [mul_pow,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => (coord i x)^4) (fun _ _ => by positivity) (mem_univ a))
    (by positivity)

def momentCost (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n : ℕ) (M : ℝ) :=
  (coordBound V)^4 * (∑ a : Coord V, ‖coord a‖^4) * ((2:ℝ)*n)^(4*n) * (1+M)^(2*n)

lemma momentCost_nonneg (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ momentCost V n M := by unfold momentCost;positivity

variable {α ι Ω E : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : ι → Ω → E} {b : ι → ℝ} {B M : ℝ}

theorem Spins.moment (h : Spins μ X b) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 1) (hB : 0 ≤ B)
    (hM : (∑ i, b i^2) ≤ M)
    {W : Words α ι E V} (hW : ∀ f, ‖W f‖ ≤ B) :
    (∫ z, ‖expansion W (fun i => X i z)‖^4 ∂μ) ≤ momentCost V (Fintype.card α) M * B^4 := by
  let n := Fintype.card α
  let U := fun z => expansion W (fun i => X i z)
  let Y := fun (a : Coord V) z => (coord a (U z))^4
  have hi (a : Coord V) : Integrable (Y a) μ := by
    have ht := h.expansion_integrable hu (by positivity : 0 ≤ ‖coord a‖*B)
      (project_bound (coord a) hW) 4
    simpa only [Y,U,project_expansion,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using ht
  have ha (a : Coord V) :
      (∫ z, Y a z ∂μ) ≤ ‖coord a‖^4 * (((2:ℝ)*n)^(4*n) * (1+M)^(2*n)* B^4) := by
    have ht := h.fourth hb hu (by positivity : 0 ≤ ‖coord a‖*B) _ (project_bound (coord a) hW)
    change (∫ z, (expansion (project (coord a) W) (fun i => X i z))^4 ∂μ) ≤ _ at ht
    simp_rw [project_expansion] at ht
    refine ht.trans ?_
    calc
      _ = ‖coord a‖^4 * (((2:ℝ)*n)^(4*n) *
          (1+∑ i, b i^2)^(2*n)*B^4) := by unfold n;ring
      _ ≤ _ := by gcongr
  change (∫ z, ‖U z‖^4 ∂μ) ≤ _
  refine (integral_mono (h.expansion_integrable hu hB hW 4)
    ((integrable_finsetSum _ fun a _ => hi a).const_mul ((coordBound V)^4))
      (fun z => fourth_sum (U z))).trans ?_
  rw [integral_const_mul,integral_finsetSum _ fun a _ => hi a]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => ha a))
    (show 0 ≤ (coordBound V)^4 by positivity)).trans_eq
  rw [←sum_mul]
  unfold momentCost n
  ring

end Kpz.Profile.Gauge
