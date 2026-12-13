import Kpz.Profile.ScatterGaugeTimeLoss

/-!
# Integrated real loss of the time law

For the largest cutoff η, the averaged loss costs at most a constant
times η in units of N⁴ times the squared momentum chord. In this
estimate ζ is the original mark before transport.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

structure MomentBudget (C : Cutoff) (d : ℕ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  moment : ∀ ε : ℝ,
    IntegrableOn (fun p : Place => |source C d ε p| *(1+|p.2|)^2) upper ∧
    (∫ p in upper, |source C d ε p| *(1+|p.2|)^2) ≤ B

lemma moment_budget (C : Cutoff) (d : ℕ) [NeZero d] : ∃ B : ℝ, MomentBudget C d B := by
  obtain ⟨B,hb,h⟩ := source_moment C d
  exact ⟨B,hb,h⟩

lemma cap_integral (h : MomentBudget C d B) (a : Fin (d-1)) (he : 0 < ε) (hε : ε ≤ 1/128)
    (hs : |s| ≤ 1) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) (k : ℝ) :
    (∫ p in upper, |source C d ε p| *cap k (timeMark a M (move (s*ε) p))) ≤
      1152*d*M^4*Dk k^2*B := by
  let A := 1152*d*M^4*Dk k^2
  have h₀ : 0 ≤ A := by unfold A;positivity
  refine (integral_mono_of_nonneg
    (.of_forall fun p => mul_nonneg (abs_nonneg _) (cap_nonneg _ _))
    ((h.moment ε).1.const_mul A) (.of_forall fun p => ?_)).trans ?_
  · by_cases hn : source C d ε p = 0
    · simp [hn]
    obtain ⟨hp,hv⟩ := source_supported hn
    exact (mul_le_mul_of_nonneg_left (cap_sheared a he hε hs hM hd hp hv k)
      (abs_nonneg _)).trans_eq (by unfold A;ring)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.moment ε).2 h₀

def lossRate (d : ℕ) (B η : ℝ) := 1152*d*(d-1:ℕ)*B*η

lemma cutoff_loss (h : MomentBudget C d B) (a : Fin (d-1)) (f : Family e η)
    (hs : |s| ≤ 1) (i : Fin m) (hM : 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) (k : ℝ) :
    (∫ p in upper, |source C d (e i) p| *cap k (selectedRow e N s ((i,a),p)))/(m*e i^3) ≤
      1152*d*N^4*Dk k^2*B*η/m := by
  have hm := f.count_pos
  have he := f.pos i
  have hb := h.nonneg
  refine (div_le_div_of_nonneg_right (cap_integral h a he ((f.small i).trans f.limit)
    hs hM.1 hM.2 k) (by positivity : 0 ≤ m*e i^3)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (f.small i)
    (show 0 ≤ 1152*d*N^4*Dk k^2*B by positivity)
  rw [show 1152*d*(N*e i)^4*Dk k^2*B/(m*e i^3) =
    1152*d*N^4*Dk k^2*B*e i/m by field_simp]
  exact div_le_div_of_nonneg_right hh hm.le

variable [NeZero (d-1)] [NeZero m]

lemma cap_mean (h : MomentBudget C d B) (f : Family e η)
    (hs : |s| ≤ 1) (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) (k : ℝ) :
    let ρ := timeLaw C d f
    (ρ.mass:ℝ)*(∫ x, cap k (selectedRow e N s x) ∂(ρ.normalize:Measure (Point d m))) ≤
      lossRate d B η*N^4*Dk k^2 := by
  have he := timeLaw_integral C d f (g := fun x => cap k (selectedRow e N s x))
    ((cap_measurable d k).comp (selected_measurable d e N s)) (L := 2) (fun _ => cap_two _ _)
  refine he.trans_le ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
    cutoff_loss h a f hs i (hM i) k).trans_eq ?_)
  have hm := f.count_pos
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,lossRate]
  field_simp

end Kpz.Profile.Gauge.Shear
