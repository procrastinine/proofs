import Kpz.Ballistic.EndWeight
import Kpz.ThermalDefect.Steps
import Kpz.ThermalPressure.PressureKubo
import Kpz.YangianCorrected.MarkedSlope

/-!
# Exponential convergence at the attached end

Insert a complex source for the end observable in the partition
ratio. The uniform step bound for that ratio holds on a disk, so
Cauchy's estimate gives the same rate for its derivative at zero.
Division by the unperturbed ratio recovers the expectation.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}

def endSource (η : Bond d) (X E : Term α d) (n : ℕ) (z : ℂ) :=
  ThermalDefect.single η 1 (X + z • E) n

def endValue (η : Bond d) (X E : Term α d) (n : ℕ) :=
  gibbs (free η α n + thA 0 X) 1 (thA 0 E)

omit [Nonempty α] in
open Kpz.ThermalPressure in
lemma source_deriv (η : Bond d) (X E : Term α d) (n : ℕ) (z : ℂ) :
    HasDerivAt (endSource η X E n)
      (-weightedTrace (free η α n + thA 0 X) (thA 0 E) (thA 0 E) z /
        partition (free η α n) 1) z := by
  let H := free η α n + thA 0 X
  let Y := thA (0 : Fin (n+1)) E
  have he : endSource η X E n = fun z => weightedTrace H Y 1 z / partition (free η α n) 1 := by
    ext1 w
    rw [endSource,ThermalDefect.single,ThermalDefect.value,map_add,map_smul,weightedTrace,Matrix.mul_one,← add_assoc]
    rfl
  rw [he]
  have h := trace_derivative H Y 1 z
  simp only [no_insertion,intervalIntegral.integral_const,sub_zero,one_smul] at h
  exact h.div_const _

lemma source_slope (η : Bond d) (hx : Xᴴ = X) (E : Term α d) (n : ℕ) :
    deriv (endSource η X E n) 0 = -(ThermalDefect.single η 1 X n * endValue η X E n) := by
  have hh : (free η α n + thA 0 X)ᴴ = (free η α n + thA 0 X) := by
    rw [conjTranspose_add,free_herm,← thA_conjTranspose,hx]
  have hn := partition_ne_zero _ 1 hh
  rw [(source_deriv η X E n 0).deriv,Kpz.ThermalPressure.weightedTrace,
    zero_smul,add_zero,ThermalDefect.single,ThermalDefect.value,endValue,gibbs]
  field_simp

private lemma quotient_bound {a b x y : ℂ} {K D L : ℝ} (hK : 0 < K) (ha : K⁻¹ ≤ ‖a‖)
    (hab : ‖a-b‖ ≤ D) (hxy : ‖-(a*x) - -(b*y)‖ ≤ D) (hy : ‖y‖ ≤ L) :
    ‖x-y‖ ≤ K * (D + D*L) := by
  rw [← inv_mul_le_iff₀ hK]
  refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ?_
  rw [← norm_mul,show a*(x-y) = -(-(a*x) - -(b*y)) - (a-b)*y by ring]
  refine (norm_sub_le _ _).trans (add_le_add (by rwa [norm_neg]) ?_)
  rw [norm_mul]
  exact mul_le_mul hab hy (norm_nonneg _) ((norm_nonneg _).trans hab)

theorem observable_steps (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (η : Bond d) (X E : Term α d), Xᴴ = X → ‖η.h‖ ≤ K → ‖X‖+‖E‖ ≤ K →
        ‖endValue η X E (n+1) - endValue η X E n‖ ≤ C * ρ^n := by
  obtain ⟨C,ρ,hc,hρ,hρ',h⟩ := uniform_steps K 1 hK
  have hk := cost_pos K 1 K
  refine ⟨ThermalDefect.cost K 1 K*(C+C*K),ρ,by positivity,hρ,hρ',fun n hn η X E hx he hm => ?_⟩
  have hu : ‖X‖ ≤ K := by linarith [norm_nonneg E]
  have hv : ‖E‖ ≤ K := by linarith [norm_nonneg X]
  have hd (k : ℕ) : Differentiable ℂ (endSource η X E k) :=
    fun z => (source_deriv η X E k z).differentiableAt
  have hs : ‖deriv (endSource η X E (n+1)) 0 - deriv (endSource η X E n) 0‖ ≤ C*ρ^n := by
    apply Kpz.Yangian.Corrected.Cartesian.Family.norm_difference_of_paths (hd _) (hd _)
    intro z hz
    refine h n hn η (X+z • E) he ((norm_add_le _ _).trans ?_)
    rw [norm_smul]
    exact (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg E) hz)).trans hm
  rw [source_slope η hx,source_slope η hx] at hs
  have hh : (free η α n + thA 0 X)ᴴ = free η α n + thA 0 X := by
    rw [conjTranspose_add,free_herm,← thA_conjTranspose,hx]
  refine (quotient_bound hk ((single_lower he 1 hu hx (n+1)).trans (Complex.re_le_norm _))
    (h n hn η X he hu) hs ((norm_gibbs_le _ _ _ hh).trans ((term_norm _ _).trans hv))).trans_eq ?_
  ring

end Kpz.Ballistic
