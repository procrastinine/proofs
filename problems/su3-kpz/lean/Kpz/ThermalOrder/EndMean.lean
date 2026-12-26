import Kpz.ThermalOrder.EndSeparation

/-!
# Averaging the bulk mean along an interval of inverse temperatures

At fixed field, the derivative of the inverse temperature times
the end mean is the mean in the middle of the chain up to terms
from remote bonds. Integrating first on a finite chain lets us
take the limit without differentiating an infinite-volume state.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalOrder

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ p q : One d}


def endMean (η : Bond d) (β : ℝ) (ψ q : One d) : ℂ :=
  limUnder atTop fun n : ℕ => gibbs (fieldEnergy η β ψ n) 1 (loc 0 q)

namespace Boundary

/-- The ordered operator changes on each bond by a fixed multiple
of the difference of its two charges. -/
def Telescopes (η : Bond d) (ψ q : One d) (σ : ℝ) : Prop :=
  ∀ n : ℕ, ∃ Z : Obs d (n+1),
    (∀ j : Fin n, spinDeriv (η.bondF 0 (n+1) j.val) Z =
      (σ:ℂ) • (loc j.castSucc q - loc j.succ q)) ∧ Commute Z (∑ i : Fin (n+1), loc i ψ)

def midpoint (n : ℕ) : Fin (n+1) := ⟨n/2,by omega⟩

lemma mid_limit (hψ : Admissible η ψ) (q : One d) :
    Tendsto (fun n : ℕ => gibbs (fieldEnergy η β ψ n) 1 (loc (midpoint n) q)) atTop
      (𝓝 (bulkMean η β ψ q)) := by
  obtain ⟨μ,A,ρ,hA,hρ,hρ',h,hl⟩ := mean_exists (β := β) hψ q
  rw [show bulkMean η β ψ q = μ from hl.limUnder_eq,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').comp
    (Nat.tendsto_div_const_atTop (n:=12) (by decide))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n : ℕ => A*ρ^(n/12)) atTop (𝓝 0) by simpa using ht.const_mul A)
  filter_upwards [eventually_ge_atTop 24] with n hn
  have hu := h n (n/12) (midpoint n).val (by unfold midpoint; simp only; omega)
    (by unfold midpoint; simp only; omega)
  rwa [spinAt_loc] at hu

def middlePath (η : Bond d) (β : ℝ) (ψ q : One d) (n : ℕ) (v : ℝ) :=
  gibbs (fieldEnergy η (v*β) ψ n) 1 (loc (midpoint n) q)

lemma continuous_middle (hψ : Admissible η ψ) (q : One d) (n : ℕ) :
    Continuous (middlePath η β ψ q n) := by
  have hc : Continuous (fun t => gibbs (fieldEnergy η t ψ n) 1 (loc (midpoint n) q)) :=
    continuous_iff_continuousAt.mpr fun t => (field_derivative hψ _ t).continuousAt
  exact hc.comp (continuous_id.mul continuous_const)

lemma integrated_middle (hψ : Admissible η ψ) (q : One d) :
    Tendsto (fun n => ∫ v in (0:ℝ)..1, middlePath η β ψ q n v) atTop
      (𝓝 (∫ v in (0:ℝ)..1, bulkMean η (v*β) ψ q)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖q‖)
  · exact fun n => (continuous_middle hψ q n).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun v =>
      (norm_gibbs_le _ _ 1 (hψ.exponent _ n)).trans (Kpz.Experiment.norm_loc_op_le _ q)
  · exact Eventually.of_forall fun _ => mid_limit hψ q

def defect (η : Bond d) (β : ℝ) (ψ q : One d) (n : ℕ) (v : ℝ) :=
  (v:ℂ) * gibbs (fieldEnergy η (v*β) ψ n) 1 (loc 0 q) -
    ∫ z in (0:ℝ)..v, middlePath η β ψ q n z

def remainder (η : Bond d) (s : ℝ) (ψ q : One d) (n : ℕ) :=
  let K := fieldEnergy η s ψ n
  gibbs K 1 (loc 0 q) - s * connected K 1 (η.HZ 0 (n+1)) (loc 0 q) -
    gibbs K 1 (loc (midpoint n) q)

lemma defect_derivative (hψ : Admissible η ψ) (q : One d) (n : ℕ) (v : ℝ) :
    HasDerivAt (defect η β ψ q n) (remainder η (v*β) ψ q n) v := by
  have hc := continuous_middle (β:=β) hψ q n
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 v)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := (field_derivative hψ (loc 0 q : Obs d (n+1)) (v*β)).scomp v
    ((hasDerivAt_id' v).mul_const β)
  refine (((hasDerivAt_id' v).ofReal_comp.fun_mul hd).sub hi).congr_deriv ?_
  simp only [Function.comp_apply,remainder,middlePath,Complex.ofReal_mul,Complex.ofReal_one,one_mul,
    Complex.real_smul]
  ring

variable {σ : ℝ}

lemma small_remainder (hψ : Admissible η ψ) (hq : Commute q ψ) (hσ : σ ≠ 0)
    (hZ : Telescopes η ψ q σ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v ∈ Set.Icc (0:ℝ) 1, ‖remainder η (v*β) ψ q n‖ ≤ ε := by
  obtain ⟨C,θ,hC,hθ,hθ',h⟩ := separated_ends η q β
  filter_upwards [length_small (ρ:=1/4) (by norm_num) (by norm_num)
    hθ hθ' hC hε |β| (abs_nonneg _)] with n ⟨r,hr,_,hr',he⟩ v hv
  have hr₀ : 12*r ≤ n+1 := by
    have hx : 12*(r:ℝ) ≤ n+1 := by linarith
    exact_mod_cast hx
  have hv' : |v*β| ≤ |β| := by
    rw [abs_mul,abs_of_nonneg hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2
  obtain ⟨h₁,h₂⟩ := h hψ hq hv' hr (midpoint n)
    (by unfold midpoint; simp only; omega) (by unfold midpoint; simp only; omega)
  obtain ⟨Z,hb,hc⟩ := hZ n
  have hid := end_weighted (s:=v*β) (Q:=1) hψ hσ (Commute.one_right _)
    (Commute.one_right _) hb hc (Commute.one_right _) (midpoint n)
  simp only [Matrix.mul_one] at hid
  rw [remainder,hid,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_add]
  refine (mul_le_mul hv' (add_le_add h₁ h₂) (by positivity) (abs_nonneg _)).trans ?_
  apply le_trans _ he
  rw [← two_mul,show C*n*θ^r = n*(C*θ^r) by ring]
  have hn : (n:ℝ) ≤ (n+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  gcongr

theorem end_mean_limit (hψ : Admissible η ψ) (hq : Commute q ψ) (hσ : σ ≠ 0)
    (hZ : Telescopes η ψ q σ) :
    Tendsto (fun n : ℕ => gibbs (fieldEnergy η β ψ n) 1 (loc 0 q)) atTop
      (𝓝 (∫ v in (0:ℝ)..1, bulkMean η (v*β) ψ q)) := by
  have hz : Tendsto (fun n => defect η β ψ q n 1) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [small_remainder (β:=β) hψ hq hσ hZ (half_pos he)] with n hn
    have hx := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (defect_derivative (β:=β) hψ q n v).hasDerivWithinAt) hn
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hd : defect η β ψ q n 0 = 0 := by simp [defect]
    rw [hd,sub_zero,sub_zero,norm_one,mul_one] at hx
    rw [dist_zero_right]
    exact hx.trans_lt (half_lt_self he)
  have ha := hz.add (integrated_middle (β:=β) hψ q)
  simpa only [defect,one_mul,Complex.ofReal_one,sub_add_cancel,zero_add] using ha

theorem end_mean (hψ : Admissible η ψ) (hq : Commute q ψ) (hσ : σ ≠ 0)
    (hZ : Telescopes η ψ q σ) :
    endMean η β ψ q = ∫ v in (0:ℝ)..1, bulkMean η (v*β) ψ q :=
  (end_mean_limit hψ hq hσ hZ).limUnder_eq

end Boundary

end Kpz.ThermalOrder
