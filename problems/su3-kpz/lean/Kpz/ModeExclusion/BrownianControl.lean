import Kpz.ModeExclusion.DyadicBound
import Kpz.ModeExclusion.SpatialBrownian

/-!
# Uniform tenth moments on Brownian intervals

The expected sum at resolution n decays like
`((5/4)^10 / 16)^n`. The factor 16 is the variance scaling to
the fifth power divided by the number of subintervals. We use the
same bound for intervals in either direction and at any location.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

namespace SpatialBrownian

open Kpz.ModeExclusion.Dyadic

omit [IsProbabilityMeasure μ] in
lemma signed_law (h : SpatialBrownian μ B) (x y : ℝ) :
    HasLaw (fun ω => B ω y - B ω x) (gaussianReal 0 (2 * |y-x|).toNNReal) μ := by
  rcases le_total x y with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.law x y hxy
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
  simpa only [Pi.neg_def,neg_sub,neg_zero] using gaussianReal_neg (h.law y x hxy)

def cost (n : ℕ) : ℝ := 945 * 2^5 * ((5/4)^10/16)^n

def momentCost : ℝ := 5^10 * ∑' n, cost n

lemma momentCost_nonneg : 0 ≤ momentCost := by
  unfold momentCost
  exact mul_nonneg (by positivity) (tsum_nonneg fun n => by unfold cost; positivity)

private lemma summable_cost : Summable cost :=
  (summable_geometric_of_lt_one (by positivity : (0:ℝ) ≤ (5/4)^10/16)
    (by norm_num)).mul_left _

def segment (B : Ω → ℝ → ℝ) (z a : ℝ) (ω : Ω) (t : ℝ) :=
  B ω (z + a*t)

variable {a : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma step_law (h : SpatialBrownian μ B) (z : ℝ) (ha : |a| = 1)
    (n k : ℕ) : HasLaw (fun ω => step (segment B z a ω) n k)
      (gaussianReal 0 (2 / (2:ℝ)^n).toNNReal) μ := by
  have hd := h.signed_law (z + a*(k/2^n)) (z + a*((k+1:ℝ)/2^n))
  rw [add_sub_add_left_eq_sub,← mul_sub,← sub_div,add_sub_cancel_left,
    abs_mul,ha,one_mul,abs_of_pos (by positivity),mul_one_div] at hd
  exact hd

private lemma step_integral (h : SpatialBrownian μ B) (z : ℝ) (ha : |a| = 1)
    (n k : ℕ) :
    Integrable (fun ω => ((5/4:ℝ)^n * step (segment B z a ω) n k)^10) μ ∧
    (∫ ω, ((5/4:ℝ)^n * step (segment B z a ω) n k)^10 ∂μ) =
      ((5/4:ℝ)^n)^10 * (945 * (2 / (2:ℝ)^n)^5) := by
  let X := fun ω => step (segment B z a ω) n k
  have hx : HasLaw X (gaussianReal 0 (2 / (2:ℝ)^n).toNNReal) μ := h.step_law z ha n k
  simp only [mul_pow]
  refine ⟨(pow_integrable (n := 10) (Normal.finite hx (by simp)) (by decide)).const_mul _,?_⟩
  rw [integral_const_mul]
  congr 1
  change raw μ X 10 = _
  rw [Normal.raw_succ hx 8,Normal.eighth hx,Real.coe_toNNReal _ (by positivity)]
  push_cast
  ring

private lemma level_integral (h : SpatialBrownian μ B) (z : ℝ) (ha : |a| = 1)
    (n : ℕ) : Integrable (fun ω => level (segment B z a ω) n) μ ∧
      (∫ ω, level (segment B z a ω) n ∂μ) = cost n := by
  unfold level
  refine ⟨integrable_finsetSum _ fun k _ => (h.step_integral z ha n k).1,?_⟩
  rw [integral_finsetSum _ fun k _ => (h.step_integral z ha n k).1]
  simp only [fun k => (h.step_integral z ha n k).2,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,cost]
  rw [pow_right_comm (5/4:ℝ) n 10,div_pow 2 _ 5,div_pow _ 16 n,show (16:ℝ) = 2^4 by norm_num,
    pow_right_comm (2:ℝ) 4 n]
  field_simp

lemma segment_bound (h : SpatialBrownian μ B) (z : ℝ) (ha : |a| = 1) :
    ∃ M : Ω → ℝ, Measurable M ∧ Integrable M μ ∧ (∫ ω, M ω ∂μ) ≤ momentCost ∧
      ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (B ω (z+a*t)-B ω z)^10 ≤ M ω := by
  obtain ⟨M,hm,hi,he,hp⟩ := integrable_majorant
    (fun n => (h.level_integral z ha n).1)
    (fun n => Eventually.of_forall fun _ => level_nonneg _ _)
    (fun n => (h.level_integral z ha n).2.le) summable_cost
  refine ⟨fun ω => 5^10 * M ω,measurable_const.mul hm,hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  filter_upwards [hp,h.paths] with ω hω hc t ht hu
  have hs : Continuous (segment B z a ω) := by unfold segment; fun_prop
  simpa only [segment,mul_zero,add_zero] using Dyadic.bound hs hω t ht hu

theorem control (h : SpatialBrownian μ B) (z : ℝ) {C : ℝ} (hc : momentCost ≤ C) :
    BrownianControl μ (fun ω s => B ω (z+s)-B ω z) 2 C := by
  constructor
  · filter_upwards with ω
    simp
  · intro j a ha
    have hu := h.signed_law z (z+a*j)
    rw [add_sub_cancel_left,abs_mul,ha,one_mul,abs_of_nonneg (by positivity)] at hu
    have he : (2 * (j:ℝ)).toNNReal = (2 : ℝ≥0) * j := by
      apply NNReal.eq
      simp
    rwa [he] at hu
  intro j a ha
  obtain ⟨M,hm,hi,he,hp⟩ := h.segment_bound (z+a*j) ha
  refine ⟨M,hm,hi,he.trans hc,?_⟩
  filter_upwards [hp] with ω hω s hs hu
  have hd := hω (s-j) (by linarith) (by linarith)
  rw [sub_sub_sub_cancel_right]
  rwa [show z+a*j+a*(s-j) = z+a*s by ring] at hd

end SpatialBrownian

end Kpz.ModeExclusion
