import Kpz.ThermalPressure.LazyTail
import Kpz.ThermalCurrent.VertexShiftSums

/-!
# Lazy translation dissipates the squared first difference
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

lemma rms_midpoint (T : Train η R) (β : ℝ) (X Y : Joint α d (edges n+1)) :
    (T.rms β n (halfSum X Y))^2 + (T.rms β n (Y-X))^2 / 4 =
      ((T.rms β n X)^2 + (T.rms β n Y)^2) / 2 := by
  rw [halfSum,T.rms_smul,norm_div,norm_one,Complex.norm_ofNat,mul_pow]
  simp only [T.rms_sq,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,gibbs_add,gibbs_sub,Complex.add_re,
    Complex.sub_re]
  ring

lemma rms_step (T : Train η R) (β : ℝ) (r : ℕ) (X : Joint α d (edges n+1)) :
    (T.rms β n (step T β n r X))^2 + (T.rms β n (advanceCut R n X-X))^2 / 4 ≤
      ((T.rms β n X)^2 + (T.rms β n (advanceCut R n X))^2) / 2 := by
  rw [← rms_midpoint]
  exact add_le_add_left (pow_le_pow_left₀ (T.rms_nonneg _ _ _) (project_le _ _ _ _ _) 2) _

lemma shift_square (h : T.FixedEnds) (β : ℝ) (hv : LocalCut V) (b : Bool) (j : ℕ) :
    Tendsto (fun n => T.rms β n (shiftSide b R V j n)^2 - T.rms β n (V n)^2)
      atTop (𝓝 0) := by
  have hs := (Complex.continuous_re.tendsto _).comp (h.shift_pair β hv hv b j)
  simpa only [Function.comp_def,Complex.sub_re,Complex.zero_re,← Train.rms_sq] using hs

lemma shift_compare (h : T.FixedEnds) (β : ℝ) (hv : LocalCut V) (b : Bool) (j : ℕ)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, T.rms β n (shiftSide b R V j n) ≤ T.rms β n (V n)+ε := by
  filter_upwards [(shift_square h β hv b j).eventually
    (gt_mem_nhds (show 0 < ε^2 by positivity))] with n hn
  apply (sq_le_sq₀ (T.rms_nonneg _ _ _) (add_nonneg (T.rms_nonneg _ _ _) hε.le)).mp
  nlinarith [T.rms_nonneg β n (V n)]

/-- A lower bound on 1 minus the shift, with a small tail term. -/
def Coercive (T : Train η R) (β : ℝ) (m : ℕ) (V : CutSeries α d) (D L : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, T.rms β n (V n) ≤
    D * T.rms β n (rest T β n m (V n)) +
      L * T.rms β n (advanceCut R n (V n)-V n) + ε

def decay (L : ℝ) := 1 - 1/(32*L^2)

lemma decay_ge (hL : 1 ≤ L) : 7/8 ≤ decay L := by
  have hl : 1 ≤ L^2 := one_le_pow₀ hL
  unfold decay
  have h : 1/(32*L^2) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  linarith

lemma decay_le (L : ℝ) : decay L ≤ 1 := sub_le_self _ (by positivity)

lemma dissipate {x t y a : ℝ} (hL : 1 ≤ L) (hx : 0 ≤ x) (hx' : x ≤ a)
    (hy : 0 ≤ y) (he : 0 ≤ ε)
    (hc : x ≤ a/4 + L*t) (hd : y^2 + t^2/4 ≤ x^2 + ε^2) :
    y ≤ decay L * a + ε := by
  have hl : 1 ≤ L^2 := one_le_pow₀ hL
  have hq := decay_ge hL
  have hq' : 0 ≤ decay L := by linarith
  have ha := hx.trans hx'
  have hu : (32*L^2)*decay L = 32*L^2-1 := by
    rw [decay,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  have hc' : x^2 ≤ a^2/8 + 2*L^2*t^2 :=
    (pow_le_pow_left₀ hx hc 2).trans (by nlinarith [sq_nonneg (a/4-L*t)])
  have hb : (8*L^2-1)*x^2 ≤ (8*L^2-1)*a^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' 2) (by linarith)
  have hf : (8*L^2-1)*a^2 + a^2/8 ≤ 8*L^2*(decay L*a)^2 := by
    have hz : 0 ≤ 8*L^2*(decay L-1)^2*a^2 := by positivity
    linarith [congrArg (fun z => z*a^2) hu,sq_nonneg a]
  apply (sq_le_sq₀ hy (by positivity)).mp
  apply le_of_mul_le_mul_left _ (show 0 < 8*L^2 by positivity)
  have hk := mul_le_mul_of_nonneg_left hd (show 0 ≤ 8*L^2 by positivity)
  linarith [show 0 ≤ 8*L^2*(decay L*a)*ε by positivity]

end HalfLine

end Kpz.ThermalPressure

