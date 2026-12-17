import Kpz.ThermalPressure.LazyEnergy

/-!
# Propagation of Gibbs and truncation bounds on a finite horizon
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

def advanceStep (T : Train η R) (β : ℝ) (r : ℕ) (V : CutSeries α d) : CutSeries α d :=
  fun n => step T β n r (V n)

def remainder (T : Train η R) (β : ℝ) (m : ℕ) (V : CutSeries α d) : CutSeries α d :=
  fun n => rest T β n m (V n)

def truncateTo (T : Train η R) (β : ℝ) (m : ℕ) (V : CutSeries α d) : CutSeries α d :=
  fun n => project T β n m (V n)

def tailRate (η : Bond d) (β B : ℝ) (m : ℕ) :=
  4*peelCost η β B*(1/2)^m

lemma tail_pos (η : Bond d) (β B : ℝ) (m : ℕ) :
    0 < tailRate η β B m := by
  have hp := peel_pos η β B
  unfold tailRate
  positivity

structure Bounds (T : Train η R) (β B : ℝ) (r : ℕ) (V : CutSeries α d) (M : ℝ) : Prop where
  window : ∀ n, V n ∈ localHalf α d false n r
  mass : T.NormBound β V M
  tail : ∀ m : ℕ, 1 ≤ m → T.NormBound β (remainder T β m V) (tailRate η β B m * M)

lemma Bounds.locality (g : Bounds T β B r V M) : LocalCut V :=
  T.localCut_of_middle β (Eventually.of_forall fun n => (g.window n).2) g.mass

lemma truncated (hv : T.NormBound β V M) (m : ℕ) :
    T.NormBound β (truncateTo T β m V) M := by
  intro ε hε
  exact (hv ε hε).mono fun _ hn => (project_le _ _ _ _ _).trans hn

lemma truncated_local (hv : T.NormBound β V M) (m : ℕ) :
    LocalCut (truncateTo T β m V) :=
  T.localCut_of_middle β (r:=m) (Eventually.of_forall fun n =>
    (project_mem T β n m (V n)).2) (truncated hv m)

lemma Bounds.tail_advance (h : T.FixedEnds) (hB : T.B ≤ B) (g : Bounds T β B r V M)
    (hq : 7/8 ≤ q) (m : ℕ) (hm : 1 ≤ m) :
    T.NormBound β (remainder T β m (advanceStep T β r V)) (tailRate η β B m * (q*M)) := by
  intro ε hε
  have hm0 := g.mass.nonneg
  have hq0 : 0 ≤ q := by linarith
  by_cases hr : m ≤ r
  · have ht : LocalCut (remainder T β (m+1) V) :=
      g.locality.sub (truncated_local g.mass _)
    have hp := peel_pos η β B
    let a := peelCost η β B * (1/2)^m
    have ha : 0 < a := by unfold a; positivity
    have h₁ := (g.tail (m+1) (by omega)).shift h ht true 1
    have h₂ := (truncated g.mass (m+1)).shift h (truncated_local g.mass _) true 1
    filter_upwards [eventually_ge_atTop m, g.tail m hm (ε/2) (by positivity),
      h₁ (ε/2) (by positivity), h₂ (ε/a) (by positivity)] with n hmn h₃ h₄ h₅
    apply (step_tail h hB hm (by unfold edges; omega) hr (V n)).trans
    have he : (1:ℝ)/2 * ((tailRate η β B m * M + ε/2) +
        ((tailRate η β B (m+1) * M + ε/2) + a*(M+ε/a))) ≤ tailRate η β B m * (q*M)+ε := by
      rw [mul_add a,mul_div_cancel₀ _ ha.ne']
      have he : 7/8 * tailRate η β B m * M ≤ q * tailRate η β B m * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
          (tail_pos _ _ _ _).le) hm0
      dsimp [tailRate,a] at *
      rw [pow_succ]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add h₃ (add_le_add h₄ (mul_le_mul_of_nonneg_left h₅ ha.le))) (by norm_num)) he
  · filter_upwards with n
    change T.rms β n (rest T β n m (step T β n r (V n))) ≤ _
    rw [rest_eq _ _ _ _ (local_mono (by omega : r ≤ m) (step_mem _ _ _ _ _))]
    exact add_nonneg (mul_nonneg (tail_pos _ _ _ _).le (mul_nonneg hq0 hm0)) hε.le

lemma Bounds.mass_advance (h : T.FixedEnds) (g : Bounds T β B r V M)
    (hD : 0 < D) (hL : 1 ≤ L) (hm : 1 ≤ m) (hsmall : D*tailRate η β B m ≤ 1/8)
    (hc : Coercive T β m V D L) :
    T.NormBound β (advanceStep T β r V) (decay L*M) := by
  intro ε hε
  have hq := decay_le L
  have hz := (shift_square h β g.locality true 1).eventually
    (gt_mem_nhds (show 0 < 2*(ε/2)^2 by positivity))
  filter_upwards [g.mass (ε/2) (by positivity),g.tail m hm (ε/16/D) (by positivity),
    hc (ε/16) (by positivity),hz] with n h₁ h₂ h₃ h₄
  have hg := mul_le_mul_of_nonneg_left h₂ hD.le
  rw [mul_add,mul_div_cancel₀ _ hD.ne'] at hg
  have hp : T.rms β n (V n) ≤ (M+ε/2)/4 +
      L*T.rms β n (advanceCut R n (V n)-V n) := by
    change D * T.rms β n (rest T β n m (V n)) ≤ _ at hg
    linarith [mul_le_mul_of_nonneg_right hsmall g.mass.nonneg,g.mass.nonneg]
  have ht : T.rms β n (step T β n r (V n))^2 +
      T.rms β n (advanceCut R n (V n)-V n)^2/4 ≤ T.rms β n (V n)^2 + (ε/2)^2 := by
    change T.rms β n (advanceCut R n (V n))^2 - T.rms β n (V n)^2 < _ at h₄
    linarith [rms_step T β r (V n)]
  exact (dissipate hL (T.rms_nonneg _ _ _) h₁ (T.rms_nonneg _ _ _)
    (by positivity) hp ht).trans (by linarith [mul_le_mul_of_nonneg_right hq hε.le])

end HalfLine

end Kpz.ThermalPressure

