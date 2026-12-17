import Kpz.ThermalPressure.LazySite

/-!
# Recovering the register by moving a truncated test to the right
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

lemma shifted_right (R : Gate α d) (hv : T.NormBound β V M) (m : ℕ) :
    ∀ᶠ n in atTop, Half true (n+2) (shiftSide true R (truncateTo T β m V) (m+1) n) := by
  have hh := shiftSide_right (truncated_local hv m) R (r:=m)
    (Eventually.of_forall fun n => (project_mem T β n m (V n)).2) (m+1)
  filter_upwards [hh] with n hn i hi
  change i.val < n+2 at hi
  exact hn i hi (by omega)

omit [NeZero d] [Nonempty α] in
lemma zero_half : Half true (n+2) (0 : Joint α d (edges n+1)) :=
  fun i hi _ _ => by rw [Matrix.zero_mul,Matrix.mul_zero]

lemma bare_local (g : Bounds T β B r V M) (hB : T.B ≤ B) :
    LocalCut (fun n => V n - bare η β (V n)) := by
  let a := splitCost η β B ^ 2
  have ha : 0 < a := pow_pos (splitCost_pos _ _ _) _
  refine T.localCut_of_middle β (r:=r) (Eventually.of_forall fun n =>
    (g.window n).2.sub (Middle.aux n r _)) (M:=a*M) ?_
  intro ε hε
  filter_upwards [g.mass (ε/a) (by positivity)] with n hn
  have hh := distance_register T β hB (g.window n).1 zero_half
  rw [sub_zero] at hh
  refine hh.trans ?_
  rw [← mul_div_cancel₀ ε ha.ne',← mul_add]
  exact mul_le_mul_of_nonneg_left hn ha.le

/-- No conjugation needs to be undone on a long interval. Translate
the truncated observable forward instead. It then lies entirely on
the right, where the product comparison directly applies. -/
lemma distance (h : T.FixedEnds) (hB : T.B ≤ B) (g : Bounds T β B r V M)
    (m : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, T.rms β n (V n - bare η β (V n)) ≤ splitCost η β B ^ 2 *
      (((m:ℝ)+1) * T.rms β n (advanceCut R n (V n)-V n) +
        T.rms β n (rest T β n m (V n))) + ε := by
  let a := splitCost η β B ^ 2
  have ha : 0 < a := pow_pos (splitCost_pos _ _ _) _
  have hp : 0 < ε/a/2 := by positivity
  let W := truncateTo T β m V
  have ht := shift_compare (V:=V-W) h β (g.locality.sub (truncated_local g.mass m))
    true (m+1) hp
  rw [shift_sub] at ht
  filter_upwards [shift_difference h β g.locality (m+1) hp,ht,
    shifted_right R g.mass m] with n h₁ h₂ h₃
  rw [Nat.cast_succ] at h₁
  have hm := (rms_distance T β (V n) (shiftSide true R V (m+1) n)
    (shiftSide true R W (m+1) n)).trans (add_le_add h₁ h₂)
  refine (distance_register T β hB (g.window n).1 h₃).trans
    ((mul_le_mul_of_nonneg_left hm ha.le).trans ?_)
  change a * ((_ + ε/a/2) + (T.rms β n (rest T β n m (V n)) + ε/a/2)) ≤ a * _ + ε
  linarith [mul_div_cancel₀ ε ha.ne']

lemma bare_difference (h : T.FixedEnds) (hB : T.B ≤ B) (g : Bounds T β B r V M)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, T.rms β n (advanceCut R n (bare η β (V n)) - bare η β (V n)) ≤
      T.rms β n (advanceCut R n (V n)-V n) + 2*T.rms β n (V n - bare η β (V n)) + ε := by
  filter_upwards [shift_compare h β (bare_local g hB) true 1 hε] with n hn
  let X := V n
  let Y := bare η β X
  change T.rms β n (advanceCut R n (X-Y)) ≤ T.rms β n (X-Y) + ε at hn
  rw [advance_sub] at hn
  refine (rms_distance T β _ (advanceCut R n X) _).trans ?_
  rw [rms_reverse T β _ (advanceCut R n X)]
  refine (add_le_add hn (rms_distance T β _ X Y)).trans ?_
  exact le_of_eq (by dsimp [Y,X]; ring)

end HalfLine

end Kpz.ThermalPressure

