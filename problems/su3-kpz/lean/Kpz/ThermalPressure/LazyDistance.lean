import Kpz.ThermalPressure.LazyBounds

/-!
# A displacement estimate using opposite sides of the cut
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

def bare (η : Bond d) (β : ℝ) (X : Joint α d (edges n+1)) :=
  auxHom α (Cfg d (edges n+1)) (registerMean η β X)

lemma rms_distance (T : Train η R) (β : ℝ) (X Y Z : Joint α d (edges n+1)) :
    T.rms β n (X-Z) ≤ T.rms β n (X-Y) + T.rms β n (Y-Z) := by
  simpa only [sub_add_sub_cancel] using T.rms_add β n (X-Y) (Y-Z)

lemma rms_reverse (T : Train η R) (β : ℝ) (X Y : Joint α d (edges n+1)) :
    T.rms β n (X-Y) = T.rms β n (Y-X) := by
  simpa only [neg_one_smul,neg_sub,norm_neg,norm_one,one_mul] using
    T.rms_smul β n (Y-X) (-1)

lemma bare_orthogonal (η : Bond d) (β : ℝ) (hx : Half false (n+2) X)
    (hy : Half true (n+2) Y) :
    gibbs (splitFree η α n) β ((X-bare η β X)ᴴ * Y) = 0 := by
  rw [bare,gibbs_halves η β ((hx.sub (Half.aux _ _ _ _)).star) hy,
    registerMean_star,registerMean_sub,registerMean_aux,sub_self,conjTranspose_zero,
    Matrix.zero_mul]
  simp [ntr]

/-- In the product Gibbs inner product the closest right observable
to a left observable is its thermal mean over the sites. -/
lemma split_register (η : Bond d) (β : ℝ) (hx : Half false (n+2) X)
    (hy : Half true (n+2) Y) :
    thermalNorm (splitFree η α n) β (X - bare η β X) ≤
      thermalNorm (splitFree η α n) β (X - Y) := by
  have hh := thermal_pythagoras (splitFree_herm η n)
    (bare_orthogonal η β hx (Y:=bare η β X-Y) ((Half.aux _ _ _ (registerMean η β X)).sub hy))
  rw [sub_add_sub_cancel] at hh
  apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)).mp
  rw [hh]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma distance_register (T : Train η R) (β : ℝ) (hB : T.B ≤ B) (hx : Half false (n+2) X)
    (hy : Half true (n+2) Y) :
    T.rms β n (X - bare η β X) ≤ splitCost η β B ^ 2 * T.rms β n (X-Y) := by
  have hp := (splitCost_pos η β T.B).le
  have hb := splitCost_mono η β hB
  refine (T.split_to_rms β n _).trans ((mul_le_mul_of_nonneg_left
    ((split_register η β hx hy).trans (T.rms_to_split β n _)) hp).trans ?_)
  rw [← mul_assoc,← pow_two]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hb _) (T.rms_nonneg _ _ _)

omit [Nonempty α] [NeZero d] in
lemma advance_sub (R : Gate α d) (X Y : Joint α d (edges n+1)) :
    advanceCut R n (X-Y) = advanceCut R n X - advanceCut R n Y := by
  simp only [advanceCut,map_sub,turnBy,Matrix.mul_sub,Matrix.sub_mul]

omit [Nonempty α] in
lemma shift_sub (R : Gate α d) (V W : CutSeries α d) (j : ℕ) :
    shiftSide true R (V-W) j = shiftSide true R V j - shiftSide true R W j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [shiftSide_succ,shiftSide_succ,shiftSide_succ,ih]
    exact funext fun _ => advance_sub _ _ _

lemma shift_difference (h : T.FixedEnds) (β : ℝ) (hv : LocalCut V) (j : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, T.rms β n (V n - shiftSide true R V j n) ≤
      j * T.rms β n (advanceCut R n (V n)-V n) + ε := by
  induction j generalizing ε with
  | zero =>
    filter_upwards with n
    change T.rms β n (V n - V n) ≤ _
    rw [sub_self,Nat.cast_zero,zero_mul,zero_add]
    exact (T.rms_le _ _ _).trans (by simpa using hε.le)
  | succ j ih =>
    have hs := shift_compare (V:=nextCut R V-V) h β ((hv.forward R).sub hv) true j (show 0 < ε/2 by positivity)
    rw [shift_sub] at hs
    filter_upwards [ih (half_pos hε),hs] with n hn he
    have ht : shiftSide true R V (j+1) = shiftSide true R (nextCut R V) j :=
      shiftSide_add true R V j 1
    refine (rms_distance T β _ (shiftSide true R V j n) _).trans ?_
    rw [ht,rms_reverse T β (shiftSide true R V j n),Nat.cast_succ]
    exact (add_le_add hn he).trans (le_of_eq (by simp only [nextCut,Pi.sub_apply]; ring))

end HalfLine

end Kpz.ThermalPressure

