import Kpz.ThermalPressure.LazyProjection

/-!
# Exponential tail estimates for a compressed translation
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

/-- Test against a vector in the window of radius r, orthogonal to
the smaller window of radius m. -/
def Annuls (T : Train η R) (β : ℝ) (n m : ℕ)
    (Y : Joint α d (edges n+1)) : Prop :=
  ∀ Z ∈ localHalf α d false n m, gibbs (T.centre n) β (Yᴴ * Z) = 0

lemma rest_test_bound (hm : m ≤ r) (hx : X ∈ localHalf α d false n r)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ Z ∈ localHalf α d false n r, Annuls T β n m Z →
      ‖gibbs (T.centre n) β (Zᴴ * X)‖ ≤ D * T.rms β n Z) :
    T.rms β n (rest T β n m X) ≤ D := by
  let Y := rest T β n m X
  have hy : Y ∈ localHalf α d false n r :=
    Submodule.sub_mem _ hx (local_mono hm (project_mem _ _ _ _ _))
  by_cases hz : T.rms β n Y = 0
  · exact hz.le.trans hd
  have hp := lt_of_le_of_ne (T.rms_nonneg β n Y) (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hp
  change T.rms β n Y * T.rms β n Y ≤ _
  rw [← pow_two, T.rms_sq]
  have he := rest_self T β n m X
  exact (Complex.re_le_norm _).trans ((congrArg norm he).le.trans
    (h Y hy (fun _ hw => rest_test _ _ _ _ _ hw)))

lemma Annuls.test (h : Annuls T β n m Z) (X : Joint α d (edges n+1)) :
    gibbs (T.centre n) β (Zᴴ * HalfLine.rest T β n m X) =
      gibbs (T.centre n) β (Zᴴ * X) := by
  rw [HalfLine.rest,Matrix.mul_sub,gibbs_sub,h _ (project_mem _ _ _ _ _),sub_zero]

lemma Annuls.bound (h : Annuls T β n m Z) (X : Joint α d (edges n+1)) :
    ‖gibbs (T.centre n) β (Zᴴ * X)‖ ≤ T.rms β n (rest T β n m X) * T.rms β n Z := by
  rw [← h.test X,mul_comm]
  exact T.rms_pair β n _ _

lemma forward_bound (h : T.FixedEnds) (hB : T.B ≤ B) (hm : 1 ≤ m) (hmn : m ≤ edges n)
    (hz : Half false (n+2) Z) (ho : Annuls T β n m Z) (X : Joint α d (edges n+1)) :
    ‖gibbs (T.centre n) β (Zᴴ * advanceCut R n X)‖ ≤
      (T.rms β n (advanceCut R n (rest T β n (m+1) X)) +
       peelCost η β B * (1/2)^m * T.rms β n (advanceCut R n (project T β n (m+1) X))) *
          T.rms β n Z := by
  let Y := project T β n (m+1) X
  let A := advanceCut R n (rest T β n (m+1) X)
  let D := advanceCut R n Y
  have he : A = advanceCut R n X - D := by
    simp only [A,rest,D,Y,advanceCut,map_sub,turnBy,Matrix.mul_sub,Matrix.sub_mul]
  have hh := near_cut (β:=β) h hB hm hmn (local_next R hm (project_mem T β n (m+1) X))
  have hk := hh Z hz
  rw [ho.test] at hk
  rw [← sub_add_cancel (advanceCut R n X) D,← he,Matrix.mul_add,gibbs_add,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hk)
  exact (T.rms_pair β n _ _).trans (mul_comm _ _).le

def halfSum (X Y : Joint α d (edges n+1)) := (1/2:ℂ) • (X + Y)

def step (T : Train η R) (β : ℝ) (n r : ℕ) (X : Joint α d (edges n+1)) :=
  project T β n r (halfSum X (advanceCut R n X))

lemma step_mem (T : Train η R) (β : ℝ) (n r : ℕ) (X : Joint α d (edges n+1)) :
    step T β n r X ∈ localHalf α d false n r := project_mem _ _ _ _ _

lemma step_pair (T : Train η R) (β : ℝ) (X : Joint α d (edges n+1))
    (hz : Z ∈ localHalf α d false n r) :
    gibbs (T.centre n) β (Zᴴ * step T β n r X) =
      (1/2:ℂ) * (gibbs (T.centre n) β (Zᴴ * X) +
        gibbs (T.centre n) β (Zᴴ * advanceCut R n X)) := by
  rw [step,test_project _ _ _ _ _ hz,halfSum,Matrix.mul_smul,Matrix.mul_add,
    gibbs_smul,gibbs_add]

/-- The coefficient of the incoming tail is exactly one before averaging. -/
lemma step_tail (h : T.FixedEnds) (hB : T.B ≤ B) (hm : 1 ≤ m) (hmn : m ≤ edges n)
    (hmr : m ≤ r) (X : Joint α d (edges n+1)) :
    T.rms β n (rest T β n m (step T β n r X)) ≤
      1/2 * (T.rms β n (rest T β n m X) +
        (T.rms β n (advanceCut R n (rest T β n (m+1) X)) +
         peelCost η β B * (1/2)^m * T.rms β n (advanceCut R n (project T β n (m+1) X)))) := by
  have hp := peel_pos η β B
  apply rest_test_bound hmr (step_mem _ _ _ _ _)
  · exact mul_nonneg (by norm_num) (add_nonneg (T.rms_nonneg _ _ _)
      (add_nonneg (T.rms_nonneg _ _ _) (mul_nonneg (by positivity) (T.rms_nonneg _ _ _))))
  intro Z hz ho
  rw [step_pair _ _ _ hz,norm_mul,norm_div,norm_one,Complex.norm_ofNat,
    mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (ho.bound X) (forward_bound h hB hm hmn hz.1 ho X))) (by norm_num)

end HalfLine

end Kpz.ThermalPressure

