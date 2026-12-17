import Kpz.ThermalPressure.LazySupport

/-!
# Finite conditional projections and their truncation error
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

section

variable (T : Train η R) (β : ℝ) (n r : ℕ)
variable {X Y : Joint α d (edges n+1)}
/-- Orthogonal projection for the Gibbs inner product on the cut interval. -/
def project (X : Joint α d (edges n+1)) : Joint α d (edges n+1) :=
  (thermal_project (localHalf α d false n r) (T.centre_herm n) β X).choose

def rest (X : Joint α d (edges n+1)) : Joint α d (edges n+1) :=
  X - project T β n r X

lemma project_mem (X : Joint α d (edges n+1)) :
    project T β n r X ∈ localHalf α d false n r :=
  (thermal_project _ (T.centre_herm n) β X).choose_spec.1

lemma project_le (X : Joint α d (edges n+1)) :
    T.rms β n (project T β n r X) ≤ T.rms β n X :=
  (thermal_project _ (T.centre_herm n) β X).choose_spec.2.1

lemma rest_le (X : Joint α d (edges n+1)) :
    T.rms β n (rest T β n r X) ≤ T.rms β n X :=
  (thermal_project _ (T.centre_herm n) β X).choose_spec.2.2.1

lemma test_rest (X : Joint α d (edges n+1)) (hy : Y ∈ localHalf α d false n r) :
    gibbs (T.centre n) β (Yᴴ * rest T β n r X) = 0 :=
  (thermal_project _ (T.centre_herm n) β X).choose_spec.2.2.2 Y hy

lemma rest_test (X : Joint α d (edges n+1)) (hy : Y ∈ localHalf α d false n r) :
    gibbs (T.centre n) β ((rest T β n r X)ᴴ * Y) = 0 := by
  apply norm_eq_zero.mp
  rw [Train.swap_gibbs_norm,test_rest _ _ _ _ _ hy,norm_zero]

lemma test_project (X : Joint α d (edges n+1)) (hy : Y ∈ localHalf α d false n r) :
    gibbs (T.centre n) β (Yᴴ * project T β n r X) =
      gibbs (T.centre n) β (Yᴴ * X) := by
  have h := test_rest T β n r X hy
  rw [rest,Matrix.mul_sub,gibbs_sub,sub_eq_zero] at h
  exact h.symm

lemma rest_self (X : Joint α d (edges n+1)) :
    gibbs (T.centre n) β ((rest T β n r X)ᴴ * rest T β n r X) =
      gibbs (T.centre n) β ((rest T β n r X)ᴴ * X) := by
  conv_lhs => arg 3; arg 2; rw [rest]
  rw [Matrix.mul_sub,gibbs_sub,rest_test _ _ _ _ _ (project_mem _ _ _ _ _),sub_zero]

lemma rest_eq (hx : X ∈ localHalf α d false n r) :
    T.rms β n (rest T β n r X) = 0 := by
  apply sq_eq_zero_iff.mp
  rw [T.rms_sq,rest_self,rest_test _ _ _ _ _ hx,Complex.zero_re]

end

def peelCost (η : Bond d) (β B : ℝ) := sliceCost η β B 2

lemma peel_pos (η : Bond d) (β B : ℝ) : 0 < peelCost η β B :=
  sliceCost_pos η β B 2 (by norm_num)

/-- The small-radius projection of a two-sided local observable
already solves the full half-line projection problem up to the
exponential localization estimate for thermal inner products. -/
lemma near_cut (h : T.FixedEnds) (hB : T.B ≤ B) (hr : 1 ≤ r) (hrn : r ≤ edges n)
    (hx : Middle n r X) :
    T.TestBound β false (rest T β n r X)
      (peelCost η β B * (1/2)^r * T.rms β n X) := by
  have ht := h.test_zero_local β hB (q:=2) le_rfl hr hrn
    (hx.sub (project_mem T β n r X).2) (b:=false)
    (fun _ ha => test_rest T β n r X ha)
  exact ht.mono (mul_le_mul_of_nonneg_left (rest_le _ _ _ _ _)
    (mul_nonneg (peel_pos _ _ _).le (by positivity)))

end HalfLine

end Kpz.ThermalPressure

