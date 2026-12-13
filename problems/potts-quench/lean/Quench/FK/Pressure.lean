module

public import Quench.FK.Fuse
public import Quench.FK.Magnetization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A magnetic pressure estimate for boundary influence

Wire a finite set of sites and leave its common colour unrestricted.
The average connection to this set is a spin correlation. Its
exponential cost is bounded by the free Laplace transforms and the
number of imposed equalities, in any finite ferromagnetic network.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Model

open Real Potts
variable {V E C I : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (P : Model V E) (r : Setoid V) (T : Finset E)

theorem spinTotal_add (F G : (V → C) → ℝ) :
    P.spinTotal r T (fun c => F c + G c) = P.spinTotal r T F + P.spinTotal r T G := by
  simp only [spinTotal,colour_quotient,mul_add,sum_add_distrib]

theorem spinTotal_shift (hq : P.q = Potts.q C) (F : (V → C) → ℝ) :
    P.spinTotal r T (fun c => F c - P.spinMean r T F + 1) = P.Z r T := by
  rw [P.spinTotal_add,P.spin_sum_sub,P.spin_partition _ _ hq]
  have he : P.spinTotal r T (fun _ : V → C => P.spinMean r T F) = P.spinTotal r T F := by
    have h := P.spin_sum_mul r T (P.spinMean r T F) (fun _ : V → C => 1)
    simp only [mul_one,P.spin_partition _ _ hq,spinMean,div_mul_cancel₀ _ (P.Z_pos r T).ne'] at h
    rw [spinMean,P.spin_partition _ _ hq]
    exact h
  rw [he,sub_self,zero_add]

theorem pressure (hq : P.q = Potts.q C) (F G : (V → C) → ℝ)
    (h : ∀ c, exp (F c) ≤ G c) :
    exp (P.spinMean r T F) * P.Z r T ≤ P.spinTotal ⊥ T G := by
  let a := P.spinMean r T F
  conv_lhs => rw [← P.spinTotal_shift r T hq F,← P.spin_sum_mul]
  rw [spinTotal,spinTotal,colour_eq_bot,colourSum]
  refine sum_le_sum fun c _ => ?_
  have h₁ : exp a * (F c - a + 1) ≤ G c := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (F c-a)) (exp_pos a).le).trans ?_
    rw [← exp_add,add_sub_cancel]
    exact h c
  split
  · exact mul_le_mul_of_nonneg_left h₁ (P.spinWeight_pos T c).le
  exact mul_nonneg (P.spinWeight_pos T c).le ((exp_pos _).le.trans (h c))

variable [Nonempty C] [Fintype I] {f : C → ℝ} {D K t : ℝ} {S : Finset V} {o : V}

theorem reach_pressure (hq : P.q = Potts.q C) (x : I → V) (ho : o ∈ S)
    (hf : ∑ c, f c = 0) (hv : spinVariance f = 1)
    (hK : 0 < K) (habs : ∀ c, |f c| ≤ K)
    (hh : P.spinMean ⊥ T (fun c => exp (∑ i, t * f (c (x i))) +
        exp (∑ i, -t * f (c (x i)))) ≤ exp D) :
    t * ∑ i, P.prob (fuse S) T (o,x i) ≤ K * (S.card * log P.q + D) := by
  let F := fun c : V → C => (t/K) * ∑ i, f (c o) * f (c (x i))
  let G := fun c : V → C => exp (∑ i, t * f (c (x i))) + exp (∑ i, -t * f (c (x i)))
  have h (c : V → C) : exp (F c) ≤ G c := by
    let a := ∑ i, t * f (c (x i))
    have he : F c = (f (c o)/K) * a := by
      unfold F a
      rw [← Finset.mul_sum,← Finset.mul_sum]
      ring
    have h₀ : F c ≤ |a| := by
      refine (le_abs_self _).trans ?_
      rw [he,abs_mul,abs_div,abs_of_pos hK]
      exact mul_le_of_le_one_left (abs_nonneg a) ((div_le_one hK).mpr (habs _))
    change _ ≤ exp a + _
    refine (exp_le_exp.mpr h₀).trans ?_
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos ha,show -a = ∑ i, -t * f (c (x i)) by
      simp only [a,neg_mul,Finset.sum_neg_distrib]]
    exact le_add_of_nonneg_left (exp_pos _).le
  have h₁ : P.spinMean (fuse S) T F = t/K * ∑ i, P.prob (fuse S) T (o,x i) := by
    unfold F
    rw [P.spin_mean_mul,P.spin_mean_sum]
    refine congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
    rw [P.spin_pair _ _ hq o _ f f hf]
    exact (congrArg (· * _) hv).trans (one_mul _)
  have h₂ := P.pressure (fuse S) T hq F G h
  rw [h₁] at h₂
  have h₃ : P.spinTotal ⊥ T G ≤ exp D * P.Z ⊥ T := by
    change P.spinMean ⊥ T G ≤ _ at hh
    rwa [spinMean,P.spin_partition _ _ hq,div_le_iff₀ (P.Z_pos _ _)] at hh
  rw [mul_comm K,← div_le_iff₀ hK,mul_div_right_comm]
  apply exp_le_exp.mp
  apply le_of_mul_le_mul_right _ (P.Z_pos (fuse S) T)
  rw [exp_add,Real.exp_nat_mul,Real.exp_log P.q_pos,mul_comm _ (exp D),mul_assoc]
  exact h₂.trans (h₃.trans (mul_le_mul_of_nonneg_left (P.fuse_cost T ho) (exp_pos _).le))

end Quench.FK.Model
