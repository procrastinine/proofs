import Kpz.YangianCorrected.PassageBounds

/-!
# A dimension independent estimate for the doublet coefficient actions

A fixed upper bound on local spin size and correction strength suffices
even when the physical interval is represented on a much larger space.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

lemma twist_size {A : Type*} [NormedRing A] {q p : Triple A} {Q P : ℝ}
    (hq : ∀ a, ‖q a‖ ≤ Q) (hp : ∀ a, ‖p a‖ ≤ P) (a : Axis) :
    ‖twist q p a‖ ≤ 4 * Q * P := by
  have h₁ : 0 ≤ Q := (norm_nonneg _).trans (hq e)
  have h₂ : 0 ≤ P := (norm_nonneg _).trans (hp e)
  have he (i j k l : Axis) : ‖q i * p j - q k * p l‖ ≤ 2 * Q * P :=
    (norm_sub_le ..).trans ((add_le_add
      ((norm_mul_le ..).trans (mul_le_mul (hq _) (hp _) (norm_nonneg _) h₁))
      ((norm_mul_le ..).trans (mul_le_mul (hq _) (hp _) (norm_nonneg _) h₁))).trans_eq (by ring))
  cases a with
  | e | f => exact (he ..).trans (by gcongr; norm_num)
  | h =>
    rw [twist,two_mul]
    exact (norm_add_le ..).trans ((add_le_add (he ..) (he ..)).trans_eq (by ring))

namespace Fundamental
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

lemma spin_size (a : Axis) : ‖flatten (α:=α) (T a)‖ ≤ 4 := by
  have h (i k : Fin 2) : ‖entry i k (flatten (α:=α) (T a))‖ ≤ 1 := by
    rw [flatten_entry]
    cases a <;> fin_cases i <;> fin_cases k <;> simp [T]
  rw [entries (flatten (α:=α) (T a))]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => (norm_mul_le ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((norm_register _).trans (h _ _))))).trans ?_)
  exact (sum_le_sum fun i _ => (norm_siteHom _ _).trans (norm_eu_le _ _)).trans_eq (by simp)

lemma weight_size (i k : Fin 2) : ‖weight i k * (2:ℂ)⁻¹‖ ≤ 1 := by
  fin_cases i <;> fin_cases k <;> norm_num [weight,norm_mul]

variable {q j : Triple (Mat α)} {Q P : ℝ}

omit [Nonempty α] in
lemma level_size (hj : ∀ a, ‖j a‖ ≤ P) (a : Axis) :
    ‖flatten (lift j a)‖ ≤ P := by
  rw [lift,flatten_scalar]
  exact (norm_register _).trans (hj a)

lemma cross_size (hq : ∀ a, ‖q a‖ ≤ Q) (a : Axis) :
    ‖flatten (twist T (lift q) a)‖ ≤ 16 * Q := by
  have he : flatten (twist T (lift q) a) =
      twist (fun a => flatten (α:=α) (T a)) (fun a => flatten (lift q a)) a := by
    cases a <;> simp [twist,two_mul]
  rw [he]
  exact (twist_size spin_size (level_size hq) a).trans_eq (by ring)

lemma action_size (hq : ∀ a, ‖q a‖ ≤ Q) (hj : ∀ a, ‖j a‖ ≤ P) (i k : Fin 2) :
    ‖coefficientAction (minus q (-j)) i k‖ + ‖coefficientAction (plus q (-j)) i k‖ ≤
      2 * (P + 16*Q) := by
  have hv : ∀ a, ‖-j a‖ ≤ P := fun a => by rw [norm_neg]; exact hj a
  rw [two_mul]
  simp only [coefficientAction,minus,plus,Pi.sub_apply,Pi.add_apply,map_add,map_sub,norm_smul]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (weight_size i k)).trans ?_)
    ((mul_le_of_le_one_left (norm_nonneg _) (weight_size i k)).trans ?_)
  · exact (norm_sub_le ..).trans (add_le_add (level_size (j:=-j) hv _) (cross_size hq _))
  · exact (norm_add_le ..).trans (add_le_add (level_size (j:=-j) hv _) (cross_size hq _))

variable {ι : Type} {s : Finset ι} {W : ι → Triple (Mat α)} {J : ℝ}

lemma scaleCost_le_uniform (hq : ∀ a, ‖q a‖ ≤ Q) (hj : ∀ a, ‖j a‖ ≤ P)
    (hw : ∀ a, ∑ u ∈ s, ‖W u a‖ ≤ J) :
    scaleCost q j s W ≤ 4 * (2 * (P + 16*Q) + 2*J) := by
  have h (i k : Fin 2) :
      actionCost q j s W i k ≤ 2 * (P + 16*Q) + 2*J := by
    unfold actionCost
    refine add_le_add (action_size hq hj i k) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine le_trans ?_ (hw (direction i k))
    refine sum_le_sum fun u _ => ?_
    change ‖coefficientAction (lift (W u)) i k‖ ≤ _
    rw [coefficientAction,norm_smul,lift,flatten_scalar]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_size i k)).trans (norm_register _)
  refine (sum_le_sum fun i _ => sum_le_sum fun k _ => h i k).trans_eq ?_
  simp
  ring

end Fundamental
end Kpz.Yangian.Corrected
