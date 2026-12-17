import Kpz.ThermalTransport.DifferenceMass

/-!
# Solving the mixed difference recurrence

Every selected site gives a power of the effective small parameter.
Every additional partial trace gives one more. The same induction
allows for either a fixed contraction rate or a per-step loss chosen
as the inverse of the total number of sweeps.
-/

noncomputable section
open Finset Real

namespace Kpz.ThermalTransport.Difference

variable {ι : Type*} [DecidableEq ι]
    {x δ θ μ M b : ℝ} {S U A L : Finset ι} {k : ℕ}
    {f : Finset ι → Finset ι → ℕ → ℝ}

theorem off_term (hA : A ⊆ S) (hL : L ⊆ U \ A) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ b*x) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hf : f (S \ A) (U \ (A ∪ L)) k ≤
      M * b^((S \ A).card + (U \ (A ∪ L)).card)) :
    μ^(A.card+L.card+(A ∩ U).card) * f (S \ A) (U \ (A ∪ L)) k ≤
      M * b^(S.card + U.card) * x^(A.card+L.card) := by
  let e := A.card+L.card+(A ∩ U).card
  let e' := (S \ A).card + (U \ (A ∪ L)).card
  calc
    _ ≤ (b*x)^e * (M*b^e') :=
      (mul_le_mul_of_nonneg_left hf (pow_nonneg hμ _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ hμ' _) (by positivity))
    _ = M*b^(S.card+U.card)*x^e := by
      rw [mul_pow,← cardinal hA hL,pow_add _ (A.card+L.card+(A ∩ U).card)]
      change b^e*x^e*(M*b^e') = M*(b^e*b^e')*x^e
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx hx' (by unfold e; omega)) (by positivity)

theorem step_bound (hU : U ⊆ S) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hh : 4*S.card*x ≤ δ)
    (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (hμ' : μ ≤ b*x) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hf : ∀ T ⊆ S, ∀ W ⊆ T, f T W k ≤ M*b^(T.card+W.card)) :
    diffStep θ μ f S U k ≤ (θ+δ) * (M*b^(S.card+U.card)) := by
  let F := M*b^(S.card+U.card)
  have hF : 0 ≤ F := by unfold F; positivity
  rw [diffStep,add_mul,mul_comm δ]
  refine add_le_add (mul_le_mul_of_nonneg_left (hf S (by simp) U hU) hθ)
    (le_trans ?_ (mul_le_mul_of_nonneg_left (reserve hU hx hδ hd hh) hF))
  rw [Finset.mul_sum]
  refine sum_le_sum fun A hA => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun L hL => ?_
  by_cases ha : A = ∅ ∧ L = ∅
  · simp only [ite_eq_left ha,mul_zero,le_refl]
  rw [ite_eq_right ha,ite_eq_right ha]
  have h : U \ (A ∪ L) ⊆ S \ A := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hU hi,fun ha => hj (mem_union_left _ ha)⟩
  exact off_term (mem_powerset.mp hA) (mem_powerset.mp hL) hx hx' hμ hμ' hb hM
    (hf _ sdiff_subset _ h)

theorem iterate (hU : U ⊆ S) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hh : 4*S.card*x ≤ δ)
    (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (hμ' : μ ≤ b*x) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (h₀ : ∀ T ⊆ S, ∀ W ⊆ T, f T W 0 ≤ M*b^(T.card+W.card))
    (hf : ∀ T ⊆ S, ∀ W ⊆ T, ∀ j < k, f T W (j+1) ≤ diffStep θ μ f T W j) :
    f S U k ≤ (M*(θ+δ)^k)*b^(S.card+U.card) := by
  induction k generalizing S U with
  | zero => simpa using h₀ S (by simp) U hU
  | succ k ih =>
    refine (hf S (by simp) U hU k (by omega)).trans ?_
    rw [show (M*(θ+δ)^(k+1))*b^(S.card+U.card) =
      (θ+δ)*(M*(θ+δ)^k*b^(S.card+U.card)) by ring]
    refine step_bound hU hx hx' hδ hd hh hθ hμ hμ' hb (by positivity) ?_
    intro T hT W hW
    exact ih hW ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hT) (by norm_num)) hx).trans hh)
      (fun t ht => h₀ t (ht.trans hT)) (fun t ht w hw j hj =>
        hf t (ht.trans hT) w hw j (by omega))

end Kpz.ThermalTransport.Difference
