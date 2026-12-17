import Kpz.YangianBoundary.OneChange

/-!
# Stability against arbitrary changes in the distant environment

Changing one summand at a time gives a summable geometric cost, so
no factor depending on the size of the perturbed region is necessary.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

namespace FiniteRange

variable {d n w g a b : ℕ} [NeZero d] {K C ρ : ℝ}
    {A B : Fin n → Obs d n} {X : Obs d n}

omit [NeZero d] in
lemma update (hA : FiniteRange A w K) (hB : FiniteRange B w K) (i : Fin n) :
    FiniteRange (Function.update A i (B i)) w K := by
  refine ⟨hA.positive,hA.nonneg,?_,?_,?_,?_⟩
  all_goals
    intro j
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      first | exact hB.herm _ | exact hB.norm _ | exact hB.before _ | exact hB.after _
    · rw [Function.update_of_ne he]
      first | exact hA.herm _ | exact hA.norm _ | exact hA.before _ | exact hA.after _

omit [NeZero d] in
lemma telescope (h :
    ∀ {A B : Fin n → Obs d n}, FiniteRange A w K → FiniteRange B w K →
      ∀ {p g : ℕ}, p ≤ n → Agree p w A B → Far p g X →
      ‖gibbs (∑ i, A i) 1 X - gibbs (∑ i, B i) 1 X‖ ≤ C * ρ^g * ‖X‖)
    (hA : FiniteRange A w K) (hB : FiniteRange B w K)
    (s : Finset (Fin n)) (f : Fin n → ℕ) (he : ∀ i ∉ s, A i = B i)
    (hf : ∀ i ∈ s, Far i.val (g + f i) X) :
    ‖gibbs (∑ i, A i) 1 X - gibbs (∑ i, B i) 1 X‖ ≤
      ∑ i ∈ s, C * ρ^(g + f i) * ‖X‖ := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have he' : A = B := funext fun i => he i (by simp)
    simp [he']
  | @insert i s hi ih =>
    let F := Function.update A i (B i)
    have hF : FiniteRange F w K := update hA hB i
    have e : Agree i.val w A F := by
      intro j hj
      have hne : j ≠ i := by
        intro he'
        subst j
        rw [mem_box] at hj
        have := hA.positive
        omega
      exact (Function.update_of_ne hne ..).symm
    have h' : ∀ j ∉ s, F j = B j := by
      intro j hj
      by_cases he' : j = i
      · subst j
        exact Function.update_self ..
      · rw [show F j = A j from Function.update_of_ne he' ..]
        exact he _ (by simp [he',hj])
    rw [sum_insert hi]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (gibbs (∑ j,F j) 1 X) _).trans
      (add_le_add (h hA hF i.isLt.le e (hf _ (mem_insert_self ..)))
        (ih hF h' (fun j hj => hf j (mem_insert_of_mem hj))))

omit [NeZero d] in
lemma sum_cost (hc : 0 < C) (hp : 0 < ρ) (hr : ρ < 1)
    (s : Finset (Fin n)) (f : Fin n → ℕ) (hi : Set.InjOn f s) :
    ∑ i ∈ s, C * ρ^(g+f i) * ‖X‖ ≤ C * (1-ρ)⁻¹ * ρ^g * ‖X‖ := by
  have hs := (summable_geometric_of_lt_one hp.le hr).sum_le_tsum
      (s.image f) (fun _ _ => pow_nonneg hp.le _)
  rw [tsum_geometric_of_lt_one hp.le hr, sum_image hi] at hs
  simp only [pow_add,← Finset.sum_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le g)) hc.le)
    (norm_nonneg X)).trans_eq (by ring)

omit [NeZero d] in
theorem environment (hw : 1 ≤ w) (hk : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {d n : ℕ} [NeZero d] {A B : Fin n → Obs d n}, FiniteRange A w K →
      FiniteRange B w K → ∀ {a b : ℕ} {X : Obs d n}, a ≤ b →
      (Before a X ∧ (∀ i : Fin n, i.val < b → A i = B i)) ∨
      (After b X ∧ b ≤ n ∧ (∀ i : Fin n, a ≤ i.val → A i = B i)) →
      ‖gibbs (∑ i, A i) 1 X - gibbs (∑ i, B i) 1 X‖ ≤ C * ρ^(b-a) * ‖X‖ := by
  obtain ⟨C,ρ,hc,hp,hr,h⟩ := one_change hw hk
  have hm : 0 < 1-ρ := sub_pos.mpr hr
  refine ⟨C * (1-ρ)⁻¹,ρ,by positivity,hp,hr,?_⟩
  intro d n _ A B hA hB a b X hab hx
  rcases hx with ⟨hx,he⟩|⟨hx,hb,he⟩
  · let s := univ.filter (fun i : Fin n => b ≤ i.val)
    let f := fun i : Fin n => i.val-b
    have he' : ∀ i ∉ s, A i = B i := by
      intro i hi
      simp [s] at hi
      exact he i hi
    have hf : ∀ i ∈ s, Far i.val (b-a+f i) X := by
      intro i hi
      simp [s] at hi
      exact Or.inl ⟨a,hx,by unfold f; omega⟩
    refine (telescope (fun {_ _} hA hB {_ _} hu e x => h hA hB hu e x) hA hB s f he' hf).trans
      (sum_cost hc hp hr s f ?_)
    intro i hi j hj hij
    simp [s] at hi hj
    unfold f at hij
    exact Fin.ext (by omega)
  · let s := univ.filter (fun i : Fin n => i.val < a)
    let f := fun i : Fin n => a-i.val
    have he' : ∀ i ∉ s, A i = B i := by
      intro i hi
      simp [s] at hi
      exact he i hi
    have hf : ∀ i ∈ s, Far i.val (b-a+f i) X := by
      intro i hi
      simp [s] at hi
      exact Or.inr ⟨b,hx,by unfold f; omega,hb⟩
    refine (telescope (fun {_ _} hA hB {_ _} hu e x => h hA hB hu e x) hA hB s f he' hf).trans
      (sum_cost hc hp hr s f ?_)
    intro i hi j hj hij
    simp [s] at hi hj
    unfold f at hij
    exact Fin.ext (by omega)

end FiniteRange
end Kpz.ThermalState
