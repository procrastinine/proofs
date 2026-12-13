module

public import Mbl.Heisenberg.Thermal.ComplexField

/-!
# Complex continuation of the finite-volume response

In a common complex disk the response grows at most linearly with the
size of the system. On the real diameter it converges uniformly faster
than each inverse power of the size. These two estimates will imply
analyticity of the infinite-volume function.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset NormedSpace Filter
open scoped Matrix.Norms.L2Operator Topology

variable {Λ : Finset ℤ} {W β B : ℝ} {ω : ℤ → ℝ} {i : ℤ} {z : ℂ}

lemma H_update (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (i : ℤ) (t : ℝ) :
    H Λ W (Function.update ω i (ω i + t)) =
      H Λ W ω + (W*t/2) • Z Λ i := by
  rw [← sub_eq_iff_eq_add',H,H,← sum_sub_distrib,Finset.sum_eq_single i]
  · rw [Function.update_self,add_sub_add_left_eq_sub,Complex.coe_smul,
      Complex.coe_smul,← sub_smul,show W * (ω i + t) / 2 - W * ω i / 2 = W*t/2 by ring]
  · intro k _ hk
    rw [Function.update_of_ne hk,sub_self]
  · intro hi
    simp [Z,hi]

lemma expectation_real (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (i : ℤ)
    (A : Op Λ) (t : ℝ) :
    expectation (β • H Λ W ω) (siteDirection Λ W β i) A t =
      gibbs (H Λ W (Function.update ω i (ω i + t))) β A := by
  rw [expectation,perturbed,siteDirection,gibbs,H_update,Complex.coe_smul,smul_smul,
    neg_smul,smul_add,smul_smul,show t * (β * W / 2) = β * (W * t / 2) by ring]

def fieldResponse (n : ℕ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (i : ℤ) (z : ℂ) :=
  let Λ := box n
  let e := expectation (β • H Λ W ω) (siteDirection Λ W β i)
  let Q := charge Λ Λ
  e (Q * Z Λ 0) z - e (Z Λ 0) z * e Q z

theorem fieldResponse_real (n : ℕ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (i : ℤ) (t : ℝ) :
    fieldResponse n W ω β i t =
      (totalResponse (box n) W (Function.update ω i (ω i + t)) β : ℂ) := by
  have hQ := left_selfAdjoint (box n) n
  have hZ := Z_selfAdjoint (box n) 0
  have ht : IsSelfAdjoint (left (box n) n * Z (box n) 0) := by
    rw [isSelfAdjoint_iff,star_mul,hQ.star_eq,hZ.star_eq,(Z_commute_left _ _ _).eq]
  have hG := H_selfAdjoint (box n) W (Function.update ω i (ω i + t))
  simp only [fieldResponse,expectation_real,totalResponse,response_expand,charge_box,
    Complex.ofReal_sub,Complex.ofReal_mul,gibbs_real hG β hQ,gibbs_real hG β hZ,
    gibbs_real hG β ht]

theorem fieldResponse_bound (W β : ℝ) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ {ω : ℤ → ℝ} {i : ℤ} {z : ℂ}, (∀ k, |ω k| ≤ B) → ‖z‖ ≤ R →
      ∀ n : ℕ, DifferentiableAt ℂ (fieldResponse n W ω β i) z ∧
        ‖fieldResponse n W ω β i z‖ ≤ 12 * (2*(n:ℝ)+1) := by
  obtain ⟨R,hR,hr⟩ := site_radius W β hB
  refine ⟨R,hR,?_⟩
  intro ω i z hω hz n
  obtain ⟨hne,hn⟩ := hr (Λ := box n) (i := i) hω hz
  have hh := expectation_diff hne
  let Λ := box n
  let Q := charge Λ Λ
  have hQ : ‖Q‖ ≤ 2*(n:ℝ)+1 := by
    simpa only [box_card,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
      charge_norm (box n) (box n)
  have hZ := Z_norm_le Λ 0
  have ht := (norm_mul_le Q (Z Λ 0)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hZ).trans hQ)
  constructor
  · exact (hh (Q * Z Λ 0)).sub ((hh (Z Λ 0)).mul (hh Q))
  · have h₁ := (hn _).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
    have h₂ := (hn _).trans (mul_le_mul_of_nonneg_left hZ (by norm_num))
    have h₃ := (hn _).trans (mul_le_mul_of_nonneg_left hQ (by norm_num))
    exact (norm_sub_le _ _).trans ((add_le_add h₁
      ((norm_mul_le _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) (by norm_num)))).trans_eq
      (by ring))

lemma update_bound {t R : ℝ} (hω : ∀ k, |ω k| ≤ B) (ht : |t| ≤ R) (i k : ℤ) :
    |Function.update ω i (ω i + t) k| ≤ B + R := by
  by_cases h : k = i
  · rw [h,Function.update_self]
    exact (abs_add_le _ _).trans (add_le_add (hω i) ht)
  rw [Function.update_of_ne h]
  exact (hω k).trans (le_add_of_nonneg_right ((abs_nonneg _).trans ht))

theorem site_approximants (W β : ℝ) (hB : 0 ≤ B) (hω : ∀ k, |ω k| ≤ B) (i : ℤ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ n : ℕ, let f := fieldResponse (3*n+3) W ω β i
        (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ C * (n+1)) ∧
        (∀ t : ℝ, |t| ≤ R →
          ‖f t - (susceptibility W (Function.update ω i (ω i + t)) β : ℂ)‖ ≤
            C / ((n:ℝ)+1)^5) := by
  obtain ⟨R,hR,hr⟩ := fieldResponse_bound W β hB
  obtain ⟨D,hD,hd⟩ := susceptibility_estimate W β (add_nonneg hB hR.le)
    (by norm_num : 0 < 5)
  refine ⟨R,D+84,hR,by positivity,fun n => ⟨fun z hz => ?_,fun t ht => ?_⟩⟩
  · obtain ⟨h₁,h₂⟩ := hr (i := i) hω hz (3*n+3)
    refine ⟨h₁,h₂.trans ?_⟩
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [fieldResponse_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_sub_comm]
    exact (hd (update_bound hω ht i) le_rfl).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity))

end Mbl.Heisenberg.Thermal
