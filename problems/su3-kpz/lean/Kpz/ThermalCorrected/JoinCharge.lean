import Kpz.ThermalCorrected.MeasuredJoin

/-!
# Conservation and support of spin in a row of local quotients

Each step is a quotient of two short-interval matrices. If those
matrices commute with total spin and with the spins outside their
interval, the product has the same properties. At a cut the exact
join can therefore see only the spin in its support.
-/

noncomputable section

open Kpz.ThermalState Kpz.Yangian.Corrected.Window
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {l k n e : ℕ} {ε : ℝ}

open Finset

variable {T : M ι} {S : ℕ → M ι} {U : Steps (M ι)} {m : ℕ}

lemma inverse_commute {V : unitary (M ι)} {X : M ι} (h : Commute (V:M ι) X) :
    Commute ((V⁻¹ : unitary (M ι)) : M ι) X := by
  have hh := conjugate_mul V⁻¹ X
  rw [fixed_inverse h] at hh
  exact hh.symm

/-- Only the spin at the register and inside the interval is acted on. -/
structure ConservesAt (U : Steps (M ι)) (T : M ι) (S : ℕ → M ι) : Prop where
  total : ∀ l n, l ≤ n → Commute (U l n:M ι) (T + ∑ j ∈ Ico l n, S j)
  exterior : ∀ l n, l ≤ n → ∀ j, j < l ∨ n ≤ j → Commute (U l n:M ι) (S j)

namespace ConservesAt

variable (h : ConservesAt U T S)
include h

lemma extend (hl : l ≤ m) (hm : m ≤ k) (hk : k ≤ n) :
    Commute (U m k:M ι) (T + ∑ j ∈ Ico l n, S j) := by
  have he : T + ∑ j ∈ Ico l n, S j =
      T + (∑ j ∈ Ico m k, S j) + (∑ j ∈ Ico l m, S j) + (∑ j ∈ Ico k n, S j) := by
    rw [← sum_Ico_consecutive S hl (hm.trans hk),← sum_Ico_consecutive S hm hk]
    abel
  rw [he]
  refine ((h.total m k hm).add_right ?_).add_right ?_
  · exact Commute.sum_right _ _ _ fun i hi => h.exterior _ _ hm i (.inl (mem_Ico.mp hi).2)
  · exact Commute.sum_right _ _ _ fun i hi => h.exterior _ _ hm i (.inr (mem_Ico.mp hi).1)

lemma truncated (e : ℕ) : ConservesAt (row (truncate U e)) T S where
  total a b _ := by
    apply product_commute
    intro j hj hj'
    unfold truncate quotient
    exact (h.extend (le_max_left _ _) (by omega) hj').mul_left
      (inverse_commute (h.extend (le_max_left _ _) (by omega) hj'.le))
  exterior a b _ k hk := by
    apply product_commute
    intro j hj hj'
    unfold truncate quotient
    exact (h.exterior _ _ (by omega) _ (by omega)).mul_left
      (inverse_commute (h.exterior _ _ (by omega) _ (by omega)))

lemma split (e : ℕ) (hl : l ≤ k) (hk : k ≤ n) :
    carried (row (truncate U e) l n) (T + ∑ j ∈ Ico l k, S j) (∑ j ∈ Ico l k, S j) =
      conjugate (row (truncate U e) l k)⁻¹
        (T + ((∑ j ∈ Ico l k, S j) -
          conjugate (join (truncate U e) l k n)⁻¹ (∑ j ∈ Ico l k, S j))) := by
  apply measured ((h.truncated e).total _ _ hl)
  exact Commute.sum_right _ _ _ fun j hj =>
    (h.truncated e).exterior _ _ hk _ (.inl (mem_Ico.mp hj).2)


lemma join_support (hl : l+e ≤ k) (hk : k+e ≤ n) {j : ℕ}
    (hj : j < k-e ∨ k+e ≤ j) :
    Commute (join (truncate U e) l k n:M ι) (S j) := by
  rw [(local_truncate U e).join_exact (by omega : l ≤ k-e) (by omega) hk,join]
  have hu := (h.truncated e).exterior
  exact ((inverse_commute (hu _ _ (by omega) _ (by omega))).mul_left
    (hu _ _ (by omega) _ (by omega))).mul_left
      (inverse_commute (hu _ _ (by omega) _ (by omega)))

/-- The correction depends only on the e measured spins just
before the cut. Its norm has no dependence on the full length. -/
lemma estimate {B b : ℝ} (hw : Consistent U e ε) (he : 0 ≤ ε)
    (hj : ∀ a k, a+e=k →
      ‖(U a (k+e):M ι)-(U k (k+e):M ι)*U a k‖ ≤ b)
    (hs : ∀ i, ‖S i‖ ≤ B) (hl : l+e ≤ k) (hk : k+e ≤ n) :
    ‖(∑ j ∈ Ico l k, S j) -
       conjugate (join (truncate U e) l k n)⁻¹ (∑ j ∈ Ico l k, S j)‖ ≤
       2*(b+(6*(e:ℝ)+3)*ε)*((e:ℝ)*B) := by
  have hf : Commute (join (truncate U e) l k n:M ι)
      ((∑ j ∈ Ico l k, S j) - ∑ j ∈ Ico (k-e) k, S j) := by
    rw [← sum_Ico_consecutive S (by omega : l ≤ k-e) (by omega),add_sub_cancel_right]
    exact Commute.sum_right _ _ _ fun j hj =>
      h.join_support hl hk (.inl (mem_Ico.mp hj).2)
  refine (measured_bound hw he hj hl hk hf).trans ?_
  have hb := (norm_nonneg _).trans (hj 0 e (by simp))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le_of_le _ (n:=fun _ => B) (fun i _ => hs i)).trans_eq ?_
  simp [Nat.card_Ico,show k-(k-e) = e by omega]

end ConservesAt

end Kpz.ThermalTransport.FiniteRow

