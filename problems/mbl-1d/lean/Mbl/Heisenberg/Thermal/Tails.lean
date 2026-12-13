module

public import Mbl.Heisenberg.Thermal.Clustering
public import Mbl.Heisenberg.Current

/-!
# Total response outside a box

The sum of the spin responses over an arbitrary subset of the two tails
is uniformly small. In one dimension each successive layer has at most
two sites, so we lose just one inverse power when summing the bound.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {Λ S : Finset ℤ} {W β B D : ℝ} {ω : ℤ → ℝ} {m n j : ℕ}

/-- Number of up spins in the specified set, ignoring sites absent from
the ambient volume. -/
def charge (Λ S : Finset ℤ) : Op Λ := ∑ i ∈ S, number Λ i

lemma charge_supported (Λ S : Finset ℤ) : Supported S (charge Λ S) :=
  Supported.sum _ fun i hi => (number_supported Λ i).mono (singleton_subset_iff.mpr hi)

lemma charge_norm (Λ S : Finset ℤ) : ‖charge Λ S‖ ≤ S.card := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_card_nsmul S (fun i => ‖number Λ i‖) 1 (fun i _ => number_norm_le Λ i)

lemma charge_split (Λ S T : Finset ℤ) :
    charge Λ S = charge Λ (S ∩ T) + charge Λ (S \ T) :=
  (sum_inter_add_sum_sdiff S T _).symm

lemma charge_sub (Λ : Finset ℤ) (h : S ⊆ Λ) :
    charge Λ Λ - charge Λ S = charge Λ (Λ \ S) := (sum_sdiff_eq_sub h).symm

lemma charge_box (n : ℕ) : charge (box n) (box n) = left (box n) n := by
  rw [left_eq_sum,filter_true_of_mem (show ∀ i ∈ box n, i ≤ n from
    fun _ h => (mem_Icc.mp h).2)]
  rfl

lemma box_card (n : ℕ) : (box n).card = 2*n+1 := by
  rw [box,Int.card_Icc]
  omega

private lemma telescope_step (hj : 0 < j) {x : ℝ} (hx : 0 < x) :
    1/(x+1)^(j+1) ≤ 1/x^j - 1/(x+1)^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [le_sub_iff_add_le,pow_succ _ (k+1),pow_succ _ k,pow_succ x]
  have he := pow_le_pow_left₀ hx.le (le_add_of_nonneg_right zero_le_one : x ≤ x+1) k
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right he hx.le))
  field_simp
  linarith

private lemma layer_size {S : Finset ℤ} (hs : S ⊆ box (n+1)) :
    (S \ box n).card ≤ 2 := by
  have ht : S \ box n ⊆ {-(n:ℤ)-1,(n:ℤ)+1} := by
    intro i hi
    have hh := hs (mem_sdiff.mp hi).1
    have hh' := (mem_sdiff.mp hi).2
    simp only [box,mem_Icc,mem_insert,mem_singleton] at hh hh' ⊢
    omega
  refine (card_le_card ht).trans ?_
  simpa using card_insert_le (-(n:ℤ)-1) ({(n:ℤ)+1} : Finset ℤ)

private lemma layer_step (hD : 0 < D) (hj : 0 < j) (n : ℕ) :
    2 * (D / (((n/2:ℕ):ℝ)+1)^(j+1)) ≤
      (2*D*3^(j+1)) * (1/((n:ℝ)+1)^j - 1/((n:ℝ)+1+1)^j) := by
  have hh : (n:ℝ)+1+1 ≤ 3 * (((n/2:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : n+1+1 ≤ 3*(n/2+1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (telescope_step hj (by positivity : (0:ℝ) < n+1)) (by positivity))
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by positivity),mul_assoc (2*D),← mul_pow]
  gcongr

theorem tail_bound (W β : ℝ) (hB : 0 ≤ B) (hj : 0 < j) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Λ S : Finset ℤ} {ω : ℤ → ℝ} {m : ℕ},
      (∀ i, |ω i| ≤ B) → Disjoint (box m) S →
      |(response Λ W ω β (charge Λ S)).re| ≤ D / ((m:ℝ)+1)^j := by
  obtain ⟨D,hD,hd⟩ := response_bound W β hB (j+1)
  let C := 2*D*3^(j+1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro Λ S ω m hω hs
  have h (n : ℕ) (hn : m ≤ n) (T : Finset ℤ) (ht : T ⊆ box n)
      (ht' : Disjoint (box m) T) :
      |(response Λ W ω β (charge Λ T)).re| ≤
        C * (1/((m:ℝ)+1)^j - 1/((n:ℝ)+1)^j) := by
    induction n,hn using Nat.le_induction generalizing T with
    | base =>
      have he : T = ∅ := eq_empty_of_forall_notMem fun i hi =>
        disjoint_left.mp ht' (ht hi) hi
      simp [he,charge]
    | succ n hn ih =>
      have h₁ := ih (T ∩ box n) inter_subset_right (ht'.mono_right inter_subset_left)
      have ho : Outside (box (2*(n/2))) (charge Λ (T \ box n)) :=
        ⟨_,Finset.disjoint_sdiff.mono_left (box_mono (by omega : 2*(n/2) ≤ n)),
          charge_supported _ _⟩
      have hz : ‖charge Λ (T \ box n)‖ ≤ 2 :=
        (charge_norm _ _).trans (by exact_mod_cast layer_size ht)
      have h₂ := (hd hω ho).trans ((mul_le_mul_of_nonneg_right hz (by positivity)).trans
        (layer_step hD hj n))
      rw [charge_split Λ T (box n),map_add,Complex.add_re,Nat.cast_succ]
      refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
      unfold C
      ring
  let n := m + ∑ i ∈ S, i.natAbs
  have hh : S ⊆ box n := by
    intro i hi
    have := single_le_sum (s := S) (f := fun i => i.natAbs)
      (fun _ _ => Nat.zero_le _) hi
    rw [box,mem_Icc]
    unfold n
    omega
  refine (h n (Nat.le_add_right _ _) S hh hs).trans ?_
  rw [← mul_one_div C]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc.le

end Mbl.Heisenberg.Thermal
