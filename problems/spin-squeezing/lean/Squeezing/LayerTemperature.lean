module

public import Squeezing.LayerEnergyLimit

@[expose] public section

/-!
# Changing temperature at a common energy match

Symmetric relative entropy gives a signed bound on the total variation
of two Gibbs laws of the same Hamiltonian. Hence the vanishing change
of temperature costs $o(1)$ when the corresponding difference in total
energy stays bounded.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter QuarticThermal.Distance
open scoped Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem law_gap (E : ι → ℝ) (β γ : ℝ) :
    distance (law E β) (law E γ)^2 ≤
      2 * (γ-β) * (avg (boltzmann E β) E - avg (boltzmann E γ) E) := by
  let D i := law E β i - law E γ i
  let f i := if 0 ≤ D i then (1:ℝ) else -1
  have hf (i : ι) : |f i| ≤ 1 := by unfold f; split_ifs <;> norm_num
  have h := symm_entropy (law_pos E β) (law_pos E γ) (sum_law E β) (sum_law E γ) hf
  have h₁ (i : ι) : (law E β i - law E γ i)*f i = |law E β i - law E γ i| := by
    change D i * f i = |D i|
    unfold f
    split_ifs with ht
    · rw [abs_of_nonneg ht,mul_one]
    · rw [abs_of_neg (lt_of_not_ge ht),mul_neg_one]
  have he (i : ι) :
      (law E β i-law E γ i)*(Real.log (law E β i)-Real.log (law E γ i)) =
        (γ-β)*((law E β i-law E γ i)*E i) +
        (Real.log (partition E γ)-Real.log (partition E β))*(law E β i-law E γ i) := by
    rw [log_law,log_law]
    ring
  simp_rw [h₁,he] at h
  rw [one_pow,mul_one,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,diff_avg,
    Finset.sum_sub_distrib,sum_law,sum_law,sub_self,mul_zero,add_zero,←mul_assoc] at h
  exact h

theorem law_strict (E : ι → ℝ) {a b : ℝ}
    (h : avg (boltzmann E a) E ≠ avg (boltzmann E b) E) :
    StrictAnti (fun t => avg (boltzmann E t) E) := by
  intro β γ ht
  have he : distance (law E β) (law E γ) ≠ 0 := by
    intro h0
    have he (i : ι) : law E β i = law E γ i := by
      have hu : |law E β i-law E γ i| ≤ distance (law E β) (law E γ) :=
        Finset.single_le_sum (f:=fun j => |law E β j-law E γ j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (hu.trans_eq h0))
    have hc (i : ι) : E i = (Real.log (partition E β) - Real.log (partition E γ))/(γ-β) := by
      have hs := congrArg Real.log (he i)
      rw [log_law,log_law] at hs
      rw [eq_div_iff (sub_pos.mpr ht).ne']
      linarith
    apply h
    rw [←sub_eq_zero,←diff_avg]
    simp_rw [show ∀ i, (law E a i-law E b i)*E i =
      (law E a i-law E b i)*((Real.log (partition E β)-Real.log (partition E γ))/(γ-β))
      from fun i => congrArg ((law E a i-law E b i)*·) (hc i)]
    rw [←Finset.sum_mul,Finset.sum_sub_distrib,sum_law,sum_law,sub_self,zero_mul]
  exact sub_pos.mp (pos_of_mul_pos_right
    ((sq_pos_of_ne_zero he).trans_le (law_gap E β γ))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.le)))

theorem law_continuous (E : ι → ℝ) : Continuous (fun t => avg (boltzmann E t) E) := by
  unfold avg
  apply Continuous.div
  · unfold boltzmann
    fun_prop
  · unfold boltzmann
    fun_prop
  · exact fun t => (partition_pos E t).ne'

variable {n : ℕ} {β κ J m : ℝ} {A B : ℕ → ℝ}

namespace Form

variable (F : Form)

theorem measured_change (n : ℕ) (J κ α γ : ℝ) :
    distance (F.measured n (α*J) κ α) (F.measured n (γ*J) κ γ) ≤
      distance (F.probability n J κ α) (F.probability n J κ γ) := by
  rw [distance,distance,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [←F.marginal J κ α,←F.marginal J κ γ,←Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem temperature_bound (n : ℕ) (J κ α γ : ℝ) :
    distance (F.measured n (α*J) κ α) (F.measured n (γ*J) κ γ) ^2 ≤
      2*|γ-α| * |F.mean n J κ α - F.mean n J κ γ| := by
  apply (pow_le_pow_left₀ (distance_nonneg _ _) (F.measured_change n J κ α γ) 2).trans
  apply (law_gap _ α γ).trans
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),←abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

theorem matched_change (G : Form) (ho : Ordered (β*J) m) (hκ : 0 ≤ κ)
    (hβ : 0 < β) (hA : Tendsto A atTop (𝓝 β)) (hB : Tendsto B atTop (𝓝 β))
    (he : ∀ᶠ n in atTop, F.mean n J κ (A n) = G.mean n J κ (B n)) :
    Tendsto (fun n => distance (F.measured n (A n*J) κ (A n))
      (F.measured n (B n*J) κ (B n))) atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := G.mismatch F ho hκ hβ hB
  have ht := (((hB.sub hA).abs.const_mul 2).mul_const K).sqrt
  rw [sub_self,abs_zero,mul_zero,zero_mul,Real.sqrt_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => distance_nonneg _ _
  filter_upwards [h,he] with n hn hu
  apply Real.le_sqrt_of_sq_le
  apply (F.temperature_bound n J κ (A n) (B n)).trans
  rw [hu]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem matched (G : Form) (ho : Ordered (β*J) m) (hκ : 0 ≤ κ)
    (hβ : 0 < β) (hA : Tendsto A atTop (𝓝 β)) (hB : Tendsto B atTop (𝓝 β))
    (he : ∀ᶠ n in atTop, F.mean n J κ (A n) = G.mean n J κ (B n))
    (h : F.effective κ β = G.effective κ β) :
    Tendsto (fun n => distance (F.measured n (A n*J) κ (A n))
      (G.measured n (B n*J) κ (B n))) atTop (𝓝 0) :=
  distance_transition (F.matched_change G ho hκ hβ hA hB he)
    (F.common G (fun n => B n*J) hβ hB h)

end Form
end Squeezing.Layer.Thermal
