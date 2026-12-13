module

public import Mbl.Heisenberg.Thermal.Tails

/-!
# Susceptibility of a single spin to a uniform field

The connected response of the total up-spin number is a finite-volume
expression for a local susceptibility. The contribution from the tails
is uniformly small, while changing the volume affects the contributions
from the central sites by an error summable over those sites. In
particular the limit is uniform over every bounded set of field profiles.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology

variable {W β B : ℝ} {ω : ℤ → ℝ} {Λ Γ : Finset ℤ} {m n j : ℕ}

/-- Response of the spin at zero to the total number of up spins. -/
def totalResponse (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :=
  (response Λ W ω β (charge Λ Λ)).re

def susceptibility (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :=
  limUnder atTop fun n => totalResponse (box n) W ω β

lemma embed_number (h : Λ ⊆ Γ) {i : ℤ} (hi : i ∈ Λ) :
    embed h (number Λ i) = number Γ i := by
  rw [number,ite_eq_left hi,map_smul,map_add,map_one,embed_Z h hi,number,ite_eq_left (h hi)]

lemma gibbs_re_norm {G A : Op Λ} (hG : IsSelfAdjoint G) (β : ℝ) (hA : ‖A‖ ≤ 1) :
    |(gibbs G β A).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans ((gibbs_norm_le hG _ _).trans hA)

private lemma response_scalar {x x' a a' b b' e : ℝ}
    (ha : |a| ≤ 1) (hb : |b'| ≤ 1)
    (hx : |x-x'| ≤ e) (ha' : |a-a'| ≤ e) (hb' : |b-b'| ≤ e) :
    |(x-a*b)-(x'-a'*b')| ≤ 3*e := by
  have h₁ := mul_le_mul ha hb' (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul hb ha' (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul,abs_le] at h₁ h₂
  rw [abs_le] at hx ⊢
  constructor <;> linarith

theorem local_response (W β : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Γ : Finset ℤ} {ω : ℤ → ℝ} {n d : ℕ}
      (h : box n ⊆ Γ) {A : Op (box n)}, (∀ i, |ω i| ≤ B) →
      3*d+3 ≤ n → ‖A‖ ≤ 1 → Supported (box d) A →
      |(response Γ W ω β (embed h A)).re - (response (box n) W ω β A).re|
        ≤ D / ((d:ℝ)+1)^j := by
  obtain ⟨D,hD,hd⟩ := endpoint_box W β hB j
  refine ⟨3*D,by positivity,?_⟩
  intro Γ ω n d h A hω hn hA ha
  have hz := (Z_supported (box n) 0).mono (singleton_subset_iff.mpr (box_center d))
  have hm : ‖A * Z (box n) 0‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (Z_norm_le _ _)).trans hA)
  have hg : d+2*d+3 ≤ n := by omega
  have h₁ := hd h hω hg hm (ha.mul hz)
  have h₂ := hd h hω hg (Z_norm_le _ _) hz
  rw [map_mul,embed_Z h (box_center n)] at h₁
  rw [embed_Z h (box_center n)] at h₂
  rw [response_expand,response_expand,mul_div_assoc]
  exact response_scalar (gibbs_re_norm (H_selfAdjoint _ _ _) _ (Z_norm_le _ _))
    (gibbs_re_norm (H_selfAdjoint _ _ _) _ hA) h₁ h₂ (hd h hω hg hA ha)

theorem center_response (W β : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Γ : Finset ℤ} {ω : ℤ → ℝ} {n d : ℕ},
      box n ⊆ Γ → (∀ i, |ω i| ≤ B) → 3*d+3 ≤ n →
      |(response Γ W ω β (charge Γ (box d))).re -
        (response (box n) W ω β (charge (box n) (box d))).re|
        ≤ D / ((d:ℝ)+1)^j := by
  obtain ⟨D,hD,hd⟩ := local_response W β hB (j+1)
  refine ⟨2*D,by positivity,?_⟩
  intro Γ ω n d h hω hn
  rw [charge,charge,map_sum,map_sum,Complex.re_sum,Complex.re_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (D / ((d:ℝ)+1)^(j+1)) ?_).trans ?_)
  · intro i hi
    have hs := (number_supported (box n) i).mono (singleton_subset_iff.mpr hi)
    have he := hd h hω hn (number_norm_le _ _) hs
    rwa [embed_number h (box_mono (by omega : d ≤ n) hi)] at he
  · rw [nsmul_eq_mul,box_card,pow_succ]
    push_cast
    field_simp
    linarith

theorem total_response_estimate (W β : ℝ) (hB : 0 ≤ B) (hj : 0 < j) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Γ : Finset ℤ} {ω : ℤ → ℝ} {n d : ℕ},
      box n ⊆ Γ → (∀ i, |ω i| ≤ B) → 3*d+3 ≤ n →
      |totalResponse Γ W ω β - totalResponse (box n) W ω β| ≤ D / ((d:ℝ)+1)^j := by
  obtain ⟨D,hD,hd⟩ := center_response W β hB j
  obtain ⟨E,hE,he⟩ := tail_bound W β hB hj
  refine ⟨D+2*E,by positivity,?_⟩
  intro Γ ω n d h hω hn
  have hk := box_mono (by omega : d ≤ n)
  have h₁ := he (Λ := Γ) (S := Γ \ box d) hω Finset.disjoint_sdiff
  have h₂ := he (Λ := box n) (S := box n \ box d) hω Finset.disjoint_sdiff
  have h₃ := hd h hω hn
  rw [← charge_sub Γ (hk.trans h),map_sub,Complex.sub_re,abs_le] at h₁
  rw [← charge_sub (box n) hk,map_sub,Complex.sub_re,abs_le] at h₂
  rw [abs_le] at h₃
  rw [totalResponse,totalResponse,add_div,mul_div_assoc,abs_le]
  constructor <;> linarith

lemma tendsto_poly_zero (D : ℝ) (hj : 0 < j) :
    Tendsto (fun d : ℕ => D / ((d:ℝ)+1)^j) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun d : ℕ => (d:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop (ht.atTop_pow₀ hj.ne')

theorem total_response_tendsto (W β : ℝ) (hB : 0 ≤ B) (hω : ∀ i, |ω i| ≤ B) :
    Tendsto (fun n => totalResponse (box n) W ω β) atTop (𝓝 (susceptibility W ω β)) := by
  obtain ⟨D,_,hd⟩ := total_response_estimate W β hB (by norm_num : 0 < 1)
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)))
  obtain ⟨d,he⟩ := ((tendsto_poly_zero D (by norm_num : 0 < 1)).eventually
    (gt_mem_nhds hε)).exists
  exact ⟨3*d+3,fun n hn => by
    rw [Real.dist_eq]
    exact (hd (box_mono hn) hω le_rfl).trans_lt he⟩

theorem susceptibility_estimate (W β : ℝ) (hB : 0 ≤ B) (hj : 0 < j) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ω : ℤ → ℝ} {n d : ℕ},
      (∀ i, |ω i| ≤ B) → 3*d+3 ≤ n →
      |susceptibility W ω β - totalResponse (box n) W ω β| ≤ D / ((d:ℝ)+1)^j := by
  obtain ⟨D,hD,hd⟩ := total_response_estimate W β hB hj
  refine ⟨D,hD,?_⟩
  intro ω n d hω hn
  refine le_of_tendsto ((total_response_tendsto W β hB hω).sub_const _).abs ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hd (box_mono hm) hω hn

end Mbl.Heisenberg.Thermal
