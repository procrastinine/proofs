module

public import Mbl.Heisenberg.Thermal.Expectations
public import Mbl.Heisenberg.Locality.Truncation

/-!
# Thermodynamic limit of the connected autocorrelation

Truncate the evolution first, using the real-time comparison. The resulting
observable is supported in the inner third of a box. The Gibbs estimate
for changing the volume applies to this common observable and to the mean
of the spin at zero, without any dependence on the exterior sites.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {W β B : ℝ} {Λ Γ : Finset ℤ} {ω : ℤ → ℝ} {d n : ℕ}

lemma region_zero (n : ℕ) : region 0 n = box n := by simp [region,box]
lemma box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n := by
  simpa only [region_zero] using region_mono 0 h

lemma box_center (n : ℕ) : (0:ℤ) ∈ box n := by simp [box]

theorem endpoint_box (W β : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Γ : Finset ℤ} {ω : ℤ → ℝ} {n r d : ℕ}
      (h : box n ⊆ Γ) {A : Op (box n)}, (∀ i, |ω i| ≤ B) →
      r+2*d+3 ≤ n → ‖A‖ ≤ 1 → Supported (box r) A →
      |(gibbs (H Γ W ω) β (embed h A)).re - (gibbs (H (box n) W ω) β A).re|
        ≤ D / ((d:ℝ)+1)^j := by
  obtain ⟨D,hD,hd⟩ := endpoint_bound W β hB j
  refine ⟨D,hD,?_⟩
  intro Γ ω n r d
  rw [← region_zero n,← region_zero r]
  exact @hd Γ ω 0 n r d

def uncentered (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :=
  Z Λ 0 * orbit (H Λ W ω) (Z Λ 0) t

lemma uncentered_norm (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :
    ‖uncentered Λ W ω t‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [orbit_norm (H_selfAdjoint _ _ _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Z_norm_le _ _)).trans (Z_norm_le _ _)

lemma uncentered_error (h : box d ⊆ Γ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :
    ‖uncentered Γ W ω t - embed h (uncentered (box d) W ω t)‖ ≤
      2 * (1/2:ℝ)^d * Real.exp (8*|t|) := by
  have h₀ := box_center d
  have hs : ({0}:Finset ℤ) ⊆ Icc 0 0 := by simp
  have hk := singleton_subset_iff.mpr h₀
  have he : box d = Γ ∩ Locality.window 0 0 d := by
    change _ = Γ ∩ region 0 d
    rw [region_zero,inter_eq_right.mpr h]
  have ht := Locality.truncate_orbit hs W ω (Z {0} 0) d hk h he t
  rw [embed_Z _ (mem_singleton_self _),embed_Z _ (mem_singleton_self _)] at ht
  rw [uncentered,uncentered,map_mul,embed_Z h h₀,← mul_sub]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Z_norm_le _ _)).trans (ht.trans ?_))
  gcongr
  exact mul_le_of_le_one_right (by norm_num) (Z_norm_le _ _)

private lemma square_difference {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a^2-b^2| ≤ 2*|a-b| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

theorem finite_error (W β : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Γ : Finset ℤ} {ω : ℤ → ℝ} {d n : ℕ}, (∀ i, |ω i| ≤ B) →
      3*d+3 ≤ n → box n ⊆ Γ → ∀ t : ℝ,
      |finite Γ W ω β t - finite (box n) W ω β t| ≤
        4 * (1/2:ℝ)^d * Real.exp (8*|t|) + D / ((d:ℝ)+1) := by
  obtain ⟨D,hD,hd⟩ := endpoint_box W β hB 1
  refine ⟨3*D,by positivity,?_⟩
  intro Γ ω d n hω hn h t
  have hk := box_mono (by omega : d ≤ n)
  have hf := hd h hω (by omega : d+2*d+3 ≤ n)
    ((norm_embed_le hk _).trans (uncentered_norm (box d) W ω t)) (embed_supported hk _)
  have hg := hd h hω (by omega : d+2*d+3 ≤ n) (Z_norm_le _ 0)
    ((Z_supported _ _).mono (singleton_subset_iff.mpr (box_center d)))
  rw [embed_trans,pow_one] at hf
  rw [embed_Z h (box_center n),pow_one] at hg
  have h₁ := (gibbs_re_diff (H_selfAdjoint _ W ω) β _ _).trans
    (uncentered_error (hk.trans h) W ω t)
  have h₂ := (gibbs_re_diff (H_selfAdjoint _ W ω) β _ _).trans
    (uncentered_error hk W ω t)
  have hZ (S : Finset ℤ) : |(gibbs (H S W ω) β (Z S 0)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((gibbs_norm_le (H_selfAdjoint _ _ _) _ _).trans
      (Z_norm_le _ _))
  have hs := (square_difference (hZ Γ) (hZ (box n))).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))
  rw [finite,finite,correlation_expand (H_selfAdjoint _ _ _),
    correlation_expand (H_selfAdjoint _ _ _),mul_div_assoc]
  unfold uncentered at h₁ h₂ hf
  rw [abs_le] at h₁ h₂ hf hs ⊢
  constructor <;> linarith

/-- All finite exhaustions give the same limit. -/
theorem finite_tendsto (W β : ℝ) (hB : 0 ≤ B) (hω : ∀ i, |ω i| ≤ B) (t : ℝ) :
    Tendsto (fun Γ => finite Γ W ω β t) atTop
      (𝓝 (limUnder atTop (fun Γ => finite Γ W ω β t))) := by
  obtain ⟨D,_,hd⟩ := finite_error W β hB
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 4
  have ht : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun d : ℕ => (d:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have h₂ := tendsto_const_nhds (x := D) |>.div_atTop ht
  have hs := (h₁.mul_const (Real.exp (8*|t|))).add h₂
  simp only [mul_zero,zero_mul,add_zero] at hs
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)))
  obtain ⟨d,hd'⟩ := (hs.eventually (gt_mem_nhds hε)).exists
  exact ⟨box (3*d+3),fun Γ h => by
    rw [Real.dist_eq]
    exact (hd hω le_rfl h t).trans_lt hd'⟩

end Mbl.Heisenberg.Thermal
