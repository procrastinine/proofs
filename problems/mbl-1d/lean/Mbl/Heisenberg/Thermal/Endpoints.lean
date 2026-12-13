module

public import Mbl.Heisenberg.Thermal.Decouple

/-!
# Uniform estimates for changing the volume

Removing two bonds replaces a normalized Gibbs expectation by the
expectation in the bounded interval they isolate. Localize the relative
factor near both cuts and absorb it into a positive test there. Spatial
decay for the dependence on that test gives an estimate at every inverse
temperature, uniform under bounded changes of all the fields.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Finset Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ Γ : Finset ℤ} {W β B M : ℝ} {ω : ℤ → ℝ} {p : ℤ} {q : ℕ}

lemma InvertibleBound.test {U : Op Λ} (hU : InvertibleBound M U) (hM : 1 ≤ M) :
    Test (M^4) (M^2 • (U*1*star U)) := by
  have hp := zero_lt_one.trans_le hM
  rw [mul_one]
  constructor
  · have h := smul_le_smul_of_nonneg_left (hU.lower hp) (sq_nonneg M)
    rwa [smul_inv_smul₀ (by positivity : M^2 ≠ 0)] at h
  · rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    have hn := norm_mul_le U (star U)
    rw [norm_star] at hn
    exact (mul_le_mul_of_nonneg_left (hn.trans
      (mul_le_mul hU.norm hU.norm (norm_nonneg _) hp.le)) (sq_nonneg M)).trans_eq (by ring)

lemma endpoints_gap {r d : ℕ} (h : r+2*d+3 ≤ q) :
    Disjoint (region p (r+d)) (edges p q d) := by
  rw [disjoint_left]
  intro i hi hj
  simp only [edges,mem_union,mem_region] at hi hj
  omega

/-- The uncut volume may be disconnected and may have arbitrary exterior
sites. Distances are measured from the inner observable to the cut. -/
theorem endpoint_bound (W β : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Γ : Finset ℤ} {ω : ℤ → ℝ} {p : ℤ} {q r d : ℕ}
      (h : region p q ⊆ Γ) {A : Op (region p q)}, (∀ i, |ω i| ≤ B) →
      r+2*d+3 ≤ q → ‖A‖ ≤ 1 → Supported (region p r) A →
      |(gibbs (H Γ W ω) β (embed h A)).re - (gibbs (H (region p q) W ω) β A).re|
        ≤ D / ((d:ℝ)+1)^j := by
  let M := splitBound W β B
  have hM : 1 ≤ M := splitBound_one hB _ _
  have hp := zero_lt_one.trans_le hM
  obtain ⟨D,hD,hd⟩ := diameter_constant hM j
  obtain ⟨E,hE,he⟩ := power_exp zero_lt_one j
  refine ⟨4*M^4*E + (2+M^4)*D,by positivity,?_⟩
  intro Γ ω p q r d h A hω hq hA ha
  obtain ⟨V,hV,eV⟩ := restore_pair Γ W β ∅ p q hB hω
  obtain ⟨U,hu,hU,herr⟩ := hV.approx d
  let X := amplitude Γ W ω β (remove ∅ p q)
  have hx : X ∈ Set.range (amplitude Γ W ω β) := ⟨_,rfl⟩
  have hX : X ≠ 0 := amplitude_nonzero _ _ _ _ _
  have hn := (norm_embed_le h A).trans hA
  have ha' := ha.embed h
  have ho : Outside (region p (r+d)) (M^2 • (U*1*star U)) := by
    rw [← Complex.coe_smul,mul_one]
    exact ⟨_,endpoints_gap hq,(hu.mul hu.star).smul _⟩
  have h₁ := hd (canSplit_amplitude Γ W β hB hω) hn ha' hx ho (hU.test hM)
    (Outside.one _) (Test.one (one_le_pow₀ hM))
  rw [probe_smul _ _ _ (by positivity : M^2 ≠ 0)] at h₁
  have h₂ := (Test.one le_rfl).approx hU hV.exact hM
    (Commute.one_right U) herr hX hn
  rw [abs_sub_comm,mul_one (4*_)] at h₂
  rw [← probe_amplitude,← probe_decoupled h,eV,probe_mul,add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add (h₂.trans ?_) h₁)
  have he' := he d
  rw [mul_one,mul_comm] at he'
  rw [le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

end Mbl.Heisenberg.Thermal
