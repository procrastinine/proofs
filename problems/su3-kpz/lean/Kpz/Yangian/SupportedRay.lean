import Kpz.Yangian.TorusSite
import Kpz.Yangian.SupportedLong
import Kpz.ThermalCurrent.VertexRayPower

/-!
# From Dynkin support to the physical grading

For a highest weight supported at a node of mark one, its pairing
with the longest root is a positive integer by the root string.
After division by this integer all root pairings are zero or one.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

open Kpz.ThermalRegister.Casimir

lemma pairing_single [DecidableEq K] (D : SimpleRoots R K)
    (hf : f = Pi.single i (f i)) (j : J) :
    D.pairing f j = (f i:ℝ) * D.scale i * D.m i j := by
  unfold pairing
  rw [Finset.sum_eq_single i]
  · intro b _ h
    have he : f b = 0 := by simpa only [Pi.single_eq_of_ne h] using congrFun hf b
    simp [he]
  simp

theorem HighestWeight.powerRay [DecidableEq K] [NeZero d] (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (full : FullRank R.rootWeight) (hx : R.HighestColumn H.ν x)
    (hi : 0 < f i) (hf : f = Pi.single i (f i)) (hd : ∀ j, D.m i j ≤ 1) :
    ∃ (ω : I → ℝ) (p : ℕ), PowerRay R ω ρ p ∧ ∀ j, ω ⬝ᵥ R.rootWeight j = D.m i j := by
  have : Nonempty J := ⟨D.θ⟩
  have hm : D.m i D.θ = 1 := le_antisymm (hd D.θ) (D.highest i)
  obtain ⟨p,hp⟩ := RootConstruction.root_label fr H.eigen H.nonzero D.θ (H.annihilated _)
  rw [D.grading.two,H.coefficients] at hp
  norm_num at hp
  have hp' := SimpleRoots.pairing_pos hi (D.highest i)
  rw [hp] at hp'
  have hp₀ : 0 < p := by exact_mod_cast hp'
  rw [D.pairing_single hf,hm,Nat.cast_one,mul_one] at hp
  let ω := (p:ℝ)⁻¹ • H.ν
  have hω (j : J) : ω ⬝ᵥ R.rootWeight j = D.m i j := by
    change R.values ((p:ℝ)⁻¹ • H.ν) j = _
    rw [R.values_smul,H.coefficients,D.pairing_single hf,hp,inv_mul_cancel_left₀ hp'.ne']
  refine ⟨ω,p,⟨fr,⟨x,?_⟩,full,?_,⟨D.θ,?_,D.grading.two⟩,hp₀⟩,hω⟩
  · rwa [show (p:ℝ) • ω = H.ν from smul_inv_smul₀ hp'.ne' _]
  · intro j
    have h := hd j
    rw [hω]
    have : D.m i j = 0 ∨ D.m i j = 1 := by omega
    exact_mod_cast this
  · rw [hω,hm,Nat.cast_one]

/-- A passing test leaves only cominuscule powers and fundamental
weights at nodes of higher mark. The alternatives are stated in the
same frame as the highest column. -/
theorem HighestWeight.ray_or_high_mark [DecidableEq K] [NeZero d]
    (H : D.HighestWeight f v) (fr : RootFrame R ρ) (full : FullRank R.rootWeight)
    (hx : R.HighestColumn H.ν x) (hd : ∀ i j, D.m i j ≤ D.m i D.θ) (hc : R.Commuting) :
    (∃ (ω : I → ℝ) (p : ℕ), PowerRay R ω ρ p) ∨
    (∃ i, 2 ≤ D.m i D.θ ∧ f = Pi.single i 1) := by
  obtain ⟨i,hi,hf,hm⟩ := H.direct_support fr hc
  by_cases he : D.m i D.θ = 1
  · obtain ⟨ω,p,h,_⟩ := H.powerRay fr full hx hi hf (fun j => (hd i j).trans_eq he)
    exact Or.inl ⟨ω,p,h⟩
  have := D.highest i
  exact Or.inr ⟨i,by omega,hf.trans (by rw [hm.resolve_right he])⟩

/-- If all roots have the same length the root weights alone
determine a cominuscule grading on the site. -/
theorem equal_length_ray [NeZero d] (D : SimpleRoots R K)
    (fr : RootFrame R ρ) (full : FullRank R.rootWeight)
    (he : ∀ j, R.rootWeight j ⬝ᵥ R.rootWeight j = 2) (hc : R.Commuting) :
    ∃ (ω : I → ℝ) (p : ℕ), PowerRay R ω ρ p := by
  classical
  have : Nonempty J := ⟨D.θ⟩
  obtain ⟨ν,x,hx⟩ := fr.highest
  obtain ⟨f,H,h⟩ := RootConstruction.site_labels fr D hx
  obtain ⟨i,hi,hf⟩ := H.single_label fr hc
  have hd := H.long_bound fr hc hi (he _) (equal_length_lower fr he _)
  obtain ⟨ω,p,hp,_⟩ := H.powerRay fr full (h.symm ▸ hx) hi hf hd
  exact ⟨ω,p,hp⟩

end Kpz.Yangian.SimpleRoots

