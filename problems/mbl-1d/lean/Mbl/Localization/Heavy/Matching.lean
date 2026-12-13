module

public import Mbl.Localization.Heavy.OffDiagonal
public import Mbl.Localization.Heavy.PhaseAlignment

/-!
# A near-identity matching of two complete eigenbases

A perturbation of norm η below half the reference level spacing δ
moves every eigenvalue by at most η. After reordering the levels and
choosing phases, the two eigenbases differ in operator norm by at most
4η/(δ−η), independently of the dimension of the Hilbert space.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} [Fintype I] [DecidableEq I] {E F : I → ℝ}
    {A B U V : Matrix I I ℂ} {δ η : ℝ}

omit [Fintype I] [DecidableEq I] in
lemma changed_spacing (hd : ∀ i j, i ≠ j → δ ≤ |E i - E j|)
    (hf : ∀ i, |E i - F i| ≤ η) :
    ∀ i j, i ≠ j → δ - 2*η ≤ |F i - F j| := by
  intro i j hn
  linarith [cross_lower hd hf hn, abs_sub_le (E i) (F i) (F j), hf i]

lemma rephase_basis (U : Matrix I I ℂ) (hv : V ∈ unitary (Matrix I I ℂ))
    (hb : coords V B = realDiag F) :
    let P := phasesOf (star U * V)
    V * star P ∈ unitary (Matrix I I ℂ) ∧ coords (V * star P) B = realDiag F := by
  let P := phasesOf (star U * V)
  have hp : P ∈ unitary (Matrix I I ℂ) := phases_unitary _
  refine ⟨(unitary _).mul_mem hv (Unitary.star_mem hp), ?_⟩
  change coords (V * star P) B = _
  have hc : Commute P (realDiag F) := phases_commute _ _
  rw [coords, star_mul, star_star, Matrix.mul_assoc P, ← Matrix.mul_assoc _ V,
    Matrix.mul_assoc P _ V, ← coords, hb, hc.eq, Matrix.mul_assoc,
    (Unitary.mem_iff.mp hp).2, mul_one]

lemma rephase_cost (hu : U ∈ unitary (Matrix I I ℂ)) (V : Matrix I I ℂ) :
    ‖V * star (phasesOf (star U * V)) - U‖ = ‖star U * V - phasesOf (star U * V)‖ := by
  have hp := phases_unitary (star U * V)
  rw [← CStarRing.norm_mul_mem_unitary _ hp, sub_mul, Matrix.mul_assoc,
    (Unitary.mem_iff.mp hp).1, mul_one, ← CStarRing.norm_mem_unitary_mul _
      (Unitary.star_mem hu), mul_sub, ← Matrix.mul_assoc _ U, (Unitary.mem_iff.mp hu).1,
    one_mul]

/-- Stability of every column simultaneously in the stronger operator norm. -/
theorem match_basis (hu : U ∈ unitary (Matrix I I ℂ)) (ha : coords U A = realDiag E)
    (hb : B.IsHermitian) (herr : ‖A - B‖ ≤ η)
    (hd : ∀ i j, i ≠ j → δ ≤ |E i - E j|) (he : 2 * η < δ) :
    ∃ V ∈ unitary (Matrix I I ℂ), ∃ F : I → ℝ, coords V B = realDiag F ∧
      (∀ i, |E i - F i| ≤ η) ∧ (∀ i j, i ≠ j → δ - 2*η ≤ |F i - F j|) ∧
      ‖V - U‖ ≤ 4 * η / (δ-η) := by
  have hη := (norm_nonneg _).trans herr
  have he' : η < δ := by linarith
  have hv₀ := hb.eigenvectorUnitary.property
  have hr₀ := (residual_norm hu hv₀ ha (coords_spectral hb)).le.trans herr
  obtain ⟨p,hp⟩ := match_levels
    ((unitary _).mul_mem (Unitary.star_mem hu) hv₀) hr₀ hd he
  let V := (hb.eigenvectorUnitary : Matrix I I ℂ).submatrix id p
  let F := hb.eigenvalues ∘ p
  have hv : V ∈ unitary (Matrix I I ℂ) := (permute_basis p hv₀ (coords_spectral hb)).1
  have hf : coords V B = realDiag F := (permute_basis p hv₀ (coords_spectral hb)).2
  have hr := (residual_norm hu hv ha hf).le.trans herr
  have hQ := (unitary _).mul_mem (Unitary.star_mem hu) hv
  obtain ⟨hw,hw'⟩ := rephase_basis U hv hf
  refine ⟨_,hw,F,hw',hp,changed_spacing hd hp,?_⟩
  rw [rephase_cost hu]
  exact (alignment hQ).trans ((mul_le_mul_of_nonneg_left (off_diagonal hd he' hp hr)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- The unitary taking a prescribed old basis to the matched new basis
is close to the identity with the same dimension-free bound. -/
theorem match_unitary (hu : U ∈ unitary (Matrix I I ℂ)) (ha : coords U A = realDiag E)
    (hb : B.IsHermitian) (herr : ‖A - B‖ ≤ η)
    (hd : ∀ i j, i ≠ j → δ ≤ |E i - E j|) (he : 2 * η < δ) :
    ∃ W ∈ unitary (Matrix I I ℂ), ∃ F : I → ℝ, coords (W * U) B = realDiag F ∧
      (∀ i, |E i - F i| ≤ η) ∧ (∀ i j, i ≠ j → δ - 2*η ≤ |F i - F j|) ∧
      ‖W - 1‖ ≤ 4 * η / (δ-η) := by
  obtain ⟨V,hv,F,hf,hp,hg,hdist⟩ := match_basis hu ha hb herr hd he
  refine ⟨_,(unitary _).mul_mem hv (Unitary.star_mem hu),F,?_,hp,hg,?_⟩
  · rwa [Matrix.mul_assoc, (Unitary.mem_iff.mp hu).1, mul_one]
  · rwa [← CStarRing.norm_mul_mem_unitary _ hu, sub_mul, Matrix.mul_assoc,
      (Unitary.mem_iff.mp hu).1, mul_one, one_mul]

end Mbl.Localization.Heavy
