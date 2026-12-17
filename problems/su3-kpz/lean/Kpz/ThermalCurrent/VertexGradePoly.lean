import Kpz.ThermalCurrent.VertexGrade
import Kpz.ThermalCurrent.VertexInterpolation
import Kpz.ThermalRegister.Twisted

/-!
# Uniform polynomial form of graded parity gates

Distinct grades are separated for sufficiently large scale. The
interpolation uses a real polynomial for the signs. Consequently
the matrix carries the required conjugation symmetry whenever the
pair coupling does.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {J : Type*} [Fintype J] {S : PairSpectrum A V J}
    {g : J → ℕ} {R : Gate α d} {σ B : ℝ} {L : ℕ}

open Kpz.ThermalRegister

theorem spectral_polynomial (S : PairSpectrum A V J) (p : ℕ → ℝ) (σ : ℝ) (L : ℕ) :
    spectralHom S (fun j => Complex.I * (Interpolate.value L p (S.x j / σ):ℂ)) =
      ∑ k ∈ range (L+1), (Complex.I * (p k:ℂ)) • (scaledPair A V σ)^k := by
  let x : J → ℂ := fun j => ((S.x j / σ:ℝ):ℂ)
  have hf : (fun j => Complex.I * (Interpolate.value L p (S.x j / σ):ℂ)) =
      ∑ k ∈ range (L+1), (Complex.I * (p k:ℂ)) • x^k := by
    funext j
    simp only [Interpolate.value,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
      Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul,mul_assoc,x]
  have he : spectralHom S x = scaledPair A V σ := spectral_scaled S σ
  rw [hf]
  simp only [map_sum,map_smul,map_pow,he]

namespace GradeClusters

variable (h : GradeClusters S g R σ B L)
include h

theorem sign_poly (hB : 0 ≤ B) (hσ : 0 < σ) (hlarge : 4*B ≤ σ) :
    ∃ p : ℕ → ℝ, Interpolate.Controlled B L p ∧
      R.R = ∑ k ∈ range (L+1), (Complex.I * (p k:ℂ)) • (scaledPair A V σ)^k := by
  let y : J → ℝ := fun j => (-1:ℝ)^g j
  have hy : ∀ j, |y j| ≤ 1 := by intro j; simp [y,abs_pow]
  have hd : ∀ ⦃j k⦄, y j ≠ y k → 1/2 ≤ |S.x j / σ - S.x k / σ| := by
    intro j k hj
    exact h.grade_gap hσ hlarge (fun he => hj (by simp [y,he]))
  obtain ⟨p,hp,he⟩ := Interpolate.interpolate hB h.bound hy hd
    (show (univ : Finset J).card ≤ L from h.size)
  refine ⟨p,hp,?_⟩
  rw [← spectral_polynomial S p σ L,h.parity]
  change spectralHom S _ = _
  congr 1
  funext j
  rw [he j (mem_univ j)]
  simp [y]

theorem poly (hB : 0 ≤ B) (hσ : 0 < σ) (hlarge : 4*B ≤ σ) :
    ∃ c : ℕ → ℂ, (∀ j ∈ range (L+1), ‖c j‖ ≤ gradeCost B L) ∧
      R.R = ∑ k ∈ range (L+1), c k • (scaledPair A V σ)^k := by
  obtain ⟨p,hp,he⟩ := h.sign_poly hB hσ hlarge
  refine ⟨fun k => Complex.I * (p k:ℂ),?_,he⟩
  intro j _
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact hp.bound j

theorem real (hB : 0 ≤ B) (hσ : 0 < σ) (hlarge : 4*B ≤ σ)
    {W : Matrix α α ℂ} {θ : One d} (hw : W * Wᴴ = 1) (ht : θ * θᴴ = 1)
    (hX : twist (W ⊗ₖ θ) (pairX A V) = pairX A V) : twist (W ⊗ₖ θ) R.R = -R.R := by
  obtain ⟨p,_,he⟩ := h.sign_poly hB hσ hlarge
  have hz : twist (W ⊗ₖ θ) (scaledPair A V σ) = scaledPair A V σ := by
    rw [scaledPair,twist_smul,hX,Complex.star_def,map_inv₀,Complex.conj_ofReal]
  have hz' (k : ℕ) : twist (W ⊗ₖ θ) ((scaledPair A V σ)^k) = (scaledPair A V σ)^k := by
    exact (map_pow (twistHom (unitary_prod hw ht)) (scaledPair A V σ) k).trans
      (congrArg (· ^ k) hz)
  rw [he,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [twist_smul,hz',Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_smul]

end GradeClusters
end Sparse
end Kpz.ThermalCurrent
