import Kpz.ThermalRegister.SpinSlice

/-!
# Comparing the grade column with the actual negative band

Insert the highest projection followed by the negative grade. The
difference from the tensor-product band costs the frame intensity
times the squared column error. The other term is the full opposite
transition evaluated at one register line.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I : Type} [Fintype I] {Q : PairSpectrum A B I} {D : ℝ} {g : I → ℤ}

lemma grade_norm (hh : pᴴ=p) (hi : p*p=p) : hn p^2 ≤ N := by
  have he := projection_right hh hi (1:One N)
  rw [Matrix.one_mul,hn_sq (1:One N),conjTranspose_one,Matrix.one_mul,trace_one,
    Fintype.card_fin,Complex.natCast_re] at he
  exact he

lemma column_compare (Q : PairSpectrum A B I) (g : I → ℤ)
    (hh : pᴴ=p) (hi : p*p=p) (Y H : Matrix α α ℂ) :
    hn (band Q g 1 * ((Y*H) ⊗ₖ p))^2 ≤
      2 * hn (opposite Q g Y * auxHom α _ H)^2 +
      2 * hn (auxHom α _ Y * (H ⊗ₖ p - band Q g (-1)*(H ⊗ₖ p)))^2 := by
  let L := band Q g 1
  let U := auxHom α (Fin N) Y
  let W := H ⊗ₖ p
  let E := W - band Q g (-1)*W
  have he : L * ((Y*H) ⊗ₖ p) =
      opposite Q g Y * auxHom α _ H * siteHom α _ p + L * (U * E) := by
    have ht : auxHom α (Fin N) H * siteHom α _ p = W := by
      rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    have hu : U * W = (Y*H) ⊗ₖ p := by
      unfold U W
      rw [auxHom_apply,← mul_kronecker_mul,Matrix.one_mul]
    rw [Matrix.mul_assoc,ht,← hu]
    unfold E opposite U L
    simp only [Matrix.mul_assoc,mul_sub]
    abel
  rw [he]
  apply (hn_add_square _ _).trans
  have hd : (siteHom α _ p)ᴴ = siteHom α _ p := by
    rw [siteHom_apply,conjTranspose_kronecker,conjTranspose_one,hh]
  have hq : siteHom α _ p * siteHom α _ p = siteHom α _ p := by rw [← map_mul,hi]
  exact add_le_add (mul_le_mul_of_nonneg_left (projection_right hd hq _) (by norm_num))
    (mul_le_mul_of_nonneg_left (projection_left (band_star Q g 1) (band_idem Q g 1) _) (by norm_num))

lemma frame_column (Q : PairSpectrum A B I) (g : I → ℤ)
    (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) (h : WeightLine A s x H) :
    ∑ t : α × α, hn (opposite Q g (Sec.P i (unit t)))^2 =
      Fintype.card α * ∑ t : α × α,
        hn (opposite Q g (Sec.P i (unit t)) * auxHom α _ H)^2 :=
  frame_line Sec i B (band_invariant Q g 1) (band_star Q g 1) (band_invariant Q g (-1))
    (band_star Q g (-1)) h.herm h.idem h.trace

def overlapMass (Q : PairSpectrum A B I) (g : I → ℤ)
    (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :=
  ∑ t : α × α, hn (opposite Q g (Sec.P i (unit t)))^2

lemma column_mass (h : WeightLine A s x H) (hb : IsAdjoint B)
    (hp : B.act x * p = -p) (hh : pᴴ=p) (hi : p*p=p)
    (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (h₂ : ∀ j, |Q.x j - (g j:ℝ)*s| ≤ D)
    (hd : 0 ≤ D) (hs : 4*D ≤ s)
    (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    Fintype.card α * s^2 * (∑ t : α × α, hn (band Q g 1 * ((Sec.P i (unit t)*H) ⊗ₖ p))^2) ≤
      2*s^2 * overlapMass Q g Sec i +
        8 * dim (A:=A) Sec i * (N*S.𝔤.Cadj*(N*A.cT-s^2*(x ⬝ᵥ x))) := by
  have ht := sum_le_sum (s:=univ) fun t _ =>
    column_compare Q g hh hi (Sec.P i (unit t)) H
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,frame_energy_aux] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [overlapMass,frame_column Q g Sec i h,dimension_eq]
  have he := mul_le_mul_of_nonneg_left (column_error h hb hp hh hi h₀ h₂ hd hs)
    (show 0 ≤ 2*Fintype.card α*intensity (A:=A) Sec i from
      mul_nonneg (by positivity) (intensity_pos Sec i).le)
  linarith

end Casimir

end Kpz.ThermalRegister
