import Kpz.ThermalRegister.CutProduct

/-!
# Products of a joint matrix and an opposite physical matrix

A tensor with an untouched opposite interval factors in the split
norm even when the register is entangled with the first interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] (η : Bond d) (β : ℝ) {b : Bool} {X : Joint α d (edges n+1)}
  {Y : Obs d (edges n+1)}

omit [NeZero d] in
lemma Half.site {A : Obs d n}
    (h : Avoid (fun j => if b then j.val < k else k ≤ j.val) A) :
    Half b k (siteHom α _ A) := by
  intro j hj a c
  rw [SU_E,← map_mul,← map_mul]
  exact congrArg (siteHom α _) (h j hj a c)

lemma Half.opposite_site (hx : Half b (n+2) X)
    (hy : Avoid (fun j => if !b then j.val < n+2 else n+2 ≤ j.val) Y) :
    Commute X (siteHom α _ Y) := by
  rw [commutes_site_blocks]
  intro i j
  cases b
  · exact commute_separate (p:=n+2) (hx.blocks i j) hy
  · exact (commute_separate (p:=n+2) hy (hx.blocks i j)).symm

variable [Nonempty α]

lemma gibbs_half_site (hx : Half b (n+2) X) (hy : Half (!b) (n+2) (siteHom α _ Y)) :
    gibbs (splitFree η α n) β (X * siteHom α _ Y) =
      gibbs (splitFree η α n) β X * gibbs (splitEnergy η n) β Y := by
  rw [gibbs_halves η β hx hy,registerMean_site,Matrix.mul_smul,Matrix.mul_one,ntr_smul,
      gibbs_registerMean,mul_comm]

lemma gibbs_site_only (Y : Obs d (edges n+1)) :
    gibbs (splitFree η α n) β (siteHom α _ Y) = gibbs (splitEnergy η n) β Y := by
  rw [splitFree_eq_site,gibbs_joint,Gate.ptrA_siteHomG]

omit [NeZero d] [Nonempty α] in
lemma gibbs_square_real {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (h : Hᴴ = H) (A : Matrix ι ι ℂ) :
    (gibbs H β (Aᴴ*A)).im = 0 := by
  have he := congrArg Complex.im (gibbs_star _ (Aᴴ*A) β h)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Complex.conj_im] at he
  linarith

lemma norm_half_site (hx : Half b (n+2) X)
    (hy : Avoid (fun j => if !b then j.val < n+2 else n+2 ≤ j.val) Y) :
    thermalNorm (splitFree η α n) β (X * siteHom α _ Y) =
      thermalNorm (splitFree η α n) β X * thermalNorm (splitEnergy η n) β Y := by
  have hs := Half.site (α:=α) hy
  have hc := (hx.star.mul hx).opposite_site hy
  have hc' : Commute (siteHom α _ Y)ᴴ (Xᴴ*X) := by
    change _ * _ = _ * _
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hc.eq
  rw [thermalNorm,thermalNorm,thermalNorm,conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,← Matrix.mul_assoc,hc'.eq,Matrix.mul_assoc,
      conjTranspose_siteHom,← map_mul]
  have ht : Half (!b) (n+2) (siteHom α _ (Yᴴ * Y)) := by
    rw [map_mul,← conjTranspose_siteHom]
    exact hs.star.mul hs
  rw [gibbs_half_site η β (hx.star.mul hx) ht,Complex.mul_re,
      gibbs_square_real β (splitEnergy_herm η n),mul_zero,sub_zero,
      Real.sqrt_mul (gibbs_nonneg _ _ _ (splitFree_herm η n))]

lemma norm_tensor (b : Bool) (n : ℕ) (X : Joint α d (halfEdges b n+1))
    (Y : Obs d (halfEdges (!b) n+1)) :
    thermalNorm (splitFree η α n) β
      (padHalf b n X * padHalf (!b) n (siteHom α _ Y)) =
      thermalNorm (free η α (halfEdges b n)) β X *
      thermalNorm (η.HZ 0 (halfEdges (!b) n+1)) β Y := by
  let Z := padL d 0 (edges n+1) (halfStart (!b) n) (halfEdges (!b) n+1) Y
  have hs : Avoid (fun j => if !b then j.val < n+2 else n+2 ≤ j.val) Z := by
    cases b
    · exact pad_after _
    · exact (pad_before _).mono (by intro i hi; simp [halfStart,halfEdges] at hi ⊢; omega)
  have ht : thermalNorm (splitEnergy η n) β Z =
      thermalNorm (η.HZ 0 (halfEdges (!b) n+1)) β Y := by
    have he := norm_padHalf η β (!b) n (siteHom α _ Y)
    rw [padHalf_apply,pad_site,thermalNorm,thermalNorm,
      conjTranspose_siteHom,← map_mul,gibbs_site_only,
      conjTranspose_siteHom,← map_mul,free,gibbs_joint,Gate.ptrA_siteHomG] at he
    exact he
  rw [padHalf_apply (!b),pad_site,norm_half_site η β (padHalf_half _ _ _) hs,
    norm_padHalf,ht]

end Auxiliary
end Kpz.ThermalTransport
