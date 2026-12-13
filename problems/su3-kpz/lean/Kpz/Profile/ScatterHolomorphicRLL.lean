import Kpz.Profile.ScatterHolomorphicStrip
import Kpz.LaxFamily.WedgeAux

/-!
# Real unitarity and the spectral RLL relation

Multiplying the normalized shift exchange by the register swap gives
a family satisfying the usual RLL identity. Its real restriction is
unitary, including at coincident rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.LaxFamily Kpz.CurrentBound

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : Type} [Fintype d] [LinearOrder d] [Nonempty d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {V : Matrix ι ι ℂ} {ξ : ι → ℂ}

def exchangeParam (u v : ℂ) := -Complex.I * (u-v)

lemma exchangeParam_re (u v : ℂ) : (exchangeParam u v).re = u.im - v.im := by
  simp [exchangeParam, Complex.mul_re]

lemma exchangeParam_real (u v : ℝ) : (exchangeParam u v).re = 0 := by
  simp [exchangeParam_re]

lemma spectral_complex_shift (X : Matrix d d (Matrix ι ι ℂ)) (u v z : ℂ) :
    spectralFactor X u z = spectralFactor (X + exchangeParam u v • 1) v z := by
  rw [spectralFactor, spectralFactor, smul_add Complex.I, smul_smul, exchangeParam,
    ← mul_assoc, mul_neg, Complex.I_mul_I]
  module

lemma ShiftExchange.factors {u v : ℂ} (h : ShiftExchange X Y ξ (exchangeParam u v) V)
    (z : ℂ) : Intertwines V (spectralFactor X u z * spectralFactor Y v z)
      (spectralFactor X v z * spectralFactor Y u z) := by
  rw [spectral_complex_shift X u v, spectral_complex_shift Y u v, spectral_product,
    spectral_product, add_right_comm X (exchangeParam u v • 1), ← add_assoc X Y]
  exact ((Intertwines.one V).smul _ |>.add
    ((h.total.add ((Intertwines.one V).smul _)).smul _)).sub h.constant

lemma register_swap_left (Q : Matrix ι ι ℂ) :
    swapM * auxHom ι ι Q = siteHom ι ι Q * swapM := by
  ext ⟨x,y⟩ ⟨p,q⟩
  rw [swapM_mul_apply, mul_swapM_apply, auxHom_apply, siteHom_apply,
    kronecker_apply, kronecker_apply, mul_comm]

lemma register_swap_right (Q : Matrix ι ι ℂ) :
    swapM * siteHom ι ι Q = auxHom ι ι Q * swapM := by
  ext ⟨x,y⟩ ⟨p,q⟩
  rw [swapM_mul_apply, mul_swapM_apply, auxHom_apply, siteHom_apply,
    kronecker_apply, kronecker_apply, mul_comm]

lemma register_swap_factors (X : Matrix d d (Matrix ι ι ℂ)) (u v z : ℂ) :
    Intertwines swapM
      (spectralFactor ((auxHom ι ι).mapMatrix X) v z *
        spectralFactor ((siteHom ι ι).mapMatrix X) u z)
      (spectralFactor ((siteHom ι ι).mapMatrix X) v z *
        spectralFactor ((auxHom ι ι).mapMatrix X) u z) := by
  have ha : Intertwines swapM ((auxHom ι ι).mapMatrix X) ((siteHom ι ι).mapMatrix X) :=
    fun i j => register_swap_left (X i j)
  have hb : Intertwines swapM ((siteHom ι ι).mapMatrix X) ((auxHom ι ι).mapMatrix X) :=
    fun i j => register_swap_right (X i j)
  exact (((Intertwines.one swapM).smul _).add (ha.smul _)).product
    (((Intertwines.one swapM).smul _).add (hb.smul _))

namespace RectangleModule

variable {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d)

def spectralExchange (u v : ℂ) := swapM * R.stripMatrix ha₀ ha (exchangeParam u v)

lemma spectralExchange_unitary (u v : ℝ) :
    (R.spectralExchange ha₀ ha u v)ᴴ * R.spectralExchange ha₀ ha u v = 1 := by
  rw [spectralExchange, conjTranspose_mul, swapM_herm, Matrix.mul_assoc, ← Matrix.mul_assoc swapM,
    swapM_mul_swapM, Matrix.one_mul, R.strip_unitary ha₀ ha (exchangeParam_real u v)]

lemma spectralExchange_factors (u v : ℂ) (huv : |u.im - v.im| < 1) (z : ℂ) :
    Intertwines (R.spectralExchange ha₀ ha u v)
      (spectralFactor R.pairA u z * spectralFactor R.pairB v z)
      (spectralFactor R.pairB v z * spectralFactor R.pairA u z) :=
  (register_swap_factors R.centered u v z).trans
    ((R.strip_spec ha₀ ha (by rwa [exchangeParam_re])).factors z)

lemma spectralExchange_charge (u v : ℝ) (Q : Matrix ι ι ℂ) :
    (R.spectralExchange ha₀ ha u v)ᴴ * auxHom ι ι Q * R.spectralExchange ha₀ ha u v =
      R.stripMatrix ha₀ ha (-(exchangeParam u v)) * siteHom ι ι Q *
        R.stripMatrix ha₀ ha (exchangeParam u v) := by
  have h₀ := exchangeParam_real u v
  have h : star (exchangeParam u v) = -(exchangeParam u v) := by
    apply Complex.ext <;> simp [h₀]
  rw [spectralExchange, conjTranspose_mul, swapM_herm, R.strip_adjoint ha₀ ha (by simp [h₀]), h,
    Matrix.mul_assoc _ swapM (auxHom ι ι Q), register_swap_left]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc swapM swapM, swapM_mul_swapM, Matrix.one_mul]

end RectangleModule

end Kpz.Profile.Scatter
