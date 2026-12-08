import Kpz.Noise.Pair

/-! Reality of the resolvent matrix element (lem:noise-pd, first assertion).

The reflection `x ↦ -x` of the ring maps the bond `(j, j+1)` to the bond `(-j-1, -j)`, so it
preserves the generator; so does the adjoint `X ↦ X*`. Their composition `Θ` is an antilinear
symmetry of the generator that fixes the wave `e_k` (the reflection maps `e_k` to `e_{-k}`, and
so does the adjoint). Hence `Θ` fixes `(w - 𝓛)⁻¹ e_k` for real `w`, and
`⟨e_k, (w - 𝓛)⁻¹ e_k⟩` is real. This is the only part of lem:noise-pd used in the proof of the
resolvent identity of thm:noise-diffusion. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

open HilbertSchmidt

variable {d L : ℕ}

/-- The generator commutes with the adjoint. -/
theorem generator_conjTranspose (J r : ℝ) (X : Op d L) :
    (generator J r X)ᴴ = generator J r Xᴴ := by
  unfold generator
  have h1 : (∑ j : Fin L, (bondSwap j * X - X * bondSwap j))ᴴ
      = -∑ j : Fin L, (bondSwap j * Xᴴ - Xᴴ * bondSwap j) := by
    rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, bondSwap_conjTranspose]
    abel
  have h2 : (∑ j : Fin L, (bondSwap j * X * bondSwap j - X))ᴴ
      = ∑ j : Fin L, (bondSwap j * Xᴴ * bondSwap j - Xᴴ) := by
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, bondSwap_conjTranspose,
      Matrix.mul_assoc]
  rw [conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, h1, h2]
  congr 1
  rw [smul_neg, ← neg_smul]
  congr 1
  simp

variable [NeZero L]

/-- The reflection of the ring maps the bond to the right of `j` to the bond to the right of
`-j-1`. -/
theorem relabel_neg_bondSwap (j : Fin L) :
    relabel (Equiv.neg (Fin L)) (bondSwap j : Op d L) = bondSwap (-(j + 1)) := by
  unfold bondSwap
  rw [relabel_swapOp, next_eq, next_eq, swapOp_comm]
  simp

/-- The generator commutes with the reflection of the ring. -/
theorem generator_relabel_neg (J r : ℝ) (X : Op d L) :
    relabel (Equiv.neg (Fin L)) (generator J r X)
      = generator J r (relabel (Equiv.neg (Fin L)) X) := by
  unfold generator
  rw [relabel_add, relabel_smul, relabel_smul, relabel_sum, relabel_sum]
  simp only [relabel_sub, relabel_mul, relabel_neg_bondSwap]
  have e : ∀ g : Fin L → Op d L, ∑ j : Fin L, g (-(j + 1)) = ∑ j, g j := fun g =>
    Equiv.sum_comp ((Equiv.addRight (1 : Fin L)).trans (Equiv.neg (Fin L))) g
  rw [e fun j => bondSwap j * relabel (Equiv.neg (Fin L)) X
      - relabel (Equiv.neg (Fin L)) X * bondSwap j,
    e fun j => bondSwap j * relabel (Equiv.neg (Fin L)) X * bondSwap j
      - relabel (Equiv.neg (Fin L)) X]

/-- The antilinear symmetry `Θ X = (reflection of X)*`. -/
def theta (X : Op d L) : Op d L := (relabel (Equiv.neg (Fin L)) X)ᴴ

theorem theta_generator (J r : ℝ) (X : Op d L) :
    theta (generator J r X) = generator J r (theta X) := by
  unfold theta
  rw [generator_relabel_neg, generator_conjTranspose]

theorem theta_waveD (lam : Fin d → ℝ) {φ : Fin L → ℂ} (hφ : IsChar φ) :
    theta (waveD lam φ : Op d L) = waveD lam φ := by
  unfold theta waveD
  rw [relabel_smul, relabel_sum, conjTranspose_smul, conjTranspose_sum]
  simp only [relabel_smul, relabel_qd, conjTranspose_smul, qd_conjTranspose, Equiv.neg_apply]
  rw [show star ((1 / √(L * chiD lam) : ℝ) : ℂ) = ((1 / √(L * chiD lam) : ℝ) : ℂ) by
    simp]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Fin L)) fun x => φ x • (qd lam x : Op d L)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.neg_apply, hφ.map_neg]
  rfl

/-- lem:noise-pd, in the form used for the resolvent: for real `w > 0`, if
`(w - 𝓛) Y = e_k` then `⟨e_k, Y⟩` is real. -/
theorem ip_waveD_resolvent_im (J r : ℝ) (hr : 0 < r) (w : ℝ) (hw : 0 < w) (lam : Fin d → ℝ)
    {φ : Fin L → ℂ} (hφ : IsChar φ) (Y : Op d L)
    (hY : (w : ℂ) • Y - generator J r Y = waveD lam φ) :
    (ip (waveD lam φ) Y).im = 0 := by
  have hθ : theta Y = Y := by
    apply resolvent_injective J r hr w hw
    simp only []
    rw [hY, ← theta_generator]
    have : (w : ℂ) • theta Y = theta ((w : ℂ) • Y) := by
      unfold theta
      rw [relabel_smul, Matrix.conjTranspose_smul]
      simp
    rw [this]
    have h2 : theta ((w : ℂ) • Y) - theta (generator J r Y)
        = theta ((w : ℂ) • Y - generator J r Y) := by
      unfold theta
      rw [relabel_sub, conjTranspose_sub]
    rw [h2, hY, theta_waveD lam hφ]
  have h1 : relabel (Equiv.neg (Fin L)) Y = Yᴴ := by
    have := congrArg conjTranspose hθ
    unfold theta at this
    rwa [conjTranspose_conjTranspose] at this
  have h2 : relabel (Equiv.neg (Fin L)) (waveD lam φ : Op d L)ᴴ = waveD lam φ := by
    rw [relabel_conjTranspose]
    exact theta_waveD lam hφ
  have h3 : ip (waveD lam φ) Y = conj (ip (waveD lam φ) Y) := by
    rw [ip_conj_symm]
    unfold ip
    rw [← ntrace_relabel (Equiv.neg (Fin L)), relabel_mul, h1, h2, ntrace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h3.symm

end Kpz.Noise
