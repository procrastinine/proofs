import Kpz.YangianEnergy.ProbeRotation
import Kpz.ThermalCells.Rotation
import Kpz.ThermalTransport.Volume

/-!
# Testing transport with two quarter-period translates

A stationary Gibbs weight and a commuting time evolution can belong to
different Hamiltonians. Translation by a quarter period turns one
half-ring difference into the other, and twice this translation
reverses the sign. These identities give the initial pairing, the
Cauchy bound and the derivative with just one distant error term.
-/

noncomputable section
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Yangian.Periodic

variable {d L : ℕ} [NeZero L] {H K A B D J Z : ChainOp d L}

namespace Velocity

omit [NeZero L] in
lemma stationary (hc : Commute H K) (t : ℝ) (W : ChainOp d L) :
    gibbs H 1 (evo K t W) = gibbs H 1 W := by
  rw [evo, Matrix.mul_assoc, gibbs_cycle _ _ _ _ (commute_expI hc.symm t).symm,
    Matrix.mul_assoc, expI_neg_mul, Matrix.mul_one]

omit [NeZero L] in
lemma symmetry (hh : Hᴴ = H) (ha : Aᴴ = A) (hb : Bᴴ = B) :
    (gibbs H 1 (A*B)).re = (gibbs H 1 (B*A)).re := by
  have e := congrArg Complex.re (gibbs_star H (A*B) 1 hh)
  rwa [Complex.conj_re,conjTranspose_mul,ha,hb] at e

def test (H K A B : ChainOp d L) (t : ℝ) := (gibbs H 1 (A * evo K t B)).re

omit [NeZero L] in
lemma derivative (H K A B : ChainOp d L) (t : ℝ) :
    HasDerivAt (test H K A B) (test H K A (spinDeriv K B) t) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_gibbs_obs H 1 ((hasDerivAt_evo K B t).const_mul A))

lemma initial (hh : Hᴴ = H) (ht : TranslationInvariant H) (ha : Aᴴ = A)
    (hd : Dᴴ = D) {k : Fin L} (h₁ : rotation d k A = D) (h₂ : rotation d k D = -A)
    (K : ChainOp d L) : test H K A D 0 = 0 := by
  have he := ht.mean 1 (A*D) k
  rw [map_mul,h₁,h₂,mul_neg,gibbs_neg] at he
  rw [test,evo_zero_time,← he,Complex.neg_re,symmetry hh hd ha]
  have h := congrArg Complex.re he
  rw [Complex.neg_re,symmetry hh hd ha] at h
  linarith

lemma bound [NeZero d] (hh : Hᴴ = H) (hk : Kᴴ = K) (hc : Commute H K)
    (ht : TranslationInvariant H) (ha : Aᴴ = A) (hd : Dᴴ = D)
    {k : Fin L} (h₁ : rotation d k A = D) (t : ℝ) :
    |test H K A D t| ≤ (gibbs H 1 (A*A)).re := by
  have hb := gibbs_cauchy H A (evo K t D) 1 hh
  have hp := gibbs_nonneg H A 1 hh
  have he := ht.mean 1 (A*A) k
  rw [map_mul,h₁] at he
  rw [ha] at hp
  rw [ha,evo_conjTranspose hk,hd,← evo_mul,stationary hc,he,← sq] at hb
  exact (Complex.abs_re_le_norm _).trans (le_of_sq_le_sq hb hp)

lemma rotate_evo (hk : TranslationInvariant K) (t : ℝ) (W : ChainOp d L) (j : Fin L) :
    rotation d j (evo K t W) = evo K t (rotation d j W) := by
  have he := evo_change (rotate d j) K t W
  change rotation d j (evo K t W) = evo (rotation d j K) t (rotation d j W) at he
  rwa [hk j] at he

lemma current_pair (hc : Commute H K) (ht : TranslationInvariant H) (hs : TranslationInvariant K)
    (hz : Commute K Z) {j : Fin L} (ha : rotation d j A = -A) (hb : A = B + B - Z)
    (hd : spinDeriv K D = (rotation d j J - J) + (rotation d j J - J)) (t : ℝ) :
    test H K A (spinDeriv K D) t = 4 * (gibbs H 1 (Z * J)).re - 8 * test H K B J t := by
  have he := ht.mean 1 (A*evo K t J) j
  rw [map_mul,ha,rotate_evo hs,neg_mul,gibbs_neg,neg_eq_iff_eq_neg] at he
  have hZ : gibbs H 1 (Z * evo K t J) = gibbs H 1 (Z*J) := by
    have h := stationary hc t (Z*J)
    rwa [evo_mul,evo_of_commute hz] at h
  unfold test
  rw [hd,evo_add,evo_sub,mul_add,mul_sub,gibbs_add,gibbs_sub,he,hb,
    sub_mul,add_mul,gibbs_sub,gibbs_add,hZ]
  simp only [Complex.sub_re,Complex.add_re,Complex.neg_re]
  ring

theorem estimate [NeZero d] (hh : Hᴴ = H) (hk : Kᴴ = K) (hc : Commute H K)
    (ht : TranslationInvariant H) (hs : TranslationInvariant K)
    (ha : Aᴴ = A) (hd : Dᴴ = D) (hz : Commute K Z)
    {k j : Fin L} (h₁ : rotation d k A = D) (h₂ : rotation d k D = -A)
    (h₃ : rotation d j A = -A) (hb : A = B + B - Z)
    (hJ : spinDeriv K D = (rotation d j J - J) + (rotation d j J - J))
    {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Ioo 0 T, 4 * |(gibbs H 1 (Z * J)).re| ≤
      (gibbs H 1 (A*A)).re / T + 8 * |test H K B J t| := by
  have hp := derivative H K A D
  have h₀ : Continuous (test H K A D) :=
    continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope _ _ hT h₀.continuousOn (fun t _ => hp t)
  refine ⟨t, ht', ?_⟩
  rw [initial hh ht ha hd h₁ h₂, sub_zero, sub_zero, current_pair hc ht hs hz h₃ hb hJ,
    sub_eq_iff_eq_add] at he
  rw [← abs_of_pos (by norm_num : (0:ℝ)<4),← abs_mul,he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hT]
    exact div_le_div_of_nonneg_right (bound hh hk hc ht ha hd h₁ T) hT.le
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]

end Velocity
end Kpz.Yangian.Periodic
