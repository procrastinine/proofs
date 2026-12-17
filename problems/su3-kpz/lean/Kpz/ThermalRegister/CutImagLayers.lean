import Kpz.ThermalRegister.CutImagTransfer

/-!
# Imaginary-time locality with a central perturbation

For a local input, the same nested-interval expansion accommodates
a fixed perturbation contained in its support. Adding a distant end
term after the last physical layer then costs only one more term of
the factorially convergent expansion.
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

variable [NeZero d] (η : Bond d) (β : ℝ) {r : ℕ}
    {A X D : Joint α d (edges n+1)} {B V q : ℝ}

lemma central_full (n : ℕ) : nearH η (centreSite n) (n+1) = η.HZ 0 (edges n+1) := by
  rw [nearH,HZ_all]
  congr 1
  ext i
  simp [centreSite,edges]
  omega

lemma Middle.layers_with (ha : Middle n r A) (hx : Middle n r X)
    {t : ℝ} (ht : |t| ≤ |β|) :
    Layers (fun k => t • Auxiliary.patch η (centreSite n) X (r+k)) A (4 * |β| * ‖η.h‖) where
  step k := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,← add_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul ht (patch_step _ _ _ _)
      (norm_nonneg _) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  outer k := by
    rw [← smul_sub,← add_assoc,← add_assoc,patch_sub]
    refine Commute.smul_left ?_ _
    simpa only [restricted,univ_inter,nearH] using ha.shell η univ k
  inner k := by
    rw [← smul_sub,← add_assoc,← add_assoc]
    exact ((hx.patch_commute η k).smul_left t).smul_right t

lemma patch_size (hX : ‖X‖ ≤ B) (r : ℕ) :
    ‖patch η (centreSite n) X r‖ ≤ r * (2*‖η.h‖) + B := by
  have h := restricted_size η (centreSite n) univ r
  simp only [restricted,univ_inter] at h
  exact (norm_add_le _ _).trans (add_le_add ((norm_siteHom _ _).trans h) hX)

def imagTail (B V q : ℝ) (r : ℕ) :=
  rapidCost η β (r * (2*‖η.h‖) + B) V q

lemma imagTail_pos (B V q : ℝ) (r : ℕ) : 0 < imagTail η β B V q r := Real.exp_pos _

variable [Nonempty α]

lemma Middle.imaginary_end (ha : Middle n r A) (hx : Middle n r X)
    (hX : ‖X‖ ≤ B) (hD : ‖D‖ ≤ V) (hr : r ≤ n)
    (haD : Commute D A) (hxD : Commute (Auxiliary.patch η (centreSite n) X n) D)
    (hq : 2 ≤ q) {t : ℝ} (ht : |t| ≤ |β|) :
    ‖imaginary (free η α (edges n)+X+D) t A - imaginary (free η α (edges n)+X) t A‖ ≤
      ‖A‖ * imagTail η β B V q r * (1/q)^(n+1-r+1) := by
  let H k := t • Auxiliary.patch η (centreSite n) X (r+k)
  let L := lastLayer H (n+1-r) (t • D)
  have hh : Layers L A (layerCost η β V) := by
    refine append_layer (ha.layers_with η β hx ht) (haD.smul_left _)
      (fun k hk => ?_) (le_max_left _ _) ?_
    · unfold H
      rw [show r+k=n by omega]
      exact (hxD.smul_left _).smul_right _
    rw [norm_smul,Real.norm_eq_abs]
    have hv := (norm_nonneg _).trans hD
    exact (mul_le_mul_of_nonneg_left (mul_le_mul ht hD (norm_nonneg _) (abs_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)
  have hu := hh.scaled_layer (by linarith : 0<q) (n+1-r+1)
  have h₀ : ‖L 0‖ ≤ |β| * (r * (2*‖η.h‖) + B) := by
    unfold L lastLayer H
    rw [ite_eq_left (Nat.zero_le _),add_zero,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht (patch_size η hX _) (norm_nonneg _) (abs_nonneg _)
  have he : H (n+1-r) = t • (free η α (edges n)+X) := by
    unfold H
    rw [show r+(n+1-r)=n+1 by omega,Auxiliary.patch,central_full]
    rfl
  rw [previous,show L (n+1-r+1) = H (n+1-r) + t • D from ite_eq_right (by omega),
    show L (n+1-r) = H (n+1-r) from ite_eq_left le_rfl,he,← smul_add,imaginary_scale,
    imaginary_scale] at hu
  have hp : 0 < q := by linarith
  exact hu.trans (by unfold imagTail rapidCost; gcongr)

end Auxiliary
end Kpz.ThermalTransport
