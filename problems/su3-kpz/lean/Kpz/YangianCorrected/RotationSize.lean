import Kpz.YangianCorrected.RotationDisc
import Kpz.YangianCorrected.MarkedSupport

/-!
# Bounds for the spin and level-one charges of a physical interval
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded


def fieldCost (L : ℕ) (K : ℝ) :=
  max 1 (max K (max ((L:ℝ)*K) ((L:ℝ)*((L:ℝ)*(2*K*K))+K)))

lemma fieldCost_one (L : ℕ) (K : ℝ) : 1 ≤ fieldCost L K := le_max_left ..

lemma fieldCost_site (L : ℕ) (K : ℝ) : K ≤ fieldCost L K :=
  (le_max_left ..).trans (le_max_right ..)

lemma Bounded.Q_norm (h : F.Bounded m n t L K) : ‖Q F.S m n‖ ≤ fieldCost L K := by
  have hk := h.size
  refine (norm_sum_le ..).trans ((sum_le_sum
    (fun i hi => (pi_norm_le_iff_of_nonneg hk).mpr (h.spins i hi))).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h.length : (↑(n-m:ℕ) : ℝ) ≤ L) hk).trans
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))

lemma Bounded.pairs_norm (h : F.Bounded m n t L K) :
    ‖pairs F.S m n‖ ≤ (L:ℝ)*((L:ℝ)*(2*K*K)) := by
  have hk := h.size
  have hh (i) (hi : i ∈ Ico m n) : ‖F.S i‖ ≤ K :=
    (pi_norm_le_iff_of_nonneg hk).mpr (h.spins i hi)
  have hc (y) (hy : y ∈ Ico m n) : ‖∑ x ∈ Ico m y, cross (F.S x) (F.S y)‖ ≤
      (L:ℝ)*(2*K*K) := by
    have hy' := mem_Ico.mp hy
    have hx (x) (hx : x ∈ Ico m y) : ‖cross (F.S x) (F.S y)‖ ≤ 2*K*K :=
      (cross_bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (hh x (mem_Ico.mpr ⟨(mem_Ico.mp hx).1,(mem_Ico.mp hx).2.trans hy'.2⟩))
        (by norm_num)) (hh y hy) (norm_nonneg _) (by positivity))
    refine (norm_sum_le ..).trans ((sum_le_sum hx).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    have hl := h.length
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show y-m ≤ L by omega)) (by positivity)
  refine (norm_sum_le ..).trans ((sum_le_sum hc).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.length) (by positivity)

lemma Z_norm (h : F.Bounded m n (F.active t m n) L K) :
    ‖F.corrected t m n‖ ≤ fieldCost L K := by
  simp only [corrected,Z,one_smul]
  exact (norm_add_le ..).trans ((add_le_add h.pairs_norm ((norm_sum_le ..).trans h.terms)).trans
    ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))

lemma Windows.site_bound (hw : F.Windows t L K) (hL : 1 ≤ L) (j : ℕ) :
    ‖F.S j‖ ≤ fieldCost L K := by
  have h := hw j (j+1) (by omega) (by omega)
  exact ((pi_norm_le_iff_of_nonneg h.size).mpr
    (h.spins j (mem_Ico.mpr ⟨le_rfl,by omega⟩))).trans (fieldCost_site ..)

end Cartesian.Family
end Kpz.Yangian.Corrected

