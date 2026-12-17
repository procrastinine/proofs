import Kpz.ThermalRegister.CutImagAverage
import Kpz.ThermalRegister.CutTraceBound

/-!
# Local imaginary-time bounds in the free register norm

Decompose a joint observable into physical blocks in a register basis.
Each physical block has the same support constraint and satisfies the
same imaginary-time estimate. Squaring and averaging the estimates
retains that constant with no factor from the register.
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

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Matrix ι ι ℂ) (β : ℝ)

omit [Nonempty ι] in
lemma thermalNorm_zero (X : Matrix ι ι ℂ) :
    thermalNorm H 0 X = normalizedHS X := by
  apply (sq_eq_sq₀ (thermalNorm_nonneg _ _ _) (normalizedHS_nonneg _)).mp
  rw [thermalNorm,normalizedHS_sq,gibbs_zero_beta,div_eq_inv_mul]
  exact Real.sq_sqrt (by change 0 ≤ (Gate.tauA (Xᴴ * X)).re; rw [← normalizedHS_sq]; positivity)

lemma thermalNorm_site (X : Matrix ι ι ℂ) :
    thermalNorm (siteHom Unit _ H) β (siteHom Unit _ X) = thermalNorm H β X := by
  rw [thermalNorm,conjTranspose_siteHom,← map_mul,gibbs_hom]
  rfl

omit [Nonempty ι] in
lemma block_imaginary (Z : Matrix (α × ι) (α × ι) ℂ) (a b : α) (t : ℝ) :
    block a b (imaginary (siteHom α _ H) t Z) = imaginary H t (block a b Z) := by
  simp [imaginary,weight_siteHom,block_mul,block_site,Matrix.one_apply,ite_smul]

variable [NeZero d] {X : Joint α d (edges n+1)} {r : ℕ}

omit [NeZero d] in
lemma Middle.unit_block (hx : Middle n r X) (a b : α) :
    Middle n r (siteHom Unit _ (block a b X)) := by
  intro e j hj u v
  rw [SU_E,← map_mul,← map_mul]
  exact congrArg (siteHom Unit _) (site_block (hx e j hj) a b u v)

lemma small_peak (hn : n ≤ 1) (U : Joint Unit d (edges n+1)) :
    ‖U‖ ≤ (d:ℝ)^5 * normalizedHS U := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.one_le
  have h := thermal_peak 0 0 U (by simp)
  rw [thermalNorm_zero,Fintype.card_prod,Fintype.card_unit,one_mul,card_Cfg,abs_zero,
    zero_mul,Real.exp_zero,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hd (by unfold edges; omega)) (normalizedHS_nonneg _))

lemma Middle.local_peak {U : Joint Unit d (edges n+1)} (hu : Middle n 1 U) :
    ‖U‖ ≤ (d:ℝ)^5 * normalizedHS U := by
  by_cases h : n ≤ 1
  · exact small_peak h U
  have hn : 1 ≤ n := by omega
  obtain ⟨V,_,rfl⟩ := hu.compress le_rfl hn
  change ‖boxStar hn V‖ ≤ (d:ℝ)^5 * normalizedHS (boxStar hn V)
  rw [normalizedHS_hom]
  exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans (small_peak le_rfl V)

variable (η : Bond d)

def freeImagCost := 2 * ((d:ℝ)^5 * (modularRate η β * localityFactor η β))

lemma freeImagCost_pos : 0 < freeImagCost β η := by
  have hd := NeZero.pos d
  have hp := localityFactor_pos η β
  unfold freeImagCost modularRate
  positivity

lemma Middle.unit_imaginary {U : Joint Unit d (edges n+1)} (hu : Middle n 1 U)
    {t : ℝ} (ht : |t| ≤ |β|) :
    ‖imaginary (free η Unit (edges n)) t U‖ ≤ freeImagCost β η * normalizedHS U := by
  rw [free,HZ_all]
  have he := hu.imaginary_norm η univ t (by unfold edges; omega)
  have hm : localityFactor η t ≤ localityFactor η β := by
    unfold localityFactor
    gcongr
  have hk := localityFactor_pos η t
  rw [pow_one] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hu.local_peak
    (mul_le_mul (Real.exp_le_exp.mpr (by gcongr : 4 * |t| * ‖η.h‖ ≤ 4 * |β| * ‖η.h‖))
      hm hk.le (Real.exp_pos _).le) (by positivity)
    (mul_nonneg (by positivity) (normalizedHS_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  exact le_of_eq (by unfold freeImagCost modularRate; ring)

lemma Middle.block_scaled (hx : Middle n 1 X) (a b : α)
    {t : ℝ} (ht : |t| ≤ |β|) :
    thermalNorm (η.HZ 0 (edges n+1)) β
      (block a b (imaginary (free η α (edges n)) t X)) ≤
      freeImagCost β η * thermalNorm (η.HZ 0 (edges n+1)) 0 (block a b X) := by
  rw [free,block_imaginary,← thermalNorm_site,imaginary_hom,thermalNorm_zero,
    ← normalizedHS_hom (physical Unit _) (block a b X)]
  exact (thermalNorm_le _ _ _ (free_herm η)).trans ((hx.unit_block a b).unit_imaginary β η ht)

lemma Middle.thermal_imaginary [Nonempty α] (hx : Middle n 1 X)
    {t : ℝ} (ht : |t| ≤ |β|) :
    thermal η β (imaginary (free η α (edges n)) t X) ≤
      freeImagCost β η * normalizedHS X := by
  have hc := freeImagCost_pos β η
  refine (sq_le_sq₀ (thermal_nonneg _ _ _)
    (mul_nonneg hc.le (normalizedHS_nonneg _))).mp ?_
  change thermalNorm (free η α (edges n)) β _ ^ 2 ≤ _
  rw [← thermalNorm_zero (free η α (edges n)) X,mul_pow,free,
    thermalNorm_blocks _ _ _ (η.HZ_conjTranspose _ _),
    thermalNorm_blocks _ _ _ (η.HZ_conjTranspose _ _),
    mul_left_comm (freeImagCost _ _ ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Finset.mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (thermalNorm_nonneg _ _ _) (hx.block_scaled β η b a ht) 2

end Auxiliary
end Kpz.ThermalTransport
