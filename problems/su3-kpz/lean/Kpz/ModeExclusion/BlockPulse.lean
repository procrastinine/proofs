import Kpz.ModeExclusion.BlockAsymptotics
import Kpz.ModeExclusion.BlockOrthogonal

/-!
# Averages of the first three centered powers

At fixed scaling parameter the centered powers have orthogonal
translates on the grid. Normalization by the square root of the
window size therefore gives bounds independent of that size.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.ThermalState
variable {n k : ℕ}

variable {N i j t M : ℕ}
open Kpz.ModeExclusion.Microscopic.Interval

def averageBlock (a : ℕ → Hs d) (M : ℕ) :=
  (Real.sqrt M:ℂ)⁻¹ • ∑ i ∈ range M, a i

def powerPulse (q : Matrix (Fin d) (Fin d) ℂ) (N M k : ℕ) :=
  averageBlock (fun i => blockCenter q N i k) M

lemma average_pair (a b : ℕ → Hs d) (M : ℕ) :
    ⟪averageBlock a M,averageBlock b M⟫_ℂ =
      (M:ℂ)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, ⟪a i,b j⟫_ℂ := by
  rw [averageBlock,averageBlock,inner_smul_left,inner_smul_right,
    map_inv₀,Complex.conj_ofReal,← mul_assoc,← mul_inv,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (by positivity),Complex.ofReal_natCast,sum_inner]
  simp only [inner_sum]

lemma powerPulse_pair (hM : 0 < M) (q : Matrix (Fin d) (Fin d) ℂ) (N k l : ℕ)
    (z : ℂ) (he : ∀ i, ⟪blockCenter q N i k,blockCenter q N i l⟫_ℂ = z) :
    ⟪powerPulse q N M k,powerPulse q N M l⟫_ℂ = z := by
  rw [powerPulse,powerPulse,average_pair]
  have h (i : ℕ) (hi : i ∈ range M) :
      ∑ j ∈ range M, ⟪blockCenter q N i k,blockCenter q N j l⟫_ℂ = z := by
    rw [sum_eq_single i,he]
    · exact fun j _ hj => center_disjoint hj.symm N k l
    · exact fun h => (h hi).elim
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM.ne')]

lemma powerPulse_first (ht : trace q = 0) (N M : ℕ) :
    powerPulse q N M 1 = averageBlock (blockSpin q N) M := by
  simp only [powerPulse,center_first ht]

lemma powerPulse_second (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (N M : ℕ) :
    powerPulse q N M 2 = probe q N M := by
  simp only [powerPulse,center_second hh ht hn]
  rfl

lemma first_pair (hh : qᴴ = q) (ht : trace q = 0) (hM : 0 < M) (N k : ℕ) :
    ⟪powerPulse q N M k,powerPulse q N M 1⟫_ℂ = blockMoment q N (k+1) := by
  apply powerPulse_pair hM
  intro l
  rw [center_first ht,← block_first,blockCenter,inner_sub_left,inner_smul_left,
    block_mean,block_pair hh]
  simp [blockMoment,degree_one ht]

lemma first_norm (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (hN : 0 < N)
    (hM : 0 < M) : ‖powerPulse q N M 1‖^2 = 1 := by
  rw [@norm_sq_eq_re_inner ℂ,first_pair hh ht hM,unit_second hh ht hn hN,
    RCLike.re_to_complex,Complex.one_re]

lemma third_bound (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M → ‖powerPulse q N M 3‖ ≤ 4 := by
  have he : Tendsto (fun N => (blockMoment q N 6).re) atTop (𝓝 15) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp (block_sixth hh ht hn)
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (15:ℝ) < 16))] with N hN M hM
  have hm : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  suffices ‖powerPulse q N M 3‖^2 ≤ 16 by nlinarith
  rw [powerPulse,averageBlock,norm_smul,mul_pow,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_pow,Real.sq_sqrt (by positivity),
    norm_sum_sq_orth _ _ (fun i _ j _ hij => center_disjoint hij N 3 3)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (center_sq hh N i 3).trans hN.le)
    (by positivity)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hm]

end Kpz.ModeExclusion.Microscopic
