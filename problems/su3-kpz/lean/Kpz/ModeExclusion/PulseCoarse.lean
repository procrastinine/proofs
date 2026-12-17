import Kpz.ModeExclusion.PulseBudget
import Kpz.ModeExclusion.PulseWindow

/-!
# Smooth spin tests at an arbitrary finer resolution

The cell width is s⁻⁶⁸. Choosing a fixed large power P and a reference
resolution between sᴾ and twice that value gives a uniform s⁻⁶⁶
relative error per unit of time and unit reciprocal averaging length.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
variable {D : ChargeSpectrum Q κ} {w z : Hs d} {c : ℂ}
    {T R : Hs d →L[ℂ] Hs d} 
open Poisson
variable {X : Type} {i : Fin n} {idx : X → RowIndex d × Bool}
    {v₀ : X → ℝ} {active : Set X}
variable [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {F : ℝ × Ω → X → ℂ} {m j : ℕ}

open JointRows
variable [NeZero (d-1)] {R W N₀ H₀ L₀ : ℝ} {τ : ℝ≥0}


variable {s : ℝ} {P : ℕ}

structure GridScale (P : ℕ) (s N N₀ : ℝ) (m j : ℕ) : Prop where
  scale : 4 < s
  lower : s^P ≤ N₀
  upper : N₀ ≤ 2*s^P
  coarse : m ≤ N₀^2
  positive : 1 ≤ m
  fine : 1 ≤ j
  matchsq : N^2 = j*N₀^2
  ordered : N₀ ≤ N

set_option maxRecDepth 4096
namespace GridScale

variable (h : GridScale P s N N₀ m j)
include h

lemma positive_coarse : 1 ≤ N₀ :=
  (one_le_pow₀ (by linarith [h.scale] : 1 ≤ s)).trans h.lower

lemma fine_bound (hP : 72*68*A ≤ P) :
    ((s^68)^72)^A ≤ N₀ := by
  have hp : 1 ≤ s := by linarith [h.scale]
  refine le_trans ?_ h.lower
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast_mul (by positivity),
    ←Real.rpow_natCast s P]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num;linarith)

lemma large : 4 < s^68 :=
  h.scale.trans_le (le_self_pow₀ (by linarith [h.scale] : 1 ≤ s) (by decide : (68:ℕ) ≠ 0))

lemma exceeds (hP : 1 ≤ P) : s ≤ N₀ :=
  (le_self_pow₀ (by linarith [h.scale]) (by omega : P ≠ 0)).trans h.lower

lemma absorb (hc : 0 < H) (hs : H*((1+P)*7)^7 ≤ s) :
    H*log (2*N₀)^7 ≤ s^2 := by
  have h₁ := h.scale
  have h₂ := h.positive_coarse
  have hx : 0 < s := by linarith
  have hz : log (2*N₀) ≤ (1+P)*7*s^(1/7:ℝ) := by
    have hi : 2*N₀ ≤ s*s^P :=
      (mul_le_mul_of_nonneg_left h.upper (by norm_num : (0:ℝ) ≤ 2)).trans
        (by nlinarith only [mul_le_mul_of_nonneg_right h₁.le (pow_nonneg hx.le P)])
    refine (Real.log_le_log (by positivity) hi).trans ?_
    rw [log_mul hx.ne' (by positivity),log_pow]
    linarith only [mul_le_mul_of_nonneg_left (log_le_rpow_div hx.le
      (by norm_num : (0:ℝ) < 1/7)) (by positivity : 0 ≤ 1+(P:ℝ))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (by linarith)) hz 7) hc.le).trans ?_
  rw [mul_pow,←rpow_mul_natCast hx.le,show (1/7:ℝ)*(7:ℕ)=1 by norm_num,rpow_one,
    ←mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right hs hx.le

lemma relative (hh : J.VectorTheory hb H δ A)
    (hP : 72*68*A ≤ P)
    (hw : LatticeTest J C B H₀ L₀ N₀ (s^68)⁻¹)
    (hL : 2+|t|+|t| ≤ L)
    (hs : costFactor A H L H₀*((1+P)*7)^7 ≤ s)
    (hτ : ((s^68)^7)⁻¹ ≤ τ) (hτ' : τ ≤ 1) :
    weightedCost κ N (meshWeight m j) (J.relativeMean hb hw.window.positive N 0 (τ*t)) ≤
      (τ:ℝ)*(s^66)⁻¹*(N^2/((m*j:ℕ):ℝ)) := by
  have hv := h.large
  have hu : s^68 ≤ (s^68)^72 :=
    le_self_pow₀ (by linarith) (by decide : (72:ℕ) ≠ 0)
  have hp := h.fine_bound hP
  have hg := hh.power.growth
  have ht := abs_nonneg t
  have ht₁ : |(τ:ℝ)*t| ≤ |t| := by
    rw [abs_mul,abs_of_nonneg τ.coe_nonneg]
    exact mul_le_of_le_one_left ht (by exact_mod_cast hτ')
  have hd : Reference J hb H δ A ((s^68)^72) N₀ := ⟨hh,hv.trans_le hu,hp⟩
  have he : Reference J hb H δ A ((s^68)^72) N := ⟨hh,hv.trans_le hu,hp.trans h.ordered⟩
  obtain ⟨ha,ha'⟩ := accuracy hv
  obtain ⟨hv',hk,hk'⟩ := margin_admissible hv hg hp
  refine (he.weighted hd hv hu ha (by linarith) (by linarith : 2+|↑τ*t|+|↑τ*t| ≤ L)
    h.coarse h.positive h.matchsq hk hk' hw).trans ?_
  have hc := hw.constants.one
  have hl : 1 ≤ L := by linarith
  refine (budget_rate hv hg hh.one hc (by linarith : |t| ≤ L) hl hv' hw.log h.positive h.coarse
    hτ (by exact_mod_cast hτ')).trans ?_
  have hx : 0 < s := by linarith [h.scale]
  have hj : (0:ℝ) < j := by exact_mod_cast h.fine
  have hm : (0:ℝ) < m := by exact_mod_cast h.positive
  have hz := h.absorb (factor_positive hg hh.one hl hc) hs
  have ht₂ : costFactor A H L H₀*timeScale (s^68) N₀ τ m =
      (τ:ℝ)*(s^68)⁻¹*(costFactor A H L H₀*log (2*N₀)^7)*(N₀^2/m) := by
    unfold timeScale;ring
  rw [ht₂,h.matchsq,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (τ:ℝ)*(s^68)⁻¹))
    (by positivity : 0 ≤ N₀^2/m)).trans_eq ?_
  field_simp

end GridScale
end Kpz.ModeExclusion.Quantum
