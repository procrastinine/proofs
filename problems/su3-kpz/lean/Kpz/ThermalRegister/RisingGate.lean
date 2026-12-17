import Kpz.ThermalRegister.RisingBasis
import Kpz.ThermalRegister.CurrentUniform
import Kpz.Yangian.QuadraticCost

/-!
# Uniform local costs of the Hermitian parts of a quadratic gate

For u at least s the normalized coefficients of the two scaled
couplings are bounded independently of the auxiliary dimension.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

def scalarA (s : ℕ) (h u : ℝ) : ℂ := (((u^2+c s h)/r s h u:ℝ):ℂ)
def scalarB (s : ℕ) (h u : ℝ) : ℂ := ((u*s/r s h u:ℝ):ℂ)
def scalarC (s : ℕ) (h u : ℝ) : ℂ := (((s:ℝ)^2/(2*r s h u):ℝ):ℂ)
def scalarD (s : ℕ) (h u : ℝ) : ℂ := (((s:ℝ)^2/r s h u:ℝ):ℂ)

lemma scalar_bounds (hh : 0 < h) (hs : 1 ≤ s) {u : ℝ} (hu : (s:ℝ) ≤ u) :
    ‖scalarA s h u‖ ≤ 1 + size h ∧ ‖scalarB s h u‖ ≤ 1 ∧
    ‖scalarC s h u‖ ≤ 1 ∧ ‖scalarD s h u‖ ≤ 1 := by
  have hv : 0 < u := lt_of_lt_of_le (by exact_mod_cast hs : 0 < (s:ℝ)) hu
  have hr := r_pos s hh u
  have hl : u^2 ≤ r s h u := by linarith [r_lower s h u,width_sub_pos s hh]
  have he : (s:ℝ)^2 ≤ r s h u := (pow_le_pow_left₀ (by positivity) hu 2).trans hl
  have hc : 0 ≤ c s h := by unfold c; positivity
  simp only [scalarA,scalarB,scalarC,scalarD,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (u^2+c s h)/r s h u by positivity),
    abs_of_nonneg (show 0 ≤ u*s/r s h u by positivity),
    abs_of_nonneg (show 0 ≤ (s:ℝ)^2/(2*r s h u) by positivity),
    abs_of_nonneg (show 0 ≤ (s:ℝ)^2/r s h u by positivity)]
  refine ⟨?_,(div_le_one hr).mpr ?_,(div_le_one (by positivity)).mpr (by linarith),
    (div_le_one hr).mpr he⟩
  · rw [div_le_iff₀ hr,add_mul,one_mul]
    exact add_le_add hl ((Kpz.ThermalRegister.Response.c_le hh hs).trans
      (mul_le_mul_of_nonneg_left he (size_pos hh).le))
  exact (mul_le_mul_of_nonneg_left hu hv.le).trans (by rwa [←sq])

def partA (u : ℝ) (i : Fin n) : Joint α d n :=
  scalarA s h u • 1 - scalarC s h u •
    (thA i (P.scaled false) * thA i (P.scaled false))

def partB (u : ℝ) (i : Fin n) : Joint α d n :=
  scalarB s h u • thA i (P.scaled false) - scalarD s h u • thA i (P.scaled true)

lemma partA_herm (u : ℝ) (i : Fin n) : (P.partA u i)ᴴ = P.partA u i := by
  simp [partA,scalarA,scalarC,← thA_conjTranspose,scaled,P.hermW]

lemma partB_herm (u : ℝ) (i : Fin n) : (P.partB u i)ᴴ = P.partB u i := by
  simp [partB,scalarB,scalarD,← thA_conjTranspose,scaled,P.hermW,P.hermY]

lemma parts (hs : 1 ≤ s) (u : ℝ) (i : Fin n) :
    (P.gate u).Rg i = P.partA u i + Complex.I • P.partB u i := by
  have hz : (s:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  have h₁ : ((s:ℂ)^2/(2*r s h u)) * ((s:ℂ)⁻¹ * (s:ℂ)⁻¹) =
      (r s h u:ℂ)⁻¹ * (1/2) := by field_simp
  have h₂ : ((u:ℂ)*s/r s h u) * (s:ℂ)⁻¹ = (r s h u:ℂ)⁻¹ * (u:ℂ) := by field_simp
  have h₃ : ((s:ℂ)^2/r s h u)*((s:ℂ)^2)⁻¹ = (r s h u:ℂ)⁻¹ := by field_simp
  simp only [Gate.Rg,gate,L,partA,partB,scalarA,scalarB,scalarC,scalarD,
    scaled,Bool.false_eq_true,ite_false,ite_true,map_smul,map_add,map_sub,map_one,
    map_pow,sq (thA i P.W),Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_ofNat,h₁,h₂,h₃]
  simp only [div_eq_mul_inv]
  module

def partCost (V : Rep G (Fin d)) (h : ℝ) :=
  1 + size h + 2*(couplingCost V h)^2 + 2*couplingCost V h

lemma partCost_one [NeZero d] (hv : 0 < V.cT) (hh : 0 < h) :
    1 ≤ partCost V h := by
  have hu := couplingCost_pos hv hh
  have ht := size_pos hh
  unfold partCost
  linarith [sq_nonneg (couplingCost V h)]

variable [NeZero d] [Nonempty α]

theorem part_cost (hv : 0 < V.cT) (hs : 1 ≤ s) {u : ℝ} (hu : (s:ℝ) ≤ u)
    (i : Fin n) :
    Cost (P.directions (Cfg d n)) (2*baseRadius V h) (s:ℝ)⁻¹ i
      (4*baseRadius V h) (partCost V h) (P.partA u i) ∧
    Cost (P.directions (Cfg d n)) (2*baseRadius V h) (s:ℝ)⁻¹ i
      (4*baseRadius V h) (partCost V h) (P.partB u i) := by
  have hd := baseRadius_pos V h
  have ht := size_pos P.pos
  have ht' := couplingCost_pos hv P.pos
  have h₁ := P.scaled_cost hv hs i false
  have h₂ := P.scaled_cost hv hs i true
  obtain ⟨ha,hb,hc,he⟩ := scalar_bounds P.pos hs hu
  constructor
  · have h₀ := Cost.one (P.directions (Cfg d n)) h₁.reg.rate h₁.scale i
      (show 0 ≤ 4*baseRadius V h by positivity)
    refine ((h₀.smul _).sub (((h₁.mul h₁).smul _).mono (by linarith) le_rfl)).mono le_rfl ?_
    unfold partCost
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (couplingCost V h))]
  refine ((h₁.smul _).sub (h₂.smul _)).mono (by linarith) ?_
  unfold partCost
  nlinarith [mul_le_mul_of_nonneg_right hb ht'.le,mul_le_mul_of_nonneg_right he ht'.le]

end Kpz.ThermalCurrent.Quadratic

