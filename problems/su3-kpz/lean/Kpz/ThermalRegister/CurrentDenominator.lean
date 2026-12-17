import Kpz.ThermalRegister.CurrentVariance

/-!
# The scalar part of the renewal operator

We multiply the scalar by the square of the rapidity before taking
norms. The resulting bound is uniform on a band of reciprocal
squared rapidity. The spin error will be estimated directly, so
the scalar need never be inverted.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d₀ d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d₀)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀} {F : P.Register d u}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


open ScalarBlock

def lengthCost (L : Law) := ∑' j, L.w j * ((j+1:ℕ):ℝ)^3

lemma lengthCost_nonneg (L : Law) : 0 ≤ lengthCost L :=
  tsum_nonneg fun j => mul_nonneg (L.wpos _).le (by positivity)

def varianceCost (η : Bond d) (β : ℝ) (L : Law) (q : One d) :=
  ∑' j, L.w j * |blockVariance η β q j|

lemma varianceCost_sum (η : Bond d) (β : ℝ) (L : Law) (q : One d) :
    HasSum (fun j => L.w j * |blockVariance η β q j|) (varianceCost η β L q) := by
  apply Summable.hasSum
  simpa using blockVariance_moment η β L q 0

def scalarTerm (η : Bond d) (β : ℝ) (q : One d) (a u : ℝ) (z : ℂ) (j : ℕ) :=
  (u:ℂ)^2 * (1-z^(j+1)) + z^(j+1) * ((a:ℂ)/2 * (blockVariance η β q j:ℂ))

def denominator (η : Bond d) (β : ℝ) (L : Law) (q : One d) (a u : ℝ) (z : ℂ) :=
  ∑' j, (L.w j:ℂ) * scalarTerm η β q a u z j

lemma term_bound (η : Bond d) (β : ℝ) (L : Law) (q : One d) {a k : ℝ}
    (ha : 0 ≤ a) (hk : |k| * u^2 ≤ 1) (j : ℕ) :
    ‖(L.w j:ℂ) * scalarTerm η β q a u (ph k 1) j‖ ≤
      ((j+1:ℕ):ℝ) * L.w j + a/2 * (L.w j * |blockVariance η β q j|) := by
  rw [norm_mul,Complex.norm_of_nonneg (L.wpos _).le,scalarTerm]
  have he : ‖(u:ℂ)^2 * (1-ph k 1 ^ (j+1))‖ ≤ ((j+1:ℕ):ℝ) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    refine (mul_le_mul_of_nonneg_left (phase_bound k _) (sq_nonneg _)).trans ?_
    rw [← mul_assoc,mul_comm (u^2)]
    exact mul_le_of_le_one_left (by positivity) hk
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add he le_rfl))
    (L.wpos j).le).trans_eq ?_
  rw [norm_mul,norm_pow,norm_ph,one_pow,one_mul,norm_mul,norm_div,Complex.norm_of_nonneg ha,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  ring

theorem denominator_sum (η : Bond d) (β : ℝ) (L : Law) (q : One d) {a k : ℝ}
    (ha : 0 ≤ a) (hk : |k| * u^2 ≤ 1) :
    HasSum (fun j => (L.w j:ℂ) * scalarTerm η β q a u (ph k 1) j)
      (denominator η β L q a u (ph k 1)) ∧
      ‖denominator η β L q a u (ph k 1)‖ ≤ L.c⁻¹ + a/2 * varianceCost η β L q := by
  have hx := L.mean.add ((varianceCost_sum η β L q).mul_left (a/2))
  have hh := term_bound η β L q ha hk
  have hs := (Summable.of_norm_bounded hx.summable hh).hasSum
  exact ⟨hs,hs.norm_le_of_bounded hx hh⟩

variable [Nonempty α]

lemma spin_series (F : P.Register d u) (η : Bond d) (β : ℝ) (L : Law)
    (hz : ‖z‖ ≤ 1) (Q : Mat α) :
    HasSum (fun j : ℕ => (L.w j:ℂ) • z^(j+1) • F.blockMap η β j Q)
      (F.series η β L z Q) := by
  apply (hasSum_nat_add_iff (f := fun n : ℕ =>
    (L.physicalWeight n : ℂ) • z^n • F.blockMap η β (n-1) Q)
    (g := F.series η β L z Q) 1).mpr
  simpa only [Law.physicalWeight,Finset.sum_range_one,
    Complex.ofReal_zero,zero_smul,add_zero] using F.series_sum η β L hz Q

end Kpz.ThermalRegister.Response
