import Kpz.YangianBoundary.Rename
import Kpz.YangianBoundary.EdgeVariation

/-!
# The local endpoint operator of a hierarchy flow

Multiplying a logarithmic derivative by the spectral variable
lowers the Taylor index. The resulting flow controls the entire
nonconstant contribution from the endpoint.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic
open scoped ContDiff

def lower : Flows →ₗ[ℝ] Flows :=
  Finsupp.linearCombination ℝ fun n => (n:ℝ) • axis (n-1)

lemma lower_sum (x : Flows) :
    lower x = ∑ n ∈ x.support, x n • (n:ℝ) • axis (n-1) := rfl

lemma width_lower (x : Flows) : width (lower x) ≤ width x := by
  apply width_le.mpr
  intro k hk
  by_contra! hh
  rw [Finsupp.mem_support_iff,lower_sum] at hk
  apply hk
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hw := width_le.mp (le_refl (width x)) i hi
  simp [axis,show i-1 ≠ k by omega]

section Index

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ℝ → Mat ι}

def coefficients (x : Flows) (f : ℝ → Mat ι) :=
  ∑ n ∈ x.support, x n • jet f n

omit [DecidableEq ι] in
lemma coefficients_const (x : Flows) (A : Mat ι) :
    coefficients x (fun _ => A) = x 0 • A := by
  rw [coefficients,Finset.sum_eq_single 0]
  · rw [jet_const,ite_eq_left rfl]
  · intro n _ hn
    rw [jet_const,ite_eq_right hn,smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_smul]

omit [DecidableEq ι] in
lemma coefficients_add {g : ℝ → Mat ι} (x : Flows) (hf : Smooth f) (hg : Smooth g) :
    coefficients x (fun t => f t + g t) = coefficients x f + coefficients x g := by
  simp only [coefficients,jet,fun n => iteratedDeriv_fun_add
    (smooth_at hf n 0) (smooth_at hg n 0),smul_add,Finset.sum_add_distrib]

omit [DecidableEq ι] in
lemma coefficients_map {κ : Type} [Fintype κ] (x : Flows) (hf : Smooth f)
    (T : Mat ι →ₗ[ℝ] Mat κ) :
    coefficients x (fun t => T (f t)) = T (coefficients x f) := by
  simp only [coefficients,jet,map_sum,map_smul,iterated_linear T hf]

lemma variable_derivative (hf : Smooth f) (n : ℕ) :
    iteratedDeriv n (fun t => t • f t) 0 = (n:ℝ) • iteratedDeriv (n-1) f 0 := by
  have hi : ContDiff ℝ ∞ (fun t : ℝ => t) := contDiff_id
  have h (k : ℕ) : iteratedDeriv k (fun t : ℝ => t) 0 =
      if k = 1 then 1 else 0 := by
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_succ',iteratedDeriv_const]
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Mat ι)
  have ht (k : ℕ) : iteratedDeriv k (fun t : ℝ => t • (1 : Mat ι)) 0 =
      if k = 1 then 1 else 0 := by
    have he := Variation.linear T hi k 0
    rw [h] at he
    by_cases hc : k = 1
    · rw [ite_eq_left hc] at he ⊢
      exact he.trans (one_smul ℝ _)
    · rw [ite_eq_right hc] at he ⊢
      exact he.trans (map_zero T)
  have hg : Smooth (fun t : ℝ => t • (1 : Mat ι)) := T.contDiff
  rw [show (fun t => t • f t) = fun t => (t • (1 : Mat ι)) * f t
      from funext fun t => by rw [smul_mul_assoc,one_mul],
    iteratedDeriv_fun_mul (smooth_at hg n 0) (smooth_at hf n 0),
    Finset.sum_eq_single 1]
  · simp [ht, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  · intro i _ hi'
    simp [ht,hi']
  · intro hn
    simp at hn
    simp [hn]

end Index

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {p : Fin L}

def energy (l : Word p) (t : ℝ) := Complex.I • logarithm Q l t

omit [NeZero d] in
lemma energy_smooth (l : Word p) : Smooth (energy Q l) := by
  unfold energy
  exact smooth_linear ((Complex.I • LinearMap.id : Mat (Cfg d L) →ₗ[ℂ] Mat (Cfg d L)).restrictScalars ℝ)
    (smooth_log Q l)

omit [NeZero d] in
lemma energy_jet (l : Word p) (n : ℕ) :
    jet (energy Q l) n = order Q l n := by
  rw [jet,order]
  exact iterated_linear ((Complex.I • LinearMap.id : Mat (Cfg d L) →ₗ[ℂ] Mat (Cfg d L)).restrictScalars ℝ)
    (smooth_log Q l) n 0

omit [NeZero d] in
lemma evaluate (l : Word p) (x : Flows) :
    coefficients x (energy Q l) = interaction Q l x := by simp only [coefficients,energy_jet,interaction_sum]

omit [NeZero d] in
lemma evaluate_lower (l : Word p) (x : Flows) :
    coefficients x (fun t => t • energy Q l t) = interaction Q l (lower x) := by
  rw [coefficients,lower_sum,map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul,map_smul,jet,variable_derivative (energy_smooth Q l)]
  have he : interaction Q l (axis (n-1)) = order Q l (n-1) := by simp [interaction,axis]
  rw [he,← energy_jet]
  rfl

def endpoint (l : Word p) (x : Flows) (A : ChainOp d L) :=
  x 0 • A + (-Complex.I) • adM A (interaction Q l (lower x))

def response (A : ChainOp d L) (l : Word p) (t : ℝ) :=
  A + (-Complex.I) • adM A (t • energy Q l t)

omit [NeZero d] in
lemma response_coeff (l : Word p) (x : Flows) (A : ChainOp d L) :
    coefficients x (response Q A l) = endpoint Q l x A := by
  let T := ((-Complex.I) • adM A).restrictScalars ℝ
  have h : Smooth (fun t => t • energy Q l t) := contDiff_id.smul (energy_smooth Q l)
  show coefficients x (fun t => A + T (t • energy Q l t)) = _
  rw [coefficients_add _ contDiff_const (smooth_linear T h),coefficients_const,
    coefficients_map x h T,evaluate_lower]
  rfl

end Kpz.Yangian.BoundaryRow
