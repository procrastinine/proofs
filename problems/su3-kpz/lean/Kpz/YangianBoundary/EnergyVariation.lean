import Kpz.YangianBoundary.Endpoint

/-!
# Varying the logarithmic derivative

A factor with constant part the identity and variation −itA
changes the energy by A − it[A,h(t)]. This identity is used at
fixed volume before reducing the insertion to a bounded interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

section Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : ℝ → ℝ → Mat ι}
    {f g : ℝ → Mat ι}

omit [DecidableEq ι] in
lemma adjoint_variation (h : Variation H f g) :
    Variation (fun u t => (H u t)ᴴ) (fun t => (f t)ᴴ) (fun t => (g t)ᴴ) :=
  h.map (adjointMap ι).toContinuousLinearMap

omit [DecidableEq ι] in
lemma scalar_variation (h : Variation H f g) (z : ℂ) :
    Variation (fun u t => z • H u t) (fun t => z • f t) (fun t => z • g t) :=
  (h.map ((z • LinearMap.id : Mat ι →ₗ[ℂ] Mat ι).restrictScalars ℝ).toContinuousLinearMap).congr
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit [DecidableEq ι] in
lemma vary_coefficients (h : Variation H f g) (x : Flows) :
    Expansion (fun u => coefficients x (H u)) (coefficients x f) 0 (coefficients x g) := by
  have hs (n : ℕ) :
      Expansion (fun u => x n • jet (H u) n) (x n • jet f n) 0 (x n • jet g n) := by
    have e := (h.limit n).map ((x n) • ContinuousLinearMap.id ℝ (Mat ι))
    change Expansion (fun u => x n • jet (H u) n) (x n • jet f n)
      (x n • (0 : Mat ι)) (x n • jet g n) at e
    rwa [smul_zero] at e
  simpa only [coefficients,Finset.sum_const_zero] using Expansion.sum x.support (fun i _ => hs i)

def infinitesimal (A : Mat ι) (t : ℝ) := (-Complex.I*(t:ℂ)) • A

omit [DecidableEq ι] in
lemma infinitesimal_derivative (A : Mat ι) (t : ℝ) :
    HasDerivAt (infinitesimal A) ((-Complex.I) • A) t := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have he := (h.const_mul (-Complex.I)).smul_const A
  rw [mul_one] at he
  exact he

omit [Fintype ι] [DecidableEq ι] in
lemma infinitesimal_adjoint {A : Mat ι} (ha : Aᴴ = A) (t : ℝ) :
    (infinitesimal A t)ᴴ = -infinitesimal A t := by
  rw [infinitesimal,conjTranspose_smul,ha,Complex.star_def,map_mul,map_neg,Complex.conj_I,
    Complex.conj_ofReal,neg_neg,neg_mul,neg_smul,neg_neg]

lemma response_formula {A : Mat ι} (ha : Aᴴ = A) (hf : Smooth f)
    (t : ℝ) (hu : f t * (f t)ᴴ = 1) :
    Complex.I • (deriv (fun s => infinitesimal A s * f s) t * (f t)ᴴ +
      deriv f t * (infinitesimal A t * f t)ᴴ) =
      A + (-Complex.I) • adM A (t • (Complex.I • (deriv f t * (f t)ᴴ))) := by
  erw [((infinitesimal_derivative A t).fun_mul (smooth_diff hf t)).deriv]
  rw [
    conjTranspose_mul,infinitesimal_adjoint ha,add_mul,mul_assoc,hu,mul_one,
    mul_assoc,← mul_assoc (deriv f t),ad_apply,← Complex.coe_smul, infinitesimal]
  simp only [smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul,mul_neg,smul_neg,
    mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  module

end Matrix

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {p : Fin L} {i : Fin L}

def added (h : p ≠ i) (u : ℝ) : Letter p := ⟨i,h,u⟩

def turn (h : p ≠ i) (u : ℝ) := gate Q (added h u) 0

def normalized (h : p ≠ i) (l : Word p) (u t : ℝ) :=
  (turn Q h u)ᴴ * row Q (added h u::l) t

lemma row_variation (h : p ≠ i) (l : Word p) :
    Variation (normalized Q h l) (row Q l)
      (fun t => infinitesimal (pair h (shiftedPair Q)) t * row Q l t) := by
  refine ((gate_variation Q h).product (Variation.fixed (smooth_row Q l))).congr
    ?_ (fun t => one_mul _) ?_
  · intro u t
    rw [normalized,turn,row_cons,gate,gate,zero_sub,mul_assoc]
    rfl
  · intro t
    rw [mul_zero,add_zero]
    rfl

lemma energy_variation (h : p ≠ i) (l : Word p) :
    Variation (fun u t => Complex.I •
      (deriv (normalized Q h l u) t * (normalized Q h l u t)ᴴ))
      (energy Q l) (response Q (pair h (shiftedPair Q)) l) := by
  have hh := row_variation Q h l
  have ha : (pair h (shiftedPair Q))ᴴ = pair h (shiftedPair Q) := by rw [pair_star, shifted_herm]
  exact (scalar_variation (hh.diff.product (adjoint_variation hh)) Complex.I).congr
    (fun _ _ => rfl) (fun _ => rfl)
    (fun t => response_formula ha (smooth_row Q l) t (row_unitary Q l t).2)

end Kpz.Yangian.BoundaryRow
