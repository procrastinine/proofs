module

public import Kpz.Profile.WavePhaseMeasure
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Quantitative control of the oblique residues

For nonorthogonal lines the overlap controls the norm of the oblique
projection. Both residues at a nearby spectral parameter are bounded
by the displacement times this same inverse square root of the overlap.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

/-- The two compression identities for a pair of unit lines, with
positive overlap `c`. -/
structure LinePair {F : Type*} [Ring F] [Algebra ℂ F] [StarRing F] (E Q : F) (c : ℝ) :
    Prop where
  left : IsStarProjection E
  right : IsStarProjection Q
  first : E*Q*E = (c:ℂ) • E
  second : Q*E*Q = (c:ℂ) • Q
  pos : 0 < c

def cost (c : ℝ) : ℝ := (√c)⁻¹

structure Nearby (w z : ℂ) : Prop where
  start : 0 < w.im
  close : ‖z-w‖ ≤ w.im/2

variable {F : Type*} [NormedRing F] [NormedAlgebra ℂ F] [StarRing F] [CStarRing F]
  {E Q : F} {c : ℝ} {w z v : ℂ}

omit [CStarRing F] in
lemma LinePair.swap (h : LinePair E Q c) : LinePair Q E c :=
  ⟨h.right,h.left,h.second,h.first,h.pos⟩

lemma LinePair.product (h : LinePair E Q c) : ‖E*Q‖ ≤ √c := by
  have hq : Q*Q = Q := h.right.isIdempotentElem
  have hs : E*Q*star (E*Q) = (c:ℂ) • E := by
    rw [star_mul, h.right.isSelfAdjoint.star_eq, h.left.isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc E Q Q, hq, h.first]
  rw [Real.le_sqrt (norm_nonneg _) h.pos.le, sq, ← CStarRing.norm_self_mul_star, hs,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  exact mul_le_of_le_one_right h.pos.le (h.left.norm_le E)

lemma LinePair.oblique_bound (h : LinePair E Q c) :
    ‖oblique (c:ℂ) E Q‖ ≤ cost c := by
  rw [oblique, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  refine (mul_le_mul_of_nonneg_left h.product (by have := h.pos; positivity)).trans_eq ?_
  have hp := Real.sqrt_pos_of_pos h.pos
  unfold cost
  have hc := h.pos
  field_simp
  exact Real.sq_sqrt hc.le

lemma Nearby.bounds (h : Nearby w z) : w.im/2 ≤ z.im ∧ z.im ≤ 3*w.im/2 := by
  have hh := (Complex.abs_im_le_norm (z-w)).trans h.close
  rw [Complex.sub_im,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

lemma Nearby.finish (h : Nearby w z) : 0 < z.im := (half_pos h.start).trans_le h.bounds.1

lemma height_norm (hw : 0 < w.im) : ‖height w‖ = 2*w.im := by
  rw [height_eq,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem mass_real (w z : ℂ) (c : ℝ) :
    mass w z (c:ℂ) = ((‖z-w‖^2 + (2*w.im)*(2*z.im)*c : ℝ) : ℂ) := by
  rw [mass, height_eq, height_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  linear_combination -(2:ℂ)*w.im*(2*z.im)*c * Complex.I_sq

lemma Nearby.mass_pos (h : Nearby w z) (hc : 0 < c) :
    0 < ‖z-w‖^2 + (2*w.im)*(2*z.im)*c := by
  have := h.start
  have := h.finish
  positivity

lemma Nearby.nonzero (h : Nearby w z) (hc : 0 < c) : mass w z (c:ℂ) ≠ 0 := by
  rw [mass_real]
  exact Complex.ofReal_ne_zero.mpr (h.mass_pos hc).ne'

lemma Nearby.mass_norm (h : Nearby w z) (hc : 0 < c) :
    ‖mass w z (c:ℂ)‖ = ‖z-w‖^2 + (2*w.im)*(2*z.im)*c := by
  rw [mass_real, Complex.norm_real, Real.norm_of_nonneg (h.mass_pos hc).le]

private theorem scalar_residue {r s t c : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hc : 0 < c) (hrs : r ≤ 4*s) :
    r*t*t/(t^2+r*s*c) + r*s*t/(t^2+r*s*c)*√c ≤ 2*t*cost c := by
  have h₀ := Real.sqrt_pos_of_pos hc
  have h₁ : 0 < t^2+r*s*c := by positivity
  have he := Real.sq_sqrt hc.le
  have h₂ : r*t*√c ≤ t^2+r*s*c := by
    have hz := sq_nonneg (2*t-r*√c)
    have hh := mul_le_mul_of_nonneg_right hrs (by positivity : 0 ≤ r*c)
    nlinarith only [hz,hh,congrArg (fun x => r^2*x) he]
  rw [cost, ← mul_div_right_comm, ← add_div, ← div_eq_mul_inv,
    div_le_div_iff₀ h₁ h₀]
  have hh := mul_le_mul_of_nonneg_right h₂ ht
  nlinarith only [hh, congrArg (fun x => r*s*t*x) he, mul_nonneg (sq_nonneg t) ht]

theorem LinePair.bound_A (h : LinePair E Q c) (hn : Nearby w z) :
    ‖residueA w z (c:ℂ) E Q‖ ≤ 2*‖z-w‖*cost c := by
  have hw := hn.start
  have hz := hn.finish
  have hc := h.pos
  unfold residueA
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,norm_div,norm_mul,Complex.norm_conj,height_norm hw,height_norm hz,
    hn.mass_norm hc]
  refine (add_le_add (mul_le_of_le_one_right (by positivity) (h.right.norm_le _))
    (mul_le_mul_of_nonneg_left h.product (by positivity))).trans ?_
  exact scalar_residue (by positivity) (by positivity) (norm_nonneg _) hc
    (by linarith only [hn.bounds.1,hw])

theorem LinePair.bound_C (h : LinePair E Q c) (hn : Nearby w z) :
    ‖residueC w z (c:ℂ) E Q‖ ≤ 2*‖z-w‖*cost c := by
  have hw := hn.start
  have hz := hn.finish
  have hc := h.pos
  unfold residueC
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul,norm_div,norm_mul,norm_neg,Complex.norm_conj,height_norm hw,height_norm hz,
    hn.mass_norm hc]
  rw [mul_comm (2*w.im) (2*z.im)]
  refine (add_le_add (mul_le_of_le_one_right (by positivity) (h.left.norm_le _))
    (mul_le_mul_of_nonneg_left h.swap.product (by positivity))).trans ?_
  exact scalar_residue (by positivity) (by positivity) (norm_nonneg _) hc
    (by linarith only [hn.bounds.2,hw])

theorem LinePair.bound_residues (h : LinePair E Q c) (hn : Nearby w z) :
    ‖residueA w z (c:ℂ) E Q‖ + ‖residueC w z (c:ℂ) E Q‖ ≤ 4*‖z-w‖*cost c := by
  linarith only [h.bound_A hn, h.bound_C hn]

theorem LinePair.distance (h : LinePair E Q c) (hn : Nearby w z)
    (hv : v ≠ w) (hv' : v ≠ conj z) {M : ℝ} (hp : 0 ≤ M)
    (hw : ‖(v-w)⁻¹‖ ≤ M) (hz : ‖(v-conj z)⁻¹‖ ≤ M) :
    ‖conjugator w z (c:ℂ) v E Q - 1‖ ≤ M * (4*‖z-w‖*cost c) := by
  rw [residues h.left.isIdempotentElem h.first (hn.nonzero h.pos) hv hv',
    add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h.bound_residues hn) hp

end Kpz.Profile.PhaseWord
