module

public import Mbl.Heisenberg.Current
public import Mbl.Heisenberg.Thermal.Imaginary

/-!
# Exponential weighting from a small local commutator

For a local correction to a half-chain charge one must avoid an
exponential loss in the volume. Differentiating the conjugated
Hamiltonian localizes this cost to the support of the current.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Transport NormedSpace Thermal
open scoped Matrix.Norms.L2Operator

section Weight

variable {A : Type*} [CStarAlgebra A] {G Q F D M : A} {L ε R : ℝ}

/-- The derivative of the weighted Hamiltonian sees just the commutator.
The part of Q commuting with this commutator costs nothing. -/
theorem weight_difference (hq : Q = D + F) (hf : Commute D F)
    (hc : Commute F (G*Q-Q*G)) (hl : ‖D‖ ≤ L) :
    ‖imag Q G (-1/2) - G‖ ≤ Real.exp L * ‖G*Q-Q*G‖ / 2 := by
  have hd (u : ℝ) :
      HasDerivAt (imag Q G) (imag Q (Q*G-G*Q) u) u := by
    have he : Q * imag Q G u - imag Q G u * Q = imag Q (Q*G-G*Q) u := by
      unfold imag
      rw [← mul_assoc, ← mul_assoc, ((Commute.refl Q).smul_right u).exp_right.eq,
        mul_assoc _ (exp _) Q, ((Commute.refl Q).smul_left (-u)).exp_left.eq]
      simp only [sub_mul,mul_sub,mul_assoc]
    rw [← he]
    exact imag_derivative _ _ _
  have hl' := (norm_nonneg _).trans hl
  have hn (u : ℝ) (hu : u ∈ Set.Icc (-1/2 : ℝ) 0) :
      ‖imag Q (Q*G-G*Q) u‖ ≤ Real.exp L * ‖G*Q-Q*G‖ := by
    rw [← neg_sub (G*Q) (Q*G), imag,mul_neg,neg_mul,norm_neg]
    refine (local_tilted_error hq hf hc hl u).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    apply mul_le_of_le_one_left hl'
    rw [abs_of_nonpos hu.2]
    linarith [hu.1]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (-1/2 : ℝ) 0) (f := imag Q G) (f' := fun u => imag Q (Q*G-G*Q) u)
    (fun u _ => (hd u).hasDerivWithinAt) hn (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by norm_num)) (Set.left_mem_Icc.mpr (by norm_num))
  rw [imag_zero,sub_zero,Real.norm_eq_abs,abs_of_neg (by norm_num : (-1/2:ℝ) < 0)] at h
  exact h.trans_eq (by ring)

/-- Evolving the weighted Hamiltonian amounts to conjugating the
propagator by the same weight. -/
theorem weighted_propagator (G Q : A) (s t : ℝ) :
    imag Q (propagator G t) s = propagator (imag Q G s) t := by
  have hinv : exp ((-s) • Q) * exp (s • Q) = 1 := by
    simpa only [neg_neg] using exp_tilt_cancel Q (-s)
  have h : SemiconjBy (exp (s • Q)) (t • (Complex.I • G))
      (t • (Complex.I • imag Q G s)) := by
    rw [SemiconjBy, imag, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_assoc _ (exp ((-s) • Q)),hinv,mul_one]
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [imag,propagator,h.exp_right.eq,mul_assoc,exp_tilt_cancel,mul_one]
  rfl

theorem weighted_motion (hG : IsSelfAdjoint G) (hc : Commute M Q)
    (hr : ‖M-Q‖ ≤ R) (he : ‖imag Q G (-1/2) - G‖ ≤ ε) (t : ℝ) :
    ‖imag M (propagator G t) (-1/2)‖ ≤ Real.exp (R + |t| * ε) := by
  let s : ℝ := -1/2
  let U := exp (s • M) * exp ((-s) • Q)
  let V := exp (s • Q) * exp ((-s) • M)
  have hinv : exp ((-s) • Q) * exp (s • Q) = 1 := by
    simpa only [neg_neg] using exp_tilt_cancel Q (-s)
  have hi (X : A) : imag M X s = U * imag Q X s * V := by
    unfold U V imag
    simp only [mul_assoc]
    rw [← mul_assoc (exp ((-s) • Q)),hinv, one_mul,
      ← mul_assoc (exp ((-s) • Q)),hinv,one_mul]
  rw [hi,weighted_propagator]
  have hU : ‖U‖ ≤ Real.exp (R/2) := by
    convert exp_tilt_distance hc hr s using 2
    unfold s
    norm_num
    ring
  have hV : ‖V‖ ≤ Real.exp (R/2) := by
    convert exp_tilt_distance hc.symm ((norm_sub_rev _ _).trans_le hr) s using 2
    unfold s
    norm_num
    ring
  have hh := tilted_propagator_change (E := imag Q G s - G) (T := 1) (T' := 1)
    (M := U) (M' := V) hG (Commute.one_right _) (one_mul _) (one_mul _)
    (by simpa only [one_mul,mul_one] using he : ‖1 * (imag Q G s - G) * 1‖ ≤ ε)
    (by rw [mul_one]; exact hU : ‖U*1‖ ≤ Real.exp (R/2)) (by rw [one_mul]; exact hV) t
  rwa [add_sub_cancel] at hh

end Weight

variable {Λ : Finset ℤ} {W R ε : ℝ} {ω : ℤ → ℝ} {x : ℤ}

/-- A bound on the exponential moment of the count for any initial
configuration. Only the local piece of the charge contributes to the
exponent multiplying the commutator norm. -/
theorem NearCut.propagator_bound (h : NearCut Λ W ω x R ε) (t : ℝ) :
    ‖imag (left Λ x) (propagator (H Λ W ω) (-t)) (-1/2)‖ ≤
      Real.exp (R + |t| * (Real.exp 1 * ε / 2)) := by
  obtain ⟨y,l,hxy,hr,D,_,hs,hb,hc⟩ := h
  let Q := left Λ y + D
  have hD (i : ℤ) (hi : i ≤ y) : Commute (left Λ i) D :=
    left_commute_supported hs (fun _ hu => hi.trans_lt (mem_Ioc.mp hu).1)
  have hq : Q = (number Λ y + D) + left Λ (y-1) := by
    unfold Q
    rw [← left_step]
    abel
  have hd : ‖number Λ y + D‖ ≤ 1 + l :=
    (norm_add_le _ _).trans (add_le_add (number_norm_le _ _) hb)
  have hdf : Commute (number Λ y + D) (left Λ (y-1)) := by
    rw [← left_step]
    exact ((left_commute _ _ _).sub_left (Commute.refl _)).add_left
      (hD _ (by omega)).symm
  have hf := left_commute_supported (x := y-1) (corrected_support hs W ω)
    (fun i hi => by have := (mem_Icc.mp hi).1; omega)
  have he := (weight_difference hq hdf hf hd).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_left_comm (Real.exp _), ← Real.exp_add, add_neg_cancel_right, mul_comm ε] at he
  have hd' : ‖left Λ x - Q‖ ≤ R := by
    rw [norm_sub_rev,show Q - left Λ x = (left Λ y-left Λ x) + D by unfold Q; abel]
    exact (norm_add_le _ _).trans ((add_le_add (left_sub_norm hxy Λ) hb).trans (by linarith))
  simpa only [abs_neg] using weighted_motion (H_selfAdjoint Λ W ω)
    ((left_commute Λ x y).add_right (hD x hxy)) hd' he (-t)

end Mbl.Heisenberg
