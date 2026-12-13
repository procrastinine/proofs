module

public import Quench.Protocol.Normal

/-!
# Approaching a real boundary

An explicit exponential factor equals one at the center of the
diameter. On the lower semicircle its modulus is at most exp(−Nr²).
The maximum principle then compares the value at −is to the data
on the diameter, with a remainder exp(−N(r−s)²).
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Metric

def down (s : ℝ) : ℂ := -(s:ℂ)*I

def halfDisk (r : ℝ) := closedBall (0:ℂ) r ∩ {z | z.im ≤ 0}

def barrier (r N : ℝ) (z : ℂ) := exp (-(N:ℂ) * (z^2 + (2*r*I)*z))

variable {r s K δ N : ℝ} {f : ℂ → ℂ}

theorem down_re (s : ℝ) : (down s).re = 0 := by simp [down]
theorem down_im (s : ℝ) : (down s).im = -s := by simp [down]
theorem down_norm (s : ℝ) : ‖down s‖ = |s| := by simp [down]

theorem halfDisk_mem {z : ℂ} : z ∈ halfDisk r ↔ ‖z‖ ≤ r ∧ z.im ≤ 0 := by
  simp [halfDisk,mem_closedBall]

theorem halfDisk_closure (r : ℝ) : closure (halfDisk r) = halfDisk r :=
  (isClosed_closedBall.inter (isClosed_le continuous_im continuous_const)).closure_eq

theorem halfDisk_boundary {z : ℂ} (h : z ∈ frontier (halfDisk r)) :
    z ∈ halfDisk r ∧ (‖z‖ = r ∨ z.im = 0) := by
  have hh := frontier_subset_closure h
  rw [halfDisk_closure] at hh
  refine ⟨hh,?_⟩
  rcases frontier_inter_subset _ _ h with ht|ht
  · exact Or.inl (by simpa [mem_sphere] using
      (frontier_closedBall_subset_sphere ht.1))
  · exact Or.inr (frontier_le_subset_eq continuous_im continuous_const ht.2)

theorem barrier_norm (r N : ℝ) (z : ℂ) :
    ‖barrier r N z‖ = Real.exp (-(N*(z.re^2-z.im^2-2*r*z.im))) := by
  rw [barrier,norm_exp]
  simp [mul_re,mul_im,sq]
  ring_nf
  simp

theorem barrier_diameter (r : ℝ) (hN : 0 ≤ N) (x : ℝ) : ‖barrier r N x‖ ≤ 1 := by
  rw [barrier_norm,ofReal_im,Real.exp_le_one_iff]
  simp [mul_nonneg hN (sq_nonneg _)]

theorem barrier_arc (hN : 0 ≤ N) {z : ℂ} (hz : ‖z‖ = r) (hy : z.im ≤ 0) :
    ‖barrier r N z‖ ≤ Real.exp (-(N*r^2)) := by
  rw [barrier_norm,Real.exp_le_exp,neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hN
  have hu := (abs_le.mp ((abs_im_le_norm z).trans_eq hz)).1
  have hh := Complex.sq_norm z
  rw [hz,normSq_apply] at hh
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hy (show 0 ≤ r+z.im by linarith)]

theorem barrier_bound (hf : Differentiable ℂ f) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hb : ∀ z ∈ halfDisk r, ‖f z‖ ≤ K) (hd : ∀ x : ℝ, |x| ≤ r → ‖f x‖ ≤ δ)
    (hN : 0 ≤ N) (hs : s ∈ Icc 0 r) :
    ‖f (down s)‖ ≤ δ * Real.exp (N*(2*r*s-s^2)) + K * Real.exp (-(N*(r-s)^2)) := by
  let G := fun z => f z * barrier r N z
  have hg : Differentiable ℂ G := hf.mul (by unfold barrier;fun_prop)
  have hz : down s ∈ closure (halfDisk r) := by
    rw [halfDisk_closure,halfDisk_mem,down_norm,down_im,abs_of_nonneg hs.1]
    exact ⟨hs.2,neg_nonpos.mpr hs.1⟩
  have hh : ‖G (down s)‖ ≤ δ + K * Real.exp (-(N*r^2)) := by
    refine norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall.subset inter_subset_left) hg.diffContOnCl ?_ hz
    intro z ht
    dsimp only [G]
    rw [norm_mul]
    obtain ⟨hm,hh⟩ := halfDisk_boundary ht
    rcases hh with he|he
    · exact (mul_le_mul (hb z hm) (barrier_arc hN he (halfDisk_mem.mp hm).2)
        (norm_nonneg _) hK).trans (le_add_of_nonneg_left hδ)
    have he' : z = (z.re:ℂ) := by simpa [he] using (re_add_im z).symm
    rw [he']
    exact (mul_le_of_le_one_right (norm_nonneg _) (barrier_diameter r hN _)).trans
      ((hd _ ((abs_re_le_norm z).trans (halfDisk_mem.mp hm).1)).trans
        (le_add_of_nonneg_right (by positivity)))
  dsimp only [G] at hh
  rw [norm_mul,barrier_norm,down_re,down_im,
    show (0:ℝ)^2-(-s)^2-2*r*(-s)=2*r*s-s^2 by ring,
    Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _),add_mul,mul_assoc K,← Real.exp_add,
    show -(N*r^2)+N*(2*r*s-s^2)=-(N*(r-s)^2) by ring] at hh
  exact hh

end Quench.Protocol
end
