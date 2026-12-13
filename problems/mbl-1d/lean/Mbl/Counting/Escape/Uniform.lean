module

public import Mbl.Counting.Escape.Finite

/-!
# Simultaneous control at every time

A sum of label vectors over a large finite set has a large invariant
component when its interior contains many translates of a given range.
Its autocorrelation tests only displacements in the difference set.
This turns a lower bound on the conserved weight into a bound valid
at every time, including negative times.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open Finset MeasureTheory Filter Mbl.Limits
open Mbl.LateTime (mean mean_finsetSum)
open scoped Topology InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [AddGroup G] {D : Dynamics E} {e : G → E} {p : ℝ → G → ℝ}

omit [CompleteSpace E] in
private theorem diagonal (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
  rw [inner_self_eq_norm_sq_to_K]
  have hr (r : ℝ) : ((r : ℂ)^2).re = r^2 := by rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact hr _

/-- The invariant part contributes at every time, and the remainder
can cost at most its squared norm. -/
theorem time_lower (D : Dynamics E) (x : E) (t : ℝ) :
    2*D.memory x - ‖x‖^2 ≤ (⟪x,D.U t x⟫_ℂ).re := by
  have h := sq_nonneg ‖x + D.U t x - (D.conserved x + D.conserved x)‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),
    inner_add_right,inner_add_left,D.inner_conserved,D.inner_invariant] at h
  simp only [RCLike.re_to_complex,Complex.add_re,Complex.ofReal_re,LinearIsometryEquiv.norm_map,
    Dynamics.memory,diagonal] at h
  unfold Dynamics.memory
  linarith

namespace Law

variable (h : Law D e p)

include h in
omit [CompleteSpace E] in
theorem packet (S : Finset G) (t : ℝ) :
    (⟪∑ j ∈ S, e j,D.U t (∑ i ∈ S, e i)⟫_ℂ).re =
      ∑ j ∈ S, ∑ i ∈ S, p t (i-j) := by
  simp only [map_sum,inner_sum,sum_inner,Complex.re_sum,h.coefficient]

include h in
theorem packet_memory (S : Finset G) :
    D.memory (∑ i ∈ S, e i) = ∑ j ∈ S, ∑ i ∈ S, g D e (i-j) := by
  have he := D.inner_conserved (∑ i ∈ S, e i)
  rw [← Complex.ofReal_re (D.memory _),← he]
  have hs : D.conserved (∑ i ∈ S, e i) = ∑ i ∈ S, D.conserved (e i) := by
    unfold Dynamics.conserved
    rw [map_sum]
  rw [hs]
  simp only [inner_sum,sum_inner,Complex.re_sum,h.g_shift]

private theorem range_upper {S W : Finset G} {f : G → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i-j ∈ W) :
    ∑ j ∈ S, ∑ i ∈ S, f (i-j) ≤ S.card * ∑ k ∈ W, f k := by
  classical
  have hi (j : G) (hj : j ∈ S) : ∑ i ∈ S, f (i-j) ≤ ∑ k ∈ W, f k := by
    let u (i : G) := i-j
    have hh : S.image u ⊆ W := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact hw i hi j hj
    have he : Set.InjOn u S := by
      intro i _ k _ h
      simpa only [u,sub_add_cancel] using congrArg (fun a => a+j) h
    exact (sum_image (f := f) he).symm.trans_le
      (sum_le_sum_of_subset_of_nonneg hh (fun k _ _ => hf k))
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hi

private theorem range_lower {B S F : Finset G} {f : G → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hb : B ⊆ S) (hf₀ : ∀ j ∈ B, ∀ k ∈ F, k+j ∈ S) :
    B.card * (∑ k ∈ F, f k) ≤ ∑ j ∈ S, ∑ i ∈ S, f (i-j) := by
  classical
  have hi (j : G) (hj : j ∈ B) : ∑ k ∈ F, f k ≤ ∑ i ∈ S, f (i-j) := by
    let u (i : G) := i-j
    have hh : F ⊆ S.image u := fun k hk => mem_image.mpr
      ⟨k+j,hf₀ j hj k hk,add_sub_cancel_right _ _⟩
    have he : Set.InjOn u S := by
      intro i _ k _ h
      simpa only [u,sub_add_cancel] using congrArg (fun a => a+j) h
    exact (sum_le_sum_of_subset_of_nonneg hh (fun k _ _ => hf k)).trans_eq
      (sum_image (f := f) he)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb
    (fun j _ _ => sum_nonneg (fun i _ => hf (i-j))))
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hi

include h in
omit [CompleteSpace E] in
theorem packet_norm (S : Finset G) : ‖∑ i ∈ S, e i‖^2 ≤ S.card := by
  classical
  let W := (S ×ˢ S).image (fun x => x.1-x.2)
  have hw : ∀ i ∈ S, ∀ j ∈ S, i-j ∈ W :=
    fun i hi j hj => mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  have ht := h.packet S 0
  rw [D.zero,diagonal] at ht
  rw [ht]
  exact (range_upper (h.nonneg 0) hw).trans
    ((mul_le_mul_of_nonneg_left (h.bound 0 W) (Nat.cast_nonneg _)).trans_eq (mul_one _))

include h in
/-- Suppose W contains S−S, and every translate F+j with j in B lies
inside S. Then the probability of W at any time is controlled by the
averaged mass of F, with an explicit correction for the boundary. -/
theorem uniform_bound {S B F W : Finset G} (hb : B ⊆ S)
    (hf : ∀ j ∈ B, ∀ k ∈ F, k+j ∈ S)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i-j ∈ W) (t : ℝ) :
    2*(B.card : ℝ)*(∑ k ∈ F, g D e k) - S.card ≤ S.card * event p W t := by
  have hu := time_lower D (∑ i ∈ S, e i) t
  rw [h.packet,h.packet_memory] at hu
  refine le_trans ?_ (range_upper (h.nonneg t) hw)
  linarith [range_lower h.g_nonneg hb hf,h.packet_norm S]

end Law

end Mbl.Counting.Escape
