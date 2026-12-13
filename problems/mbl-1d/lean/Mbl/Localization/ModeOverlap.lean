module

public import Mbl.Localization.Balanced
public import Mbl.Localization.MinorInverse

/-!
# Comparing eigenfunction correlators across systems

Embed the sites of a real symmetric system into a larger real or complex
system. The matrix of overlaps between extended old modes and new modes
has unit rows. Expanding the new modes in the old basis separates the
old eigenfunction correlator from the mixing between distinct old modes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [RCLike 𝕜] {H : Matrix I I ℝ} {G : Matrix J J 𝕜}

/-- Eigenvectors satisfying Parseval's identity, in either a real or
a complex quantum system. No ordering of the levels is required. -/
structure Frame (G : Matrix J J 𝕜) where
  energy : J → ℝ
  entry : J → J → 𝕜
  eigen : ∀ b, G *ᵥ entry b = energy b • entry b
  parseval : ∀ v : J → 𝕜, ∑ b, ‖entry b ⬝ᵥ v‖ ^ 2 = ∑ j, ‖v j‖ ^ 2

/-- The eigenbasis from the spectral theorem gives a frame. -/
def frame (hg : G.IsHermitian) : Frame G where
  energy := hg.eigenvalues
  entry b := (hg.eigenvectorBasis b).ofLp
  eigen := hg.mulVec_eigenvectorBasis
  parseval v := by
    have h := hg.eigenvectorBasis.sum_sq_norm_inner_left (WithLp.toLp 2 (star v))
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_star,
      EuclideanSpace.norm_sq_eq, Pi.star_apply, norm_star] using h

/-- Any real orthonormal eigenbasis can also be used. -/
def realFrame (U : Modes H) : Frame H where
  energy := U.energy
  entry := U.entry
  eigen := U.eigen
  parseval v := by simpa only [Real.norm_eq_abs, sq_abs] using U.parseval v

/-- The eigenfunction correlator of the larger system. -/
def Frame.overlap (V : Frame G) (i j : J) := ∑ b, ‖V.entry b i‖ * ‖V.entry b j‖

theorem realFrame_overlap (U : Modes H) (i j : I) :
    (realFrame U).overlap i j = U.overlap i j := by
  simp only [Frame.overlap, realFrame, Modes.overlap, Real.norm_eq_abs]

variable (e : I ↪ J)

/-- Extend a vector by zero outside an embedded set of sites. -/
def insertVec (v : I → ℝ) (j : J) : 𝕜 := ∑ i, if e i = j then (v i : 𝕜) else 0

omit [Fintype J] in
theorem insertVec_self (v : I → ℝ) (i : I) : insertVec e v (e i) = (v i : 𝕜) := by
  simp [insertVec]

omit [DecidableEq I] [Fintype J] in
theorem insertVec_zero (v : I → ℝ) {j : J} (hj : j ∉ Set.range e) :
    insertVec e v j = (0 : 𝕜) :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hj ⟨i, h⟩

theorem insertVec_dot (v : I → ℝ) (w : J → 𝕜) :
    w ⬝ᵥ insertVec e v = ∑ i, (v i : 𝕜) * w (e i) := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [insertVec_zero e v hj, mul_zero])
    (fun i => by rw [insertVec_self, mul_comm])

variable (U : Modes H) (V : Frame G)

/-- Overlap after extending the smaller eigenvector by zero. -/
def cross (a : I) (b : J) := ∑ i, (U.entry a i : 𝕜) * V.entry b (e i)

/-- Mixing of two old modes through the new eigenbasis. -/
def mix (a c : I) := ∑ b, ‖cross e U V a b‖ * ‖cross e U V c b‖

theorem cross_sq (a : I) : ∑ b, ‖cross e U V a b‖ ^ 2 = 1 := by
  have h := V.parseval (insertVec e (U.entry a))
  simp only [insertVec_dot] at h
  refine h.trans ?_
  rw [← U.row_sum a]
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [insertVec_zero e _ hj, norm_zero]; norm_num)
    (fun i => by rw [insertVec_self, RCLike.norm_ofReal, sq_abs])

theorem mix_self (a : I) : mix e U V a a = 1 := by
  simpa only [mix, sq] using cross_sq e U V a

omit [DecidableEq J] in
theorem mix_nonneg (a c : I) : 0 ≤ mix e U V a c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem mix_le_one (a c : I) : mix e U V a c ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖cross e U V a b‖)
    (fun b => ‖cross e U V c b‖)
  simp only [cross_sq, one_mul] at h
  exact le_of_sq_le_sq (h.trans_eq (one_pow 2).symm) zero_le_one

omit [DecidableEq J]

theorem expand (i : I) (b : J) :
    V.entry b (e i) = ∑ a, (U.entry a i : 𝕜) * cross e U V a b := by
  simp only [cross, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_sum, U.complete]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

theorem expand_norm (i : I) (b : J) :
    ‖V.entry b (e i)‖ ≤ ∑ a, |U.entry a i| * ‖cross e U V a b‖ := by
  calc
    _ = ‖∑ a, (U.entry a i : 𝕜) * cross e U V a b‖ := by rw [← expand e U V i b]
    _ ≤ _ := by simpa only [norm_mul, RCLike.norm_ofReal] using
      norm_sum_le Finset.univ (fun a => (U.entry a i : 𝕜) * cross e U V a b)

/-- A double sum over old modes bounds the new correlator, with the
sum over new modes appearing only in the mixing coefficients. -/
theorem overlap_expansion (i k : I) :
    V.overlap (e i) (e k) ≤ ∑ a, ∑ c, |U.entry a i| * |U.entry c k| * mix e U V a c := by
  let f (b : J) (a c : I) := |U.entry a i| * |U.entry c k| *
    (‖cross e U V a b‖ * ‖cross e U V c b‖)
  calc
    _ ≤ ∑ b, ∑ a, ∑ c, f b a c := by
      refine Finset.sum_le_sum fun b _ => ?_
      refine (mul_le_mul (expand_norm e U V i b) (expand_norm e U V k b)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by unfold f; ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp only [f, mix, Finset.mul_sum]

end Extension

end Mbl.Localization
