module

public import Quench.Three.Windows

/-!
# The first positive window is isolated and momentum zero

A line without a specified colour charge can be expanded in a joint
basis. Any overlapping basis vector has the same energy and momentum.
The uniform spectral windows then apply to that line as well.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real
open scoped ComplexOrder

variable {n : ℕ} {ε : ℝ}

theorem same_momentum {L K : RowLine Colour (finRotate n)} (ho : star L.v ⬝ᵥ K.v ≠ 0) :
    L.momentum = K.momentum := by
  let s := finRotate n
  let M := (shift (C := Colour) s).map Complex.ofReal
  have he : Mᴴ = (shift s.symm).map Complex.ofReal := by
    rw [← shift_transpose]
    ext a b
    simp [M]
  have ha := L.adjoint_value L.shift_eigen (by rw [he]; exact L.physical_shift_eigen)
  have hh := Matrix.dotProduct_mulVec (star L.v) Mᴴ K.v
  rw [← Matrix.star_mulVec,he,K.physical_shift_eigen] at hh
  unfold M s at hh
  rw [L.shift_eigen,star_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hh
  exact congrArg Complex.arg (ha.trans (mul_right_cancel₀ ho hh.symm))

theorem same_level (L : RowLine Colour (finRotate n)) :
    ∃ K : Level n, K.energy = L.energy ∧ K.momentum = L.momentum := by
  have ho : star L.v ⬝ᵥ L.v ≠ 0 := fun h => L.ne (dotProduct_star_self_eq_zero.mp h)
  obtain ⟨b,hb⟩ := level_basis n
  obtain ⟨i,_,hi⟩ := common_component b _ _ ho
  obtain ⟨K,hK⟩ := hb i
  rw [← hK] at hi
  exact ⟨K,K.overlap_energy L.H_action hi,same_momentum hi⟩

theorem possible_first {L : Level n} (ha : JointApprox L ε) (hε : ε ≤ 1/1000)
    (hp : 0 < n*L.rate normalization) (hu : n*L.rate normalization < 4.6) :
    |n*L.rate normalization - 2*π/15| ≤ ε ∧ n*L.momentum = 0 ∧ ¬L.Neutral := by
  obtain ⟨a,ha,m,k,hr,hk⟩ := ha
  have hl := abs_le.mp hr
  unfold rateAt at hl
  have hm : m + k = 0 := by
    by_contra h
    have h₁ : (1:ℝ) ≤ (m:ℝ)+k := by exact_mod_cast (show 1 ≤ m+k by omega)
    have h₂ := mul_le_mul_of_nonneg_left h₁ pi_pos.le
    have h₃ := mul_nonneg pi_pos.le (offset_bounds ha).1
    linarith [hl.1,pi_gt_d2]
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hm
  norm_num at hl
  simp only [Nat.cast_zero,sub_self,mul_zero] at hk
  rcases ha with ⟨_,rfl|rfl⟩ | ⟨hc,rfl|rfl⟩
  · linarith [hl.2,pi_gt_d2]
  · linarith [hl.1,pi_gt_d2]
  · exact ⟨abs_le.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩,hk,hc⟩
  linarith [hl.1,pi_gt_d2]

theorem first_momentum (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n),
      0 < L.gap (ringVacuum Colour n) ell →
      (|n*L.rate normalization - 2*π/15| ≤ ε ∧ L.momentum = 0) ∨
        4.6 ≤ n*L.rate normalization := by
  let δ := min ε (1/1000)
  have hd : 0 < δ := lt_min hε (by norm_num)
  have hg := gap_lower (δ := 1/2) (by linarith [pi_gt_three])
  have hv := vacuum_limit.eventually (gt_mem_nhds (show 2*π/15 < 1/2 by linarith [pi_lt_d2]))
  filter_upwards [uniform_joint 4.6 hd,hg,hv,eventually_gt_atTop 0] with n hn hg hv hn₀
  intro L hL
  rcases le_or_gt 4.6 (n*L.rate normalization) with h|h
  · exact .inr h
  obtain ⟨K,hK,hm⟩ := same_level L
  have hr : K.rate normalization = L.rate normalization := by
    rw [calibrated.rate_eq,calibrated.rate_eq,hK]
  have hh := hg L hL
  rw [L.gap_eq _ normalization] at hh
  have hp : 0 < n*L.rate normalization := by linarith
  rw [← hr] at hp h
  obtain ⟨ha,hm',_⟩ := possible_first (hn K h.le) (min_le_right _ _) hp h
  rw [hm,mul_eq_zero] at hm'
  rw [hr] at ha
  exact .inl ⟨ha.trans (min_le_left _ _),hm'.resolve_left (by positivity)⟩

theorem first_window (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n),
      0 < L.gap (ringVacuum Colour n) ell →
      |n*L.rate normalization - 2*π/15| ≤ ε ∨ 4.6 ≤ n*L.rate normalization :=
  (first_momentum hε).mono fun _ h L hp => (h L hp).imp_left And.left

end Quench.Potts.Three.Spectral
end
