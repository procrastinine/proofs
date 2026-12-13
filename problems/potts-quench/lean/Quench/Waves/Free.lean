module

public import Quench.Waves.Sine
public import Quench.Waves.Cayley

/-!
# A strictly positive eigenvector at the free angle
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology Real
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
variable {γ c x y : ℝ} {u : Fin n → ℝ}

theorem free_region : (π/2,(0:ℝ)) ∈ region := region_mk (by positivity) le_rfl (by norm_num)

namespace Fermion
open Packet

def angle (k : Fin (2*n)) := (k.val:ℝ)/(4*n)

theorem angle_lt (k : Fin (2*n)) : angle k ∈ Set.Ico 0 (1/2) := by
  have h₀ : 0 < n := by have := k.isLt; omega
  have hk : (k.val:ℝ) < 2*n := by exact_mod_cast k.isLt
  exact ⟨by unfold angle; positivity,(div_lt_iff₀ (by positivity : 0 < (4:ℝ)*n)).mpr
    (by linarith)⟩

theorem angle_mono (n : ℕ) : StrictMono (angle (n := n)) := by
  intro a b h
  have h₀ : 0 < n := by omega
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (4:ℝ)*n)).mpr
    (by exact_mod_cast (show a.val < b.val from h))

theorem centred (j : Fin n) (k : Fin (2*n)) :
    (waves (π/2) (roots n (π/2,0))).a j ^ k.val =
      (circle (angle k) ^ (n-1))⁻¹ * circle (2*angle k) ^ j.val := by
  have hr := (roots_good n free_region).root j
  change ray (π/2) _ _ = quantum j + 0 at hr
  rw [ray_free,add_zero,freeRay,quantum] at hr
  have hn : 1 ≤ n := by have := j.isLt; omega
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  simp only [waves,← circle_pow,← circle_neg,← circle_add]
  congr 1
  rw [Nat.cast_sub hn,Nat.cast_one,angle]
  field_simp
  linear_combination (2*k.val:ℝ)*hr

theorem free_coordinate (n : ℕ) (y : Half n) :
    ∃ a : ℝ, 0 < a ∧ coordinate n (π/2,0) y = scale n * a := by
  obtain ⟨x,hm,hx⟩ := ordered y
  let f i := angle (x i)
  have hf : 0 < sineProduct f := sineProduct_pos ((angle_mono n).comp hm) (fun i => angle_lt _)
  have hr (i j : Fin n) : (waves (π/2) (roots n (π/2,0))).r i j = -1 := by
    simp [waves,phaseAngle,show π/2 ≠ 0 by positivity]
  refine ⟨_,hf,?_⟩
  change (waves (π/2) (roots n (π/2,0))).value y.1 = _
  rw [determinant hr hx hm,← alternant]
  simp only [centred,f]

theorem nonzero (n : ℕ) (y : Half n) : coordinate n (π/2,0) y ≠ 0 := by
  obtain ⟨a,ha,he⟩ := free_coordinate n y
  rw [he]
  exact mul_ne_zero (scale_ne _) (Complex.ofReal_ne_zero.mpr ha.ne')

end Fermion

/-- The free eigenvalue agrees with the positive branch on the physical arrow sector. -/
theorem free_positive (n : ℕ) [NeZero n] :
    ∃ v : Half n → ℝ, (∀ i, 0 < v i) ∧ realB n 0 0 *ᵥ v = candidate n (π/2,0) • v := by
  choose v hv he using Fermion.free_coordinate n
  refine ⟨v,hv,?_⟩
  have ha := coordinate_equation n free_region
  change B n (π/2) 0 *ᵥ _ = _ at ha
  rw [B_zero,Real.cos_pi_div_two] at ha
  funext y
  have h := congrFun ha y
  simp only [mulVec,dotProduct,Matrix.map_apply,he,Pi.smul_apply,smul_eq_mul] at h
  apply Complex.ofReal_injective
  simp only [mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (Fermion.scale_ne n)
  rw [mul_sum,← mul_assoc,mul_comm _ (candidate n _ : ℂ),mul_assoc,← h]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Quench.Bethe
end
