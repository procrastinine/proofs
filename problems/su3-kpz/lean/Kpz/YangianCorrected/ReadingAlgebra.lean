import Kpz.YangianCorrected.RotorObserve

/-!
# Operators controlled by the measured rotations

The commutator bounds for a collection of measurements extend to the
algebra they generate. We allow the registers to have been enlarged, and
estimate the commutator on the original space. Changing the representative
of a class costs at most the error in the rotation estimate.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000
namespace Probe
variable {I : Type*} {K : ℝ} {h : ℕ}

structure Reading (P R : I → Probe K h) where
  extend : ∀ t, Mat (P t).α →ₐ[ℂ] Mat (R t).α
  restrict : ∀ t X, normalizedHS ⁅X,(P t).F⁆ ≤ 2*normalizedHS ⁅extend t X,(R t).F⁆
  size : I → ℝ
  nonneg : ∀ t, 0 ≤ size t

namespace Reading
variable {P R : I → Probe K h} (r : Reading P R)

def cost (t : I) := r.size t+Real.sqrt (R t).δ*(R t).load

theorem cost_nonneg (t : I) : 0 ≤ r.cost t :=
  add_nonneg (r.nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (R t).load_nonneg)

def seen : Subalgebra ℂ (tame R) where
  carrier := {Y | ∃ (X : ∀ t, Mat (P t).α) (c : ℝ), 0 ≤ c ∧ ∀ t,
    member R t Y = r.extend t (X t) ∧ ‖X t‖ ≤ c ∧ normalizedHS ⁅X t,(P t).F⁆ ≤ c*r.cost t}
  algebraMap_mem' z := by
    refine ⟨fun t => z • 1,‖z‖,norm_nonneg _,fun t => ⟨?_,?_,?_⟩⟩
    · rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,map_one]
    · simp [norm_smul]
    · rw [smul_lie,Ring.lie_def,one_mul,mul_one,sub_self,hs_smul]
      have hz : normalizedHS (0 : Mat (P t).α) = 0 := by simp [normalizedHS,hn]
      rw [hz,mul_zero]
      exact mul_nonneg (norm_nonneg _) (r.cost_nonneg t)
  add_mem' := by
    rintro A B ⟨X,a,ha,hX⟩ ⟨Y,b,hb,hY⟩
    refine ⟨fun t => X t+Y t,a+b,add_nonneg ha hb,fun t => ⟨?_,?_,?_⟩⟩
    · rw [map_add (member R t) A B,map_add (r.extend t) (X t) (Y t),(hX t).1,(hY t).1]
    · exact (norm_add_le _ _).trans (add_le_add (hX t).2.1 (hY t).2.1)
    · rw [add_mul]
      exact (Rotor.lie_hs_add _ _ _).trans (add_le_add (hX t).2.2 (hY t).2.2)
  mul_mem' := by
    rintro A B ⟨X,a,ha,hX⟩ ⟨Y,b,hb,hY⟩
    refine ⟨fun t => X t*Y t,2*(a*b),by positivity,fun t => ⟨?_,?_,?_⟩⟩
    · rw [map_mul (member R t) A B,map_mul (r.extend t) (X t) (Y t),(hX t).1,(hY t).1]
    · refine (norm_mul_le _ _).trans ((mul_le_mul (hX t).2.1 (hY t).2.1 (norm_nonneg _) ha).trans ?_)
      nlinarith [mul_nonneg ha hb]
    · refine (Rotor.lie_hs_mul _ _ _).trans ((add_le_add
        (mul_le_mul (hX t).2.1 (hY t).2.2 (normalizedHS_nonneg _) ha)
        (mul_le_mul (hX t).2.2 (hY t).2.1 (norm_nonneg _) (mul_nonneg ha (r.cost_nonneg t)))).trans_eq ?_)
      ring

/-- The images of operators for which a measurement controls the commutator. -/
def algebra : Subalgebra ℂ (Reduced R false) := r.seen.map (reduce R false)

theorem read {A : tame R} {X : ∀ t, Mat (P t).α} (hA : ∀ t, member R t A = r.extend t (X t))
    (ha : reduce R false A ∈ r.algebra) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, normalizedHS ⁅X t,(P t).F⁆ ≤ c*r.cost t := by
  obtain ⟨B,⟨Y,b,hb,hY⟩,hB⟩ := ha
  change reduce R false B = reduce R false A at hB
  obtain ⟨a,ha,hs⟩ := small_of_reduce R false (E:=A-B) (by rw [map_sub,hB,sub_self])
  refine ⟨2*a+b,by positivity,fun t => ?_⟩
  have ht : normalizedHS ⁅r.extend t (X t-Y t),(R t).F⁆ ≤ a*Real.sqrt (R t).δ*(R t).load := by
    rw [map_sub,← hA,← (hY t).1,← map_sub]
    exact (hs t).lie_norm
  have h₁ := (r.restrict t (X t-Y t)).trans (mul_le_mul_of_nonneg_left ht zero_le_two)
  have h₂ := Rotor.lie_hs_add (P t).F (X t-Y t) (Y t)
  rw [sub_add_cancel] at h₂
  refine h₂.trans ((add_le_add h₁ (hY t).2.2).trans ?_)
  simp only [cost]
  nlinarith [mul_nonneg ha.le (r.nonneg t)]

theorem uniform {ι : Type} [Fintype ι] {X : ∀ t, ι → Mat (P t).α}
    (hx : ∀ i, ∃ a : ℝ, 0 ≤ a ∧ ∀ t, normalizedHS ⁅X t i,(P t).F⁆ ≤ a*r.cost t) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, (∑ i, normalizedHS ⁅X t i,(P t).F⁆) ≤ c*r.cost t := by
  choose a ha he using hx
  refine ⟨∑ i, a i,sum_nonneg fun i _ => ha i,fun t => ?_⟩
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => he i t

end Reading
end Probe
end Kpz.Yangian.Corrected
