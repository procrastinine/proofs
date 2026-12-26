import Kpz.Ballistic.Overlap

/-!
# The two error terms in the cut overlap

Physical contributions from the opposite boundary decay
exponentially with distance. For the register we use the variance of
a partial pass, which suffices after summing over cuts.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder
namespace Jet
variable (J : Jet η R)

omit [Nonempty α] [NeZero d] in
lemma far_prefix (q : One d) {r : ℕ} (j : Fin n) (h : j.val+3*r+2 ≤ n) :
    Far true r (left j.succ q) := by
  change Before (n-(3*r+1)) _
  intro i hi
  refine (siteMU i).comm_sum _ fun k hk => comm_loc_of_ne ?_ _
  have : k.val < j.val+1 := show k < j.succ from mem_Iio.mp hk
  omega

omit [Nonempty α] [NeZero d] in
lemma far_suffix (q : One d) {r : ℕ} (j : Fin n) (h : 3*r+2 ≤ j.val) :
    Far false r (Kpz.Yangian.right j.succ q) := by
  change After (3*r+2) _
  intro i hi
  refine (siteMU i).comm_sum _ fun k hk => comm_loc_of_ne ?_ _
  have : j.val+1 ≤ k.val := show j.succ ≤ k from mem_Ici.mp hk
  omega

lemma cut_error (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q) (β : ℝ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ {n r : ℕ} (j : Fin n), 3*r+2 ≤ j.val →
      j.val+3*r+2 ≤ n →
      ‖J.currentPair β P ψ n (placeAt (η.jcur2 q) n j.val) + J.response β P ψ Q q n -
        pairing (J.state β P ψ false n) (J.farEnd n) (record R Q (n+1) j.succ.val)‖ ≤
        C * ρ^r * (n+1:ℕ) := by
  obtain ⟨A,a,hA,ha,ha',hl⟩ := end_decay η β hp.physical.herm (J.field_herm hp.aux β true) true
  obtain ⟨B,b,hB,hb,hb',hr⟩ := end_decay η β hp.physical.herm (J.field_herm hp.aux β false) false
  refine ⟨A*‖J.E true‖*‖q‖ + B*‖J.E false‖*‖q‖ + 1,max a b,by positivity,
    lt_max_of_lt_left ha,max_lt ha' hb',?_⟩
  intro n r j hj hk
  rw [J.overlap hp hq,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  have h₁ := hl (far_prefix q j hk) (by omega) (J.E true)
  have h₂ := hr (far_suffix q j hj) (by omega) (J.E false)
  refine (add_le_add h₁ h₂).trans ?_
  refine le_trans (b := A*max a b^r*‖J.E true‖*(‖q‖*(n+1:ℕ)) +
    B*max a b^r*‖J.E false‖*(‖q‖*(n+1:ℕ))) ?_ ?_
  · gcongr
    · exact le_max_left _ _
    · exact norm_loc_sum _ _
    · exact le_max_right _ _
    · exact norm_loc_sum _ _
  · rw [add_mul,add_mul]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (by positivity))

lemma record_size (hp : J.Symmetry P ψ) (hs : J.Sufficient ψ Q) (hQ : Qᴴ = Q) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k, k ≤ n+1 →
      ‖∑ j ∈ range k, pairing (J.state β P ψ false n) (J.farEnd n)
        (record R Q (n+1) j)‖ ≤ C * Real.sqrt (n+1:ℕ) := by
  obtain ⟨C,hc,h⟩ := pass_size η β hp.physical.herm (J.field_herm hp.aux β false) false
    (auxHom α (Fin d) Q) (hs hp.physical.herm β).2
  refine ⟨C * ‖J.E true‖ + 1,by positivity,fun n k hk => ?_⟩
  have hh := J.state_herm hp β false n
  have he : deviation (J.state β P ψ false n) 1 (J.farEnd n) ≤ ‖J.E true‖ := by
    rw [farEnd,slide_deviation _ _ R.Ug_unitary.1 R.Ug_unitary.2 (J.slide hp β n)]
    exact (ThermalOrder.dev_norm (J.state_herm hp β true n) _).trans (term_norm _ _)
  have hv := sum_herm R (auxHom α (Fin d) Q) (by rw [conjTranspose_auxHom,hQ]) k
  rw [← map_sum,prefix_record R Q hk,paired]
  refine (connected_bound hh (by rw [← pad_star,hv]) _).trans
    ((mul_le_mul (h n k hk) he (Real.sqrt_nonneg _) (by positivity)).trans ?_)
  rw [mul_right_comm,add_mul]
  exact le_add_of_nonneg_right (by positivity)

end Jet

end Kpz.Ballistic
