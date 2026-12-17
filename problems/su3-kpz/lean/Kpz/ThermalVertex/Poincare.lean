import Kpz.Yangian.Ordering
import Kpz.ThermalTransport.JointBlock

/-!
# A commutator estimate uniform in the auxiliary space

On the irreducible physical space every traceless matrix coefficient
is a fixed linear combination of coefficients of commutators with the
spin matrices. Sandwiching by matrix units realizes these identities
without reference to a basis of the auxiliary space. Consequently
the operator norm estimate is independent of its dimension.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N : ℕ} {G : LieAlg N} {κ α : Type}
    [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

/-- A coordinate of the part remaining after subtracting normalized trace. -/
def remainder (i j : κ) : Mat κ →ₗ[ℂ] ℂ where
  toFun X := (X - ntr X • (1 : Mat κ)) i j
  map_add' X Y := by rw [ntr_add,add_smul,add_sub_add_comm,Matrix.add_apply]
  map_smul' z X := by rw [ntr_smul,mul_smul,← smul_sub,Matrix.smul_apply,RingHom.id_apply]

/-- The input coordinates to the reconstruction map. -/
def derivative (V : Rep G κ) (p : Fin N × κ × κ) : Mat κ →ₗ[ℂ] ℂ where
  toFun X := adM (V.T p.1) X p.2.1 p.2.2
  map_add' X Y := by rw [map_add,Matrix.add_apply]
  map_smul' z X := by rw [map_smul,Matrix.smul_apply,RingHom.id_apply]

theorem coefficients [Nonempty κ] (V : Rep G κ) (i j : κ) :
    ∃ c : Fin N × κ × κ → ℂ, ∀ X : Mat κ,
      ∑ p, c p * adM (V.T p.1) X p.2.1 p.2.2 = (X - ntr X • (1 : Mat κ)) i j := by
  have hk : ⨅ p, LinearMap.ker (derivative V p) ≤ LinearMap.ker (remainder i j) := by
    intro X hx
    obtain ⟨z,rfl⟩ := V.irred X (by
      intro a
      ext x y
      have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx (a,x,y))
      exact (sub_eq_zero.mp h).symm)
    rw [LinearMap.mem_ker]
    change (z • (1 : Mat κ) - ntr (z • (1 : Mat κ)) • (1 : Mat κ)) i j = 0
    rw [ntr_smul,ntr_one,mul_one,sub_self,Matrix.zero_apply]
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨c,fun X => ?_⟩
  have h := LinearMap.congr_fun hc X
  rw [LinearMap.sum_apply] at h
  exact h

def unit (i j : κ) : Mat κ := Matrix.single i j 1

theorem reconstruct [Nonempty κ] (V : Rep G κ) :
    ∃ c : κ → κ → Fin N × κ × κ → ℂ, ∀ X : Mat κ,
      X - ntr X • (1 : Mat κ) = ∑ i, ∑ j, ∑ p : Fin N × κ × κ,
        c i j p • (unit i p.2.1 * adM (V.T p.1) X * unit p.2.2 j) := by
  choose c hc using coefficients V
  refine ⟨c,fun X => ?_⟩
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem i (mem_univ _),sum_eq_single_of_mem j (mem_univ _)]
  · simpa only [unit,Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,one_mul,mul_one]
      using (hc i j X).symm
  · intro j' _ hj'
    exact sum_eq_zero fun p _ => by rw [unit,unit,Matrix.mul_single_apply_of_ne _ _ _ _ _ hj'.symm,mul_zero]
  · intro i' _ hi'
    exact sum_eq_zero fun j' _ => sum_eq_zero fun p _ => by
      rw [Matrix.mul_assoc,unit,Matrix.single_mul_apply_of_ne _ _ _ _ _ hi'.symm,mul_zero]

theorem block_trace (a b : α) (M : PairM α κ) :
    block a b (auxHom α κ (trR M)) = ntr (block a b M) • (1 : Mat κ) := by
  ext i j
  rw [auxHom_apply,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem block_l (a b : α) (X : Mat κ) (M : PairM α κ) :
    block a b (siteHom α κ X * M) = X * block a b M := by
  ext i j
  exact onekron_mul_apply X M a b i j

theorem block_r (a b : α) (M : PairM α κ) (X : Mat κ) :
    block a b (M * siteHom α κ X) = block a b M * X := by
  ext i j
  exact mul_onekron_apply M X a b i j

theorem block_ad (a b : α) (V : Rep G κ) (p : Fin N) (M : PairM α κ) :
    block a b (adM (siteR V p) M) = adM (V.T p) (block a b M) := by
  change block a b (adM (siteHom α κ (V.T p)) M) = _
  rw [ad_apply,ad_apply,map_sub,block_l,block_r]

theorem amplified_sandwich (X Y : Mat κ) (M : PairM α κ) :
    ‖siteHom α κ X * M * siteHom α κ Y‖ ≤ ‖X‖ * ‖Y‖ * ‖M‖ := by
  rw [mul_right_comm ‖X‖]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_siteHom _ _) (norm_nonneg _)))
    (norm_siteHom _ _) (norm_nonneg _) (by positivity))

/-- The reconstruction estimate persists after a linear operation
which respects multiplication by the physical spin on each side.
Taking the commutator with a gate at a different site is one example. -/
theorem amplified [Nonempty κ] (V : Rep G κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (φ : PairM α κ →ₗ[ℂ] Mat β), (∀ X Y M, ‖φ (siteHom α κ X * M * siteHom α κ Y)‖ ≤
      ‖X‖ * ‖Y‖ * ‖φ M‖) → ∀ M : PairM α κ,
      ‖φ (M - auxHom α κ (trR M))‖ ≤ C * ‖fun a => φ (adM (siteR V a) M)‖ := by
  obtain ⟨c,hc⟩ := reconstruct V
  let C := ∑ i, ∑ j, ∑ p : Fin N × κ × κ, ‖c i j p‖ * (‖unit i p.2.1‖ * ‖unit p.2.2 j‖)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro α β _ _ _ _ φ hφ M
  let F := fun a => adM (siteR V a) M
  have he : M - auxHom α κ (trR M) = ∑ i, ∑ j, ∑ p : Fin N × κ × κ,
      c i j p • (siteHom α κ (unit i p.2.1) * F p.1 * siteHom α κ (unit p.2.2 j)) := by
    apply ext_blocks
    intro a b
    simp only [map_sub,block_trace,map_sum,map_smul,block_r,block_l,F,block_ad]
    exact hc _
  rw [he]
  let D := fun a => φ (F a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ C) (norm_nonneg D))
  simp only [C,Finset.sum_mul,map_sum,map_smul]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
    norm_sum_le_of_le _ fun p _ => ?_
  rw [norm_smul,mul_assoc ‖c i j p‖]
  refine mul_le_mul_of_nonneg_left ((hφ _ _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm D p.1) (by positivity)

/-- The same constant works for every amplification, in operator norm. -/
theorem poincare [Nonempty κ] (V : Rep G κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (M : PairM α κ),
      ‖M - auxHom α κ (trR M)‖ ≤ C * ‖fun a => adM (siteR V a) M‖ := by
  obtain ⟨C,hC,h⟩ := amplified V
  refine ⟨C,hC,?_⟩
  intro α _ _ M
  exact h α (α × κ) LinearMap.id amplified_sandwich M

end Kpz.ThermalVertex
