import Kpz.ThermalTransport.ProductNorm
import Kpz.ThermalState.CutComparison

/-!
# Embedding an auxiliary estimate in an arbitrary ambient interval

We cut the Gibbs chain at both ends of a fresh interval. The two
comparisons have costs independent of the register and spectator
dimensions. On the decoupled interval the observable has the same
expectation as in the free Gibbs state there.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {d n m o : ℕ} [NeZero d]
variable (η : Bond d) (β : ℝ) (S : Finset (Fin n))

theorem square_left (A : Obs d (n+1)) (ha : After o A) (ho : o ≤ n) :
    (gibbs (bondEnergy η S) β (Aᴴ*A)).re ≤ correctionBound η (β/2)^4 *
      (gibbs (bondEnergy η (fromSite S o)) β (Aᴴ*A)).re := by
  by_cases hz : o = 0
  · rw [hz,fromSite_zero]
    exact le_mul_of_one_le_left (gibbs_nonneg _ _ _ (bondEnergy_herm _ _))
      (one_le_pow₀ (one_le_correctionBound _ _))
  let j : Fin n := ⟨o-1,by omega⟩
  have he := cut_partition η S (by omega : 0 < o) j (by simp only [j,Fin.val_succ]; omega)
  rw [fromSite_zero] at he
  have h := cut_upper η β S j A
  rwa [he,gibbs_sum_right (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (untilSite_before _ _ _ _) (fromSite_after _ _ _) (ha.adjoint.mul ha)] at h

theorem square_right {p : ℕ} (A : Obs d (n+1)) (ha : Before p A)
    (ho : o < p) (hp : p ≤ n+1) :
    (gibbs (bondEnergy η (fromSite S o)) β (Aᴴ*A)).re ≤ correctionBound η (β/2)^4 *
      (gibbs (bondEnergy η (untilSite S o p)) β (Aᴴ*A)).re := by
  by_cases hz : p = n+1
  · have he : untilSite S o p = fromSite S o := by
      ext i
      simp only [untilSite,Finset.mem_filter,and_iff_left_iff_imp]
      omega
    rw [he]
    exact le_mul_of_one_le_left (gibbs_nonneg _ _ _ (bondEnergy_herm _ _))
      (one_le_pow₀ (one_le_correctionBound _ _))
  let j : Fin n := ⟨p-1,by omega⟩
  have hj : j.succ.val = p := by simp only [j,Fin.val_succ]; omega
  have h := cut_upper η β (fromSite S o) j A
  rwa [cut_partition η S ho j hj,gibbs_sum_left (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (untilSite_before _ _ _ _) (fromSite_after _ _ _) (ha.adjoint.mul ha)] at h

theorem square_pad (h : o + (m+1) ≤ n+1) (A : Obs d (m+1)) :
    (gibbs (η.HZ 0 (n+1)) β ((padL d 0 (n+1) o (m+1) A)ᴴ *
      padL d 0 (n+1) o (m+1) A)).re ≤ correctionBound η (β/2)^8 *
        (gibbs (η.HZ 0 (m+1)) β (Aᴴ*A)).re := by
  rw [HZ_all,← pad_gibbs h (η.HZ_conjTranspose 0 (m+1)) (Aᴴ*A) β,pad_energy η h,
    padL_mul h,Experiment.pad_adjoint,show 8 = 4+4 by rfl,pow_add,mul_assoc]
  refine (square_left η β _ _ (pad_after _) (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_left (square_right η β _ _ (pad_before _) (by omega) h)
    (by positivity)

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem square_blocks (H : Matrix ι ι ℂ) (M : Matrix (α × ι) (α × ι) ℂ) :
    (gibbs (siteHom α ι H) β (Mᴴ*M)).re = (Fintype.card α:ℝ)⁻¹ *
      ∑ a, ∑ b, (gibbs H β ((block b a M)ᴴ * block b a M)).re := by
  rw [gibbs_joint,ptrA_blocks,gibbs_smul,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.re_ofReal_mul]
  simp only [block_mul,block_star,gibbs_sum,Complex.re_sum]

theorem square_joint (h : o + (m+1) ≤ n+1) (A : Joint α d (m+1)) :
    (gibbs (free η α n) β ((pad (n+1) o A)ᴴ * pad (n+1) o A)).re ≤
      correctionBound η (β/2)^8 * (gibbs (free η α m) β (Aᴴ*A)).re := by
  rw [free,free,square_blocks,square_blocks,mul_left_comm (correctionBound _ _ ^ 8)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [block_pad]
  exact square_pad η β h _

/-- The costs of the two cuts are taken before the square root. -/
theorem thermal_pad [Nonempty α] (h : o + (m+1) ≤ n+1) (A : Joint α d (m+1)) :
    thermal η β (pad (n+1) o A) ≤ correctionBound η (β/2)^4 * thermal η β A := by
  apply (sq_le_sq₀ (thermal_nonneg _ _ _)
    (mul_nonneg (by positivity) (thermal_nonneg _ _ _))).mp
  rw [mul_pow,thermal_sq,thermal_sq,← pow_mul]
  exact square_joint η β h A

end Kpz.ThermalTransport.Auxiliary
