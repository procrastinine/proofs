import Kpz.ThermalTransport.Compression
import Kpz.ThermalTransport.SquarePad

/-!
# Comparison of a free interval with an infinite thermal chain

A pair of cuts compares second moments in either direction, with
constants independent of the length of the interval. Minimizing over
the choice of scalar gives the same estimates for centered observables.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

namespace Kpz.ThermalTransport
namespace Auxiliary

variable {d n m o : ℕ} [NeZero d]
variable (η : Bond d) (β : ℝ) (S : Finset (Fin n))

theorem square_left_rev (A : Obs d (n+1)) (ha : After o A) (ho : o ≤ n) :
    (gibbs (bondEnergy η (fromSite S o)) β (Aᴴ*A)).re ≤ correctionBound η (β/2)^4 *
      (gibbs (bondEnergy η S) β (Aᴴ*A)).re := by
  by_cases hz : o = 0
  · rw [hz,fromSite_zero]
    exact le_mul_of_one_le_left (gibbs_nonneg _ _ _ (bondEnergy_herm _ _))
      (one_le_pow₀ (one_le_correctionBound _ _))
  let j : Fin n := ⟨o-1,by omega⟩
  have he := cut_partition η S (by omega : 0 < o) j (by simp only [j,Fin.val_succ]; omega)
  rw [fromSite_zero] at he
  have h := cut_lower η β S j A
  rwa [he,gibbs_sum_right (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (untilSite_before _ _ _ _) (fromSite_after _ _ _) (ha.adjoint.mul ha)] at h

theorem square_right_rev {p : ℕ} (A : Obs d (n+1)) (ha : Before p A)
    (ho : o < p) (hp : p ≤ n+1) :
    (gibbs (bondEnergy η (untilSite S o p)) β (Aᴴ*A)).re ≤ correctionBound η (β/2)^4 *
      (gibbs (bondEnergy η (fromSite S o)) β (Aᴴ*A)).re := by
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
  have h := cut_lower η β (fromSite S o) j A
  rwa [cut_partition η S ho j hj,gibbs_sum_left (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (untilSite_before _ _ _ _) (fromSite_after _ _ _) (ha.adjoint.mul ha)] at h

theorem square_pad_rev (h : o + (m+1) ≤ n+1) (A : Obs d (m+1)) :
    (gibbs (η.HZ 0 (m+1)) β (Aᴴ*A)).re ≤ correctionBound η (β/2)^8 *
      (gibbs (η.HZ 0 (n+1)) β ((padL d 0 (n+1) o (m+1) A)ᴴ *
        padL d 0 (n+1) o (m+1) A)).re := by
  rw [HZ_all (η := η) (n := n),← pad_gibbs h (η.HZ_conjTranspose 0 (m+1)) (Aᴴ*A) β,
    pad_energy η h,padL_mul h,Experiment.pad_adjoint,show 8 = 4+4 by rfl,pow_add,mul_assoc]
  refine (square_right_rev η β _ _ (pad_before _) (by omega) h).trans ?_
  exact mul_le_mul_of_nonneg_left (square_left_rev η β _ _ (pad_after _) (by omega))
    (by positivity)

theorem freeNorm_pad (h : o+(m+1) ≤ n+1) (A : Obs d (m+1)) :
    freeNorm η β (padL d 0 (n+1) o (m+1) A) ≤
      correctionBound η (β/2)^4 * freeNorm η β A := by
  unfold freeNorm
  rw [← Real.sqrt_sq (show 0 ≤ correctionBound η (β/2)^4 by positivity),
    ← Real.sqrt_mul (sq_nonneg _),← pow_mul]
  exact Real.sqrt_le_sqrt (square_pad η β h A)

theorem freeNorm_pad_rev (h : o+(m+1) ≤ n+1) (A : Obs d (m+1)) :
    freeNorm η β A ≤ correctionBound η (β/2)^4 *
      freeNorm η β (padL d 0 (n+1) o (m+1) A) := by
  unfold freeNorm
  rw [← Real.sqrt_sq (show 0 ≤ correctionBound η (β/2)^4 by positivity),
    ← Real.sqrt_mul (sq_nonneg _),← pow_mul]
  exact Real.sqrt_le_sqrt (square_pad_rev η β h A)

theorem deviation_pad (h : o+(m+1) ≤ n+1) (A : Obs d (m+1)) :
    deviation (η.HZ 0 (n+1)) β (padL d 0 (n+1) o (m+1) A) ≤
      correctionBound η (β/2)^4 * deviation (η.HZ 0 (m+1)) β A :=
  deviation_map β (η.HZ_conjTranspose _ _) (η.HZ_conjTranspose _ _)
    (padL d 0 (n+1) o (m+1)) (by rw [padL_one]) (freeNorm_pad η β h) A

theorem deviation_pad_rev (h : o+(m+1) ≤ n+1) (A : Obs d (m+1)) :
    deviation (η.HZ 0 (m+1)) β A ≤ correctionBound η (β/2)^4 *
      deviation (η.HZ 0 (n+1)) β (padL d 0 (n+1) o (m+1) A) := by
  let z := gibbs (η.HZ 0 (n+1)) β (padL d 0 (n+1) o (m+1) A)
  rw [← deviation_scalar β (η.HZ_conjTranspose _ _) A z]
  refine (deviation_le _ _ _ (η.HZ_conjTranspose _ _)).trans ((freeNorm_pad_rev η β h _).trans_eq ?_)
  rw [map_sub,map_smul,padL_one,deviation,centered_pair _ _ _ _ (η.HZ_conjTranspose _ _)]
  rfl

end Auxiliary

namespace GibbsLimit
open Auxiliary

variable {d m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)

theorem deviation_limit (v : Loc d) :
    Tendsto (fun n => deviation (chainH η n) β (inBox n 0 v)) atTop (𝓝 ‖G.form.embed v‖) := by
  have h := ((Complex.continuous_re.tendsto _).comp (G.converges v v 0)).sqrt
  rw [← G.inner_embed,inner_self_eq_norm_sq_to_K] at h
  simpa only [deviation,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)] using h

/-- Infinite-volume representatives of all matrices on one interval. -/
def interior (m : ℕ) : Obs d (m+1) →ₗ[ℂ] G.form.H :=
  G.form.embed.comp ((embL 0 (m+1)).codRestrict (Loc d) (fun M => emb_mem_Loc _ _ M))

theorem interior_limit (A : Obs d (m+1)) :
    Tendsto (fun n => deviation (chainH η n) β (padL d 0 (edges n+1) (n+1) (m+1) A))
      atTop (𝓝 ‖G.interior m A‖) := by
  refine (G.deviation_limit ⟨emb 0 (m+1) A,emb_mem_Loc _ _ _⟩).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [← Bond.padL_shift 0 (0-((n:ℤ)+1)),zero_add,padL_apply,
    show 0-((n:ℤ)+1)+((n+1:ℕ):ℤ) = 0 by omega]
  rfl

theorem interior_le (A : Obs d (m+1)) :
    ‖G.interior m A‖ ≤ correctionBound η (β/2)^4 * deviation (η.HZ 0 (m+1)) β A := by
  apply le_of_tendsto (G.interior_limit A)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact deviation_pad η β (by unfold edges; omega) A

theorem deviation_le_interior (A : Obs d (m+1)) :
    deviation (η.HZ 0 (m+1)) β A ≤ correctionBound η (β/2)^4 * ‖G.interior m A‖ := by
  apply ge_of_tendsto ((G.interior_limit A).const_mul _)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact deviation_pad_rev η β (by unfold edges; omega) A

end GibbsLimit
end Kpz.ThermalTransport
