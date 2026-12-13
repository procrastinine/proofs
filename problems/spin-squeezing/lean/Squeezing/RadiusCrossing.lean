module

public import Squeezing.RadiusFinite
public import Squeezing.GraphEnergyMeanFinite

@[expose] public section

/-!
# Matching the polarized energy for interactions with a nonzero diagonal
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Mixed MixedNoise HybridGibbs GraphEnergy.Thermal GraphEnergy.MeanField
open Velocity.Pointer

theorem profile_rows (ha : Averages A d) (hb : Mixer B Δ K) (i : Fin N) :
    ∑ j, profile A B i j = 1 := by
  simp only [profile,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,ha.rows,mul_one]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,hb.rows,mul_one,ha.cols]

theorem profile_trace (ha : Averages A d) (hb : Mixer B Δ K) (hd : d < 1) (hn : 0 < N) :
    (profile A B).trace < N := by
  refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_right (by positivity : 0 < (N:ℝ)) hd)
  rw [Matrix.trace]
  refine (Finset.sum_le_sum (g:=fun _ => d) (fun i _ => ?_)).trans_eq (by simp)
  exact (le_abs_self _).trans (profile_diag ha hb i)

theorem component_mean (hr : ∀ i, ∑ j, W i j = 1) (hs : Axis S)
    {σ : Op N} (hσ : Density σ) (p : ℝ)
    (hoff : ∀ i j : Fin N, i ≠ j → mean σ (localOp S i * localOp S j) = p) :
    mean σ (component S W) = p*(N-W.trace)/4 + W.trace/4 := by
  have hd (i j : Fin N) : mean σ (site S i * site S j) =
      p/4 + (if i=j then (1-p)/4 else 0) := by
    by_cases h : i=j
    · subst j
      rw [hs.site_square,show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast; rfl,
        mean_scale,mean_one hσ.trace,ite_eq_left rfl]
      ring
    rw [site,site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
      show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast; rfl,mean_scale,mean_scale,hoff i j h,
      ite_eq_right h]
    ring
  simp only [component,mean_sum,mean_scale,hd,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,←Finset.sum_mul,hr,one_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Matrix.trace,Matrix.diag_apply]
  ring

theorem product_mean (hr : ∀ i, ∑ j, W i j = 1) (Δ : ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    mean (state N p 0) (H W Δ) = -(p^2*(N-W.trace) + (2+Δ)*W.trace)/8 := by
  have hσ := DiffuseSpin.product_density N hp hu
  rw [H,GraphDynamics.xxz,V,one_smul,component_scale,mean_sub,mean_zero,mean_scale,
    mean_add,mean_add,mean_scale,
    component_mean hr x_axis hσ (p^2) (fun _ _ h => product_xx p h),
    component_mean hr y_axis hσ 0 (fun _ _ h => product_perp p h (Or.inl rfl)),
    component_mean hr z_axis hσ 0 (fun _ _ h => product_perp p h (Or.inr rfl))]
  ring

theorem plus_energy (hr : ∀ i, ∑ j, W i j = 1) (Δ : ℝ) :
    expval (H W Δ) (plusX N) = -(N + (1+Δ)*W.trace)/8 := by
  have he := product_mean hr Δ zero_le_one le_rfl
  rw [←GraphCost.initial,mean,projector_trace] at he
  rw [expval,he]
  ring

theorem hot_energy (hr : ∀ i, ∑ j, W i j = 1) (htr : W.trace < N) (Δ : ℝ) :
    expval (H W Δ) (plusX N) < gibbs (H W Δ) (H W Δ) 0 := by
  rw [← base_mean (H_symm _ _),base_zero _ (H_symm _ _),product_mean hr Δ le_rfl zero_le_one,
    plus_energy hr]
  linarith only [htr]

theorem top_plane (W' : Mat N) (v : Space N) :
    topCoord N (component X W' v) + topCoord N (component Y W' v) =
      (W'.trace:ℂ) * (topCoord N v / 2) := by
  have h (i j : Fin N) :
      topCoord N ((site X i * site X j) v) + topCoord N ((site Y i * site Y j) v) =
      if i=j then topCoord N v / 2 else 0 := by
    by_cases he : i=j
    · subst j
      rw [x_axis.site_square,y_axis.site_square,smul_apply,one_apply_eq_self,
        map_smul,smul_eq_mul,ite_eq_left rfl]
      ring
    rw [top_pair_xy v he,ite_eq_right he]
  simp only [component,sum_apply,smul_apply,map_sum,map_smul,smul_eq_mul,
    ← Finset.sum_add_distrib,←mul_add,h,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,←Finset.sum_mul,
    Matrix.trace,Matrix.diag_apply,Complex.ofReal_sum]

theorem top_eigen (hr : ∀ i, ∑ j, W i j = 1) (Δ : ℝ) (v : Space N) :
    topCoord N (H W Δ v) =
      ((-(Δ*N + 2*W.trace)/8:ℝ):ℂ) * topCoord N v := by
  have hz : topCoord N (component Z W v) = (N:ℂ)*(topCoord N v / 4) := by
    simp only [component,sum_apply,smul_apply,map_sum,map_smul,smul_eq_mul,top_pair_z,
      ←Finset.sum_mul,←Complex.ofReal_sum,hr,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Complex.ofReal_one,one_mul]
  rw [H,GraphDynamics.xxz,V,one_smul,component_scale]
  simp only [sub_apply,zero_apply,smul_apply,add_apply,map_sub,map_zero,map_add,map_smul,
    smul_eq_mul,top_plane,hz]
  push_cast
  ring


/-- A nonzero component along any level above the mean forces a level below it. -/
theorem trial_by_coordinate {Q : Op N} {v : Space N} (hQ : Q.toLinearMap.IsSymmetric)
    (hv : ‖v‖ = 1) (p : Space N →ₗ[ℂ] ℂ) (hp : p v ≠ 0) {E : ℝ}
    (h : ∀ u, p (Q u) = (E:ℂ) * p u) (he : expval Q v < E) :
    ∃ u : Space N, ‖u‖ = 1 ∧ expval Q u < expval Q v := by
  obtain ⟨b,z,hz⟩ := eigenbasis Q hQ
  rw [←b.sum_repr v,map_sum] at hp
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [map_smul,smul_eq_mul,b.repr_apply_apply] at hk
  have heq : z k = E := by
    have h1 := h (b k)
    rw [hz,map_smul,smul_eq_mul] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ (right_ne_zero_of_mul hk) h1)
  obtain ⟨j,hj⟩ := lower_level hz _ hv k (he.trans_eq heq.symm)
    (sq_pos_of_pos (norm_pos_iff.mpr (left_ne_zero_of_mul hk)))
  exact ⟨b j,b.norm_eq_one j,(level_expval _ _ _ (b.norm_eq_one j) (hz j)).trans_lt hj⟩

theorem unique_temperature (hr : ∀ i, ∑ j, W i j = 1) (htr : W.trace < N) (hΔ : Δ < 1) :
    ∃! β, 0 < β ∧ gibbs (H W Δ) (H W Δ) β = expval (H W Δ) (plusX N) := by
  refine crossing (H_symm _ _) _ (hot_energy hr htr Δ)
    (trial_by_coordinate (H_symm _ _) (plusX_norm N) (topCoord N) ?_ (top_eigen hr Δ) ?_)
  · have hc : 0 < (Fintype.card (Config N):ℝ) := by exact_mod_cast Fintype.card_pos
    change (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [plus_energy hr]
  linarith only [mul_pos (sub_pos.mpr htr) (sub_pos.mpr hΔ)]

theorem match_energy (ha : Averages A d) (hb : Mixer B Δ K) (hd : d < 1) (hn : 0 < N) :
    ∃! β, 0 < β ∧ gibbs (H (profile A B) Δ) (H (profile A B) Δ) β =
      expval (H (profile A B) Δ) (plusX N) :=
  unique_temperature (profile_rows ha hb) (profile_trace ha hb hd hn) hb.easy

end Squeezing.Radius
