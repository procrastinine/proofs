import Kpz.ThermalTransport.Window

/-!
# Moving previous sweeps to the tested side

A spatially covariant contraction M induces the same bound on the
packets of its adjoint. If the incoming product is Mx, then a local
approximation to M†Mx has a controlled wave norm. Commutation with the
new sweep moves the whole previous product out of the second entry of
the correlation.
-/

noncomputable section

open Filter Kpz.Setting
open scoped InnerProductSpace InnerProduct

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {M T : H →L[ℂ] H} {x O : H} {A B δ C : ℝ}

theorem adjoint_commute (hM : ∀ m v, E.T m (M v) = M (E.T m v)) (m : ℤ) (v : H) :
    E.T m ((M†) v) = (M†) (E.T m v) := by
  refine ext_inner_right ℂ fun w => ?_
  rw [E.inner_T,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    E.inner_T,hM]

theorem adjoint_packet (hM : ∀ m v, E.T m (M v) = M (E.T m v)) (hc : Commute T M)
    (x : H) (k : ℝ) (W : ℕ) :
    ⟪E.packet k W (M x), E.packet k W (T (M x))⟫_ℂ =
      ⟪E.packet k W ((M†) (M x)),E.packet k W (T x)⟫_ℂ := by
  have he : T (M x) = M (T x) := DFunLike.congr_fun hc.eq x
  rw [he,E.packet_commute _ _ (E.adjoint_commute hM),ContinuousLinearMap.adjoint_inner_left,
    E.packet_commute _ _ hM (T x)]

theorem wave_norm (v : H) (k : ℝ) (R : ℕ) :
    ‖E.wave v k R‖ = Real.sqrt R * ‖E.packet k R v‖ := by
  rcases Nat.eq_zero_or_pos R with rfl | hr
  · simp [wave]
  rw [packet_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_inv_cancel_left₀ (by positivity)]

/-- The gain of the previous product is retained in a local approximation,
up to the cost δ of the approximation. -/
theorem test_norm (hM : ∀ m v, E.T m (M v) = M (E.T m v)) (hm : ‖M‖ ≤ 1)
    (k : ℝ) (R : ℕ) (hy : ‖E.packet k R (M x)‖^2 ≤ A)
    (ho : ‖E.packet k R ((M†) (M x) - O)‖ ≤ δ) :
    ‖E.wave O k R‖ ≤ Real.sqrt R * (Real.sqrt A + δ) := by
  rw [wave_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [map_sub,norm_sub_rev] at ho
  have ha := norm_apply_le_of_norm_le_one (M†)
    (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hm) (E.packet k R (M x))
  rw [← E.packet_commute _ _ (E.adjoint_commute hM)] at ha
  exact (norm_le_norm_sub_add _ (E.packet k R ((M†) (M x)))).trans
    ((add_le_add ho (ha.trans (Real.le_sqrt_of_sq_le hy))).trans_eq (add_comm ..))

/-- Estimate of the original mixed correlation from a localized test.
Only the product of the localization error and the original current
bound is added to the tested correlation. -/
theorem localize (hM : ∀ m v, E.T m (M v) = M (E.T m v))
    (hT : ∀ m v, E.T m (T v) = T (E.T m v)) (ht : ‖T‖ ≤ 1) (hc : Commute T M)
    (k : ℝ) {R : ℕ} (hR : 0 < R) (hx : ∀ᶠ W in atTop, ‖E.packet k W x‖ ≤ B)
    (ho : ∀ᶠ W in atTop, ‖E.packet k W ((M†) (M x) - O)‖ ≤ δ)
    (hs : Summable (fun m => ⟪E.wave O k R,E.T m (T x)⟫_ℂ))
    (hw : ‖E.window O (T x) k R‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ W in atTop, ‖⟪E.packet k W (M x),E.packet k W (T (M x))⟫_ℂ‖ ≤ C + δ * B + ε := by
  have hb : ∀ᶠ W in atTop, ‖E.packet k W (T x)‖ ≤ B := by
    filter_upwards [hx] with W h
    rw [E.packet_commute _ _ hT]
    exact (norm_apply_le_of_norm_le_one T ht _).trans h
  have hδ : 0 ≤ δ := by obtain ⟨_,h⟩ := ho.exists; exact (norm_nonneg _).trans h
  have hlim := (E.window_limit O _ k hR hs hb).norm
  filter_upwards [ho,hb,hlim.eventually (gt_mem_nhds
    (hw.trans_lt (lt_add_of_pos_right C hε)))] with W h₁ h₂ h₃
  rw [E.adjoint_packet hM hc]
  refine (norm_le_norm_sub_add _ ⟪E.packet k W O,E.packet k W (T x)⟫_ℂ).trans ?_
  rw [← inner_sub_left,← map_sub]
  refine (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) hδ)) h₃.le).trans_eq ?_
  ring

end Kpz.ThermalTransport.Equilibrium
