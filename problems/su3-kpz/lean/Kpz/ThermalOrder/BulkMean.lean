import Kpz.ThermalOrder.Bulk

/-!
# Means of one-site operators in the bulk

Far from both ends of an open chain the mean of a one-site operator approaches a limit exponentially fast in the distance from the ends. In a state with a field the limit need not vanish for a conserved
charge.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ q : One d}

/-- The mean of a one-site operator in the middle of a long open chain, in the state with the field `ψ`. -/
def bulkMean (η : Bond d) (β : ℝ) (ψ q : One d) : ℂ := limUnder atTop fun n : ℕ => gibbs (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q)

/-- Two chains with the same distances to the ends have nearly the same mean. -/
theorem mean_compare (hψ : Admissible η ψ) (q : One d) : ∃ A ρ : ℝ, 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n t : ℕ) (x : ℤ), 3*(t:ℤ)+3 ≤ x → x+3*t+3 ≤ n →
    ‖gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x)-gibbs (fieldEnergy η β ψ (6*t+6)) 1 (spinAt q (6*t+6) (3*t+3))‖ ≤ A*ρ^t := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hq₀ := B.qpos
  have hB := B.change_pos
  refine ⟨2*B.change*‖q‖,B.q⁻¹,by positivity,inv_pos.mpr hq₀,inv_lt_one_of_one_lt₀ B.rate,fun n t x hx hx' => ?_⟩
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hq₀ t),norm_sub_rev]
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
  have ho : a-(3*t+3)+(6*t+6+1) ≤ n+1 := by omega
  have e₁ : spinAt q (6*t+6) (3*(t:ℤ)+3) = loc (⟨3*t+3,by omega⟩ : Fin (6*t+6+1)) q := by exact_mod_cast spinAt_loc q (⟨3*t+3,by omega⟩ : Fin (6*t+6+1))
  have e₂ : spinAt q n (a:ℤ) = loc (⟨a,by omega⟩ : Fin (n+1)) q := spinAt_loc q (⟨a,by omega⟩ : Fin (n+1))
  rw [e₁,e₂]
  have hpad : Kpz.Rows.padL d 0 (n+1) (a-(3*t+3)) (6*t+6+1) (loc (⟨3*t+3,by omega⟩ : Fin (6*t+6+1)) q) = loc (⟨a,by omega⟩ : Fin (n+1)) q :=
    Kpz.Rows.padL_loc ho 0 _ _ (by simp only; omega) q
  refine (compare_fields η hψ.conserved hψ.herm B le_rfl ho _ _ hpad (loc_after _ q) (loc_before _ q) (by simp only; omega) (t:=t) (by simp only; omega) (by simp only; omega)).trans ?_
  exact mul_le_mul_of_nonneg_left (Kpz.Experiment.norm_loc_op_le _ _) (by positivity)

/-- The mean in the bulk exists, and it is approached exponentially fast. -/
theorem mean_exists (hψ : Admissible η ψ) (q : One d) : ∃ (μ : ℂ) (A ρ : ℝ), 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ (n t : ℕ) (x : ℤ), 3*(t:ℤ)+3 ≤ x → x+3*t+3 ≤ n → ‖gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x)-μ‖ ≤ A*ρ^t) ∧
    Tendsto (fun n : ℕ => gibbs (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q)) atTop (𝓝 μ) := by
  obtain ⟨A,ρ,hA,hρ,hρ₁,h⟩ := mean_compare (β:=β) hψ q
  let a (t : ℕ) := gibbs (fieldEnergy η β ψ (6*t+6)) 1 (spinAt q (6*t+6) (3*t+3))
  have hstep (t : ℕ) : dist (a t) (a (t+1)) ≤ A*ρ^t := by
    rw [dist_comm,dist_eq_norm]
    have := h (6*(t+1)+6) t (3*(t+1)+3) (by omega) (by push_cast; omega)
    simpa only [a,Nat.cast_add,Nat.cast_one] using this
  obtain ⟨μ,hμ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ A hρ₁ hstep)
  have hlim (t : ℕ) : ‖a t-μ‖ ≤ A*ρ^t/(1-ρ) := by
    rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto ρ A hρ₁ hstep hμ t
  have h₁ : 0 < 1-ρ := by linarith
  have hall (n t : ℕ) (x : ℤ) (hx : 3*(t:ℤ)+3 ≤ x) (hx' : x+3*t+3 ≤ n) : ‖gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x)-μ‖ ≤ (A+A/(1-ρ))*ρ^t := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (a t) _).trans ((add_le_add (h n t x hx hx') (hlim t)).trans_eq ?_)
    ring
  refine ⟨μ,A+A/(1-ρ),ρ,by positivity,hρ,hρ₁,hall,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let t (n : ℕ) := (n-3)/3
  have ht : Tendsto t atTop atTop := (Nat.tendsto_div_const_atTop (by norm_num)).comp (tendsto_sub_atTop_nat 3)
  have h₂ : Tendsto (fun n => (A+A/(1-ρ))*ρ^t n) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).comp ht).const_mul (A+A/(1-ρ))
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₂
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hm : ((middle n).castSucc).val = n+1 := rfl
  have := hall (edges n) (t n) (n+1) (by simp only [t]; omega) (by simp only [t]; unfold edges; push_cast; omega)
  rwa [show spinAt q (edges n) ((n:ℤ)+1) = loc (middle n).castSucc q by
    have := spinAt_loc q (middle n).castSucc
    rw [hm] at this
    exact_mod_cast this] at this

theorem mean_bulk (hψ : Admissible η ψ) (q : One d) : ∃ A κ : ℝ, 0 ≤ A ∧ 0 < κ ∧ ∀ (n t : ℕ) (x : ℤ), 3*(t:ℤ)+3 ≤ x → x+3*t+3 ≤ n →
    ‖gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x)-bulkMean η β ψ q‖ ≤ A*Real.exp (-(κ*t)) := by
  obtain ⟨μ,A,ρ,hA,hρ,hρ₁,hall,hlim⟩ := mean_exists (β:=β) hψ q
  refine ⟨A,-Real.log ρ,hA,neg_pos.mpr (Real.log_neg hρ hρ₁),fun n t x hx hx' => ?_⟩
  rw [show bulkMean η β ψ q = μ from hlim.limUnder_eq]
  refine (hall n t x hx hx').trans_eq ?_
  rw [neg_mul,neg_neg,mul_comm (Real.log ρ),Real.exp_nat_mul,Real.exp_log hρ]

theorem tendsto_bulkMean (hψ : Admissible η ψ) (q : One d) : Tendsto (fun n : ℕ => gibbs (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q)) atTop (𝓝 (bulkMean η β ψ q)) := by
  obtain ⟨μ,-,-,-,-,-,-,hlim⟩ := mean_exists (β:=β) hψ q
  rwa [show bulkMean η β ψ q = μ from hlim.limUnder_eq]

/-- The mean of a Hermitian operator is real. -/
theorem bulkMean_real (hψ : Admissible η ψ) (hq : qᴴ = q) : ((bulkMean η β ψ q).re:ℂ) = bulkMean η β ψ q := by
  have h := tendsto_bulkMean (β:=β) hψ q
  refine tendsto_nhds_unique ((((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp h).congr fun n => ?_) h
  exact (gibbs_ofReal (hψ.exponent β (edges n)) 1 (A:=loc (middle n).castSucc q) (by rw [conjTranspose_loc,hq]))

end Kpz.ThermalOrder
