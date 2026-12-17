import Kpz.YangianBoundary.CanonicalWindow

/-!
# Exponential clustering of the canonical covariance

The rate is uniform over all finite chains with fixed range and local
energy bound, even without translation invariance. It may depend on the
support length of the observable evolved in imaginary time.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState.FiniteRange

variable {d n w r p a b t : ℕ} [NeZero d] {K v : ℝ}
    {A B : Fin n → Obs d n} {X Y : Obs d n}

open Kpz.Yangian.Periodic

theorem canonical_local (hw : 1 ≤ w) (hk : 0 ≤ K) (r : ℕ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {d n : ℕ} [NeZero d] {A : Fin n → Obs d n}, FiniteRange A w K →
      ∀ {a b p : ℕ} {X Y : Obs d n}, a ≤ b → b ≤ n → Sides a b p X Y →
      After (p-r) Y → Before (p+r) Y →
      ‖canonical (∑ i, A i) X Y‖ ≤ C * ρ^(b-a) * ‖X‖ * ‖Y‖ := by
  have hw' : 1 ≤ w+r := by omega
  obtain ⟨D⟩ := buffer_exists (sufficient hw' hk)
  have hq := D.qpos
  have hc := D.coeff_pos
  let M := limitCost (w+r) K
  have hm : 0 < M := one_pos.trans_le D.one_le
  let u := Real.sqrt (Real.sqrt D.q)
  have hu : 1 < u := by
    have h : 1 < Real.sqrt D.q := by simpa using Real.sqrt_lt_sqrt (by norm_num) D.rate
    simpa [u] using Real.sqrt_lt_sqrt (by norm_num) h
  have hup : 0 < u := one_pos.trans hu
  have hu4 : u^4 = D.q := by
    rw [show 4 = 2*2 from rfl, pow_mul]
    unfold u
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt hq.le]
  refine ⟨(4+D.coeff) * M^2 * D.q,u⁻¹,by positivity,by positivity,inv_lt_one_of_one_lt₀ hu,?_⟩
  intro d n _ A hA a b p X Y hab hb hs ha hy
  obtain ⟨B,hB,he,hc⟩ := isolate hA ha hy
  apply canonical_bound
  intro v hv
  have hv' : |v| ≤ 1 := by rw [abs_of_nonneg hv.1]; exact hv.2
  let t := (b-a)/4
  have hh := strip_decay (hA.widen (Nat.le_add_right _ r) le_rfl) hB he hv' D hs hb
    (show a + 4*t ≤ b by unfold t; omega) hc
  have hg : u^(b-a) ≤ D.q * D.q^t := by
    calc
      _ ≤ u^(4*(t+1)) := pow_le_pow_right₀ hu.le (by unfold t; omega)
      _ = _ := by rw [pow_mul,hu4,pow_succ']
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans
    ((mul_left_comm _ _ _).le.trans
      ((mul_le_mul_of_nonneg_left hh hq.le).trans_eq (by unfold M; ring)))

lemma canonical_empty (H : Obs d n) (hh : Hᴴ = H) (h : After n X ∨ After n Y) :
    ‖canonical H X Y‖ ≤ 0 := by
  apply canonical_bound
  intro t _
  rcases h with h|h
  · rw [scalar_of_avoid (X := X) (fun i => h i i.isLt), connected, Matrix.mul_smul,
      Matrix.mul_one, gibbs_smul, gibbs_smul, gibbs_one _ _ hh, mul_one, mul_comm,
      sub_self, norm_zero]
  · rw [imaginary_of_commute _ _ _ (show Commute H Y from
      commute_separate (fun i hi => False.elim (by omega)) h),
      scalar_of_avoid (X := Y) (fun i => h i i.isLt),connected,Matrix.smul_mul,
      Matrix.one_mul,gibbs_smul,gibbs_smul,gibbs_one _ _ hh,mul_one,sub_self,norm_zero]

/-- Boundary insertions at the left and right ends. -/
theorem canonical_decay (hw : 1 ≤ w) (hk : 0 ≤ K) (r : ℕ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {d n : ℕ} [NeZero d] {A : Fin n → Obs d n}, FiniteRange A w K →
      ∀ {a b : ℕ} {X Y : Obs d n}, a ≤ b →
      ((Before a X ∧ After b Y ∧ n ≤ b+r) ∨ (After b X ∧ Before a Y ∧ a ≤ r)) →
      ‖canonical (∑ i, A i) X Y‖ ≤ C * ρ^(b-a) * ‖X‖ * ‖Y‖ := by
  obtain ⟨C,ρ,hc,hp,hr,h⟩ := canonical_local hw hk r
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro d n _ A hA a b X Y hab hxy
  by_cases hb : b ≤ n
  · rcases hxy with ⟨hx,hy,hu⟩|⟨hx,hy,hu⟩
    · exact h hA hab hb (p := b) (Or.inl ⟨rfl,hx,hy⟩) (hy.weaken (by omega))
        (fun i hi => False.elim (by omega))
    · exact h hA hab hb (p := a) (Or.inr ⟨rfl,hx,hy⟩)
        (fun i hi => False.elim (by omega)) (hy.weaken (by omega))
  refine (canonical_empty _ hA.total_herm ?_).trans (by positivity)
  rcases hxy with ⟨_,h,_⟩ | ⟨h,_⟩
  · exact Or.inr (h.weaken (by omega))
  · exact Or.inl (h.weaken (by omega))

end Kpz.ThermalState.FiniteRange
