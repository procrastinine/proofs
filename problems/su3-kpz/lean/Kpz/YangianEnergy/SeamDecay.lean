import Kpz.YangianEnergy.LocalRatio
import Kpz.YangianEnergy.EndDecay
import Kpz.YangianEnergy.PeriodicVariance

/-!
# A uniform Gibbs comparison away from a cut on the ring

Choose the width of the end strips to be a sufficiently small
fraction of the distance to the cut. Then the decay through the
intervening buffers dominates the cost of separating the two ends.
The error is exponentially small in the distance and proportional
to the norm of the observable, independently of its support size.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

variable {d n p r t : ℕ} [NeZero d] {h : Two d} {K M β : ℝ}
    (hL : 4 ≤ n+1) (hh : hᴴ = h) (hk : ‖h‖ ≤ K) (B : Buffer M)
    (hb : factor K β ≤ M)

variable {f : One d} (hf : (openBond hh).Conserves f) (hf' : fᴴ = f)
include hk hb hf hf'

lemma comparison {A : Obs d (n+1)} (hr : 2*r ≤ n+1) (hp : p ≤ r)
    (ht : t = 0 ∨ p+2*t+1 ≤ r)
    (ha : Before (n+1-r) A) (ha' : After r A) :
    ‖gibbs (ringEnergy hL h β f) 1 A -
      gibbs (fieldEnergy (openBond hh) β f n) 1 A‖ ≤
      M * (2 * (M * (1/2)^p) * ‖A‖ +
        (d:ℝ)^(3*p) * (3 * B.coeff * ‖A‖ / B.q^t) * M) := by
  let H := fieldEnergy (openBond hh) β f n
  let Z := adjustment hL h β
  have hm := one_pos.trans_le B.one_le
  have hq := B.qpos
  have hc := B.coeff_pos
  have he : correctionBound (openBond hh) (β/2) ≤ M :=
    (correctionBound_mono _ (T := β) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
                                         ; linarith [abs_nonneg β])).trans ((factor_mono hh hk _).trans hb)
  obtain ⟨hn, hd⟩ := adjustment_estimate hL h hk β (p := p) (by omega)
  have h₁ := norm_connected H 1 (fieldEnergy_herm _ _ hf' _) (Z (n+1) - Z p) A
  have h₂ := field_ends_decay B he hf hf' hr hp ht (adjustment_local hL h β p) ha ha'
  refine (field_cost hL hh hk hf hf' A).trans (mul_le_mul hb ?_ (norm_nonneg _) hm.le)
  have hx := norm_le_norm_sub_add (connected H 1 (Z (n+1)) A) (connected H 1 (Z p) A)
  rw [← connected_sub_left] at hx
  refine hx.trans (add_le_add (h₁.trans ?_) (h₂.trans ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hd.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (by norm_num)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (hn.trans hb) (by positivity)

lemma comparison_geometric {k : ℕ} (hK : 2 * (d:ℝ)^3 ≤ B.q^k)
    {A : Obs d (n+1)} (hr : 2*r ≤ n+1) (ha : Before (n+1-r) A) (ha' : After r A) :
    ‖gibbs (ringEnergy hL h β f) 1 A -
      gibbs (fieldEnergy (openBond hh) β f n) 1 A‖ ≤
      M^2 * (2 + 3 * B.coeff) * (1/2)^(r/(2*k+2)) * ‖A‖ := by
  let p := r / (2*k+2)
  have hp : p * (2*k+2) ≤ r := Nat.div_mul_le_self _ _
  have hp' : p + 2*(k*p) + p ≤ r := by
    rw [show p + 2*(k*p) + p = p * (2*k+2) by ring]
    exact hp
  have ht : k*p = 0 ∨ p + 2*(k*p) + 1 ≤ r := by
    by_cases h : p = 0
    · left
      simp [h]
    · right
      have : 1 ≤ p := Nat.pos_of_ne_zero h
      omega
  have hq := B.qpos
  have hm := one_pos.trans_le B.one_le
  have hc := B.coeff_pos
  have hz : (d:ℝ)^3 / B.q^k ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu := pow_le_pow_left₀ (by positivity) hz p
  rw [div_pow, ← pow_mul, ← pow_mul] at hu
  apply (comparison hL hh hk B hb hf hf' hr (show p ≤ r by omega) ht ha ha').trans
  rw [show (d:ℝ)^(3*p) * (3 * B.coeff * ‖A‖ / B.q^(k*p)) =
      (d:ℝ)^(3*p) / B.q^(k*p) * (3 * B.coeff * ‖A‖) by ring]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hm.le) _) hm.le) ?_
  unfold p
  exact le_of_eq (by ring)

omit hk hb hf hf' [NeZero d] in
lemma decay_base (a : ℕ) (ha : 0 < a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ r : ℕ, (1/2:ℝ)^(r/a) ≤ 2 * ρ^r := by
  let ρ := Real.exp (-Real.log 2 / a)
  have h₁ : 0 < ρ := Real.exp_pos _
  have h₂ : ρ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by norm_num))) (by positivity))
  have he : ρ^a = 1/2 := by
    unfold ρ
    rw [← Real.exp_nat_mul, show (a:ℝ) * (-Real.log 2 / a) = -Real.log 2 by field_simp,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  refine ⟨ρ, h₁, h₂, ?_⟩
  intro r
  have hr : r ≤ a * (r/a + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div r a
    have := Nat.mod_lt r ha
    omega
  have ht := pow_le_pow_of_le_one h₁.le h₂.le hr
  rw [pow_mul, he, pow_succ] at ht
  linarith

end Seam

open Seam

variable {d : ℕ} [NeZero d]

theorem seam_uniform_field (d : ℕ) [NeZero d] (K T : ℝ) (hk : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {h : Two d} (hh : hᴴ = h), ‖h‖ ≤ K → ∀ {β : ℝ}, |β| ≤ T →
      ∀ {f : One d}, (openBond hh).Conserves f → fᴴ = f →
      ∀ {n r : ℕ} (hL : 4 ≤ n+1) {A : Obs d (n+1)},
        Before (n+1-r) A → After r A →
        ‖gibbs (ringEnergy hL h β f) 1 A -
          gibbs (fieldEnergy (openBond hh) β f n) 1 A‖ ≤ C * ρ^r * ‖A‖ := by
  let M := factor K T
  obtain ⟨B⟩ := buffer_exists (factor_one K T hk)
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (2 * (d:ℝ)^3) B.rate
  obtain ⟨ρ, hρ, hρ', hρ''⟩ := decay_base (2*k+2) (by omega)
  have hm : 0 < M := one_pos.trans_le B.one_le
  have hc := B.coeff_pos
  refine ⟨M^2 * (2 + 3 * B.coeff) * 2, ρ, by positivity, hρ, hρ', ?_⟩
  intro h hh hn β hb f hf hf' n r hL A ha ha'
  by_cases hr : 2*r ≤ n+1
  · have hM : factor K β ≤ factor K T := by
      have he := hb.trans (le_abs_self _)
      unfold factor
      gcongr
    refine (comparison_geometric hL hh hn B hM hf hf' hk'.le hr ha ha').trans ?_
    rw [mul_assoc _ (2:ℝ) (ρ^r)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hρ'' r) (by positivity)) (norm_nonneg _)
  · have he : ∀ i : Fin (n+1), (siteMU i).Comm A := by
      intro i
      by_cases hi : r ≤ i.val
      · exact ha i (by omega)
      exact ha' i (by omega)
    conv_lhs => rw [scalar_of_avoid he]
    rw [gibbs_smul, gibbs_smul, gibbs_one _ _ (ringEnergy_herm hL hh β hf'),
      gibbs_one _ _ (fieldEnergy_herm _ _ hf' _), sub_self, norm_zero]
    positivity

theorem seam_uniform (d : ℕ) [NeZero d] (K T : ℝ) (hk : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {h : Two d} (hh : hᴴ = h), ‖h‖ ≤ K → ∀ {β : ℝ}, |β| ≤ T →
      ∀ {n r : ℕ} (hL : 4 ≤ n+1) {A : Obs d (n+1)},
        Before (n+1-r) A → After r A →
        ‖gibbs (hamiltonian hL h) β A -
          gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) β A‖ ≤ C * ρ^r * ‖A‖ := by
  obtain ⟨C,ρ,hc,hρ,hr,he⟩ := seam_uniform_field d K T hk
  refine ⟨C,ρ,hc,hρ,hr,?_⟩
  intro h hh hn β hb n r hL A ha ha'
  have hx := he hh hn hb (conserves_zero _) conjTranspose_zero hL ha ha'
  simpa only [ringEnergy,charge,loc_zero,Finset.sum_const_zero,sub_zero,gibbs_scale,
    fieldEnergy_zero,HZ_all] using hx

theorem seam_decay {h : Two d} (hh : hᴴ = h) (β : ℝ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {n r : ℕ} (hL : 4 ≤ n+1) {A : Obs d (n+1)},
        Before (n+1-r) A → After r A →
        ‖gibbs (hamiltonian hL h) β A -
          gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) β A‖ ≤ C * ρ^r * ‖A‖ := by
  obtain ⟨C,ρ,hc,hρ,hr,he⟩ := seam_uniform d ‖h‖ |β| (norm_nonneg _)
  exact ⟨C,ρ,hc,hρ,hr,he hh le_rfl le_rfl⟩

end Kpz.Yangian.Periodic
