import Kpz.ThermalCorrected.EdgeOverlap
import Kpz.ThermalState.StripDecay
import Kpz.ThermalState.Limit

/-!
# A Gibbs commutator at the cut for a corrected charge

The Kubo identity moves the derivative from the spin on a half
interval to the conserved charge. Only the end terms remain.
For the two sums that reach the distant end, imaginary time acts
on a single spin, so the estimate applies to arbitrary bounded
corrections at the ends.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

variable {d m m' n r : ℕ} [NeZero d] {M β C : ℝ} {η : Bond d} {q : One d}
    {W V Y : ∀ n, Obs d (n+1)}

lemma strip_far (B : Buffer M) (hm : correctionBound η β ≤ M) (hz : ZeroSpin η β q)
    (i : Fin (n+1)) {X : Obs d (n+1)} (hX : ‖X‖ ≤ C)
    (hr : r ≤ n) (hd : (∃ a, Before a X ∧ a+r+4 ≤ i.val) ∨
      (∃ b, After b X ∧ b ≤ n ∧ i.val+r+4 ≤ b)) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖strip (η.HZ 0 (n+1)) β (loc i q) X u‖ ≤
      B.q * ((2*(B.coeff*C) + C)*M*‖q‖) * B.rho^r := by
  have hc := B.coeff_pos
  have hC := (norm_nonneg _).trans hX
  have hM := one_pos.trans_le B.one_le
  refine B.unweight (by positivity) ?_
  refine (strip_transfer B hm hz hu i (by omega : r/64 ≤ n) X
    (K:=B.coeff*C) (by positivity) ?_).trans ?_
  rotate_left
  · gcongr
  intro A ha ha'
  rcases hd with ⟨a,hx,hi⟩|⟨b,hx,hb,hi⟩
  · have hs := finite_decay η univ B (half_correction hm) hx ha.after (by omega)
      (t:=r/64) (by omega)
    rw [← HZ_all,connected,ha',mul_zero,sub_zero,
      (commute_separate hx (ha.after.weaken (by omega))).eq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hc.le) (norm_nonneg _))
  · have hs := finite_decay η univ B (half_correction hm) ha.before hx (by omega)
      (t:=r/64) (by omega)
    rw [← HZ_all,connected,ha',zero_mul,sub_zero,mul_right_comm B.coeff] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hc.le) (norm_nonneg _))

lemma cut_strip_identity (hc : η.Conserves q) (h : FirstTerm W q m) (hn : m ≤ n)
    (V : ∀ n, Obs d (n+1)) (β u : ℝ) (k : Fin (n+1)) :
    strip (η.HZ 0 (n+1)) β (left k q) (W n - V n) u - edgeProbe η β W q n =
      -((∑ i ∈ Iio k, strip (η.HZ 0 (n+1)) β (loc i q) (V n) u) +
        ∑ i ∈ (Iio k)ᶜ, strip (η.HZ 0 (n+1)) β (loc i q) (W n) u) := by
  let H := η.HZ 0 (n+1)
  have hs (s : Finset (Fin (n+1))) (X : Obs d (n+1)) :
      (∑ i ∈ s, strip H β (loc i q) X u) = strip H β (∑ i ∈ s, loc i q) X u := by
    rw [strip,imaginary,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,gibbs_sum]
    rfl
  have he : (∑ i : Fin (n+1), strip H β (loc i q) (W n) u) = edgeProbe η β W q n := by
    rw [hs,strip,imaginary_of_commute _ _ _ (η.HZ_comm_total hc 0 (n+1)),
      edgeProbe,edgeMatrix_value,(h.spin n hn).eq]
  rw [← he,← Finset.sum_add_sum_compl (Iio k),hs,hs,hs]
  simp only [left,strip,H,Matrix.mul_sub,gibbs_sub]
  abel



theorem cut_strip_bound (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) (hc : η.Conserves q) (h : FirstTerm W q m)
    (h' : LastSites V m' C) (hn : m ≤ n) (hn' : m' ≤ n) {k : Fin (n+1)}
    (hl : m+1+r+4 ≤ k.val) (hr : k.val+r+4 ≤ n-m') :
    ‖kubo (η.HZ 0 (n+1)) β (left k q) (W n - V n) - edgeProbe η β W q n‖ ≤
      (n+1:ℝ) * (B.q * ((2*(B.coeff*max ‖W m‖ C) + max ‖W m‖ C)*M*‖q‖) * B.rho^r) := by
  have he : kubo (η.HZ 0 (n+1)) β (left k q) (W n - V n) - edgeProbe η β W q n =
      ∫ u in (0:ℝ)..1, strip (η.HZ 0 (n+1)) β (left k q) (W n - V n) u - edgeProbe η β W q n := by
    rw [intervalIntegral.integral_sub ((continuous_strip _ _ _ _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [kubo]
  rw [he]
  apply norm_unit_integral_le
  intro u hu
  rw [cut_strip_identity hc h hn V, norm_neg]
  let D := B.q * ((2*(B.coeff*max ‖W m‖ C) + max ‖W m‖ C)*M*‖q‖) * B.rho^r
  have h₁ {i : Fin (n+1)} (hi : i ∈ Iio k) : ‖strip (η.HZ 0 (n+1)) β (loc i q) (V n) u‖ ≤ D := by
    rw [mem_Iio] at hi
    exact strip_far B hm hz i ((h'.bound n hn').trans (le_max_right _ _)) (by omega)
      (.inr ⟨n-m',h'.after n hn',by omega,by omega⟩) hu
  have h₂ {i : Fin (n+1)} (hi : i ∈ (Iio k)ᶜ) : ‖strip (η.HZ 0 (n+1)) β (loc i q) (W n) u‖ ≤ D := by
    rw [mem_compl,mem_Iio] at hi
    exact strip_far B hm hz i ((h.toFirstSites.norm hn).trans (le_max_left _ _)) (by omega)
      (.inl ⟨m+1,h.before n hn,by omega⟩) hu
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum fun _ hi => h₁ hi))
    ((norm_sum_le _ _).trans (sum_le_sum fun _ hi => h₂ hi))).trans ?_)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul,
    ← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

theorem cut_kubo_limit (hz : ZeroSpin η β q) (hc : η.Conserves q)
    (h : FirstTerm W q m) (h' : LastSites V m' C) :
    Tendsto (fun i => kubo (η.HZ 0 (2*i+1)) β (left (centralCut i) q) (W (2*i) - V (2*i))
      - edgeProbe η β W q (2*i)) atTop (𝓝 0) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  let D := B.q * ((2*(B.coeff*max ‖W m‖ C) + max ‖W m‖ C)*(correctionBound η β)*‖q‖)
  let c := m+m'+6
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 B.rho_pos.le B.rho_lt
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one B.rho_pos.le B.rho_lt
  rw [← tendsto_add_atTop_iff_nat c]
  apply squeeze_zero_norm
    (fun i => cut_strip_bound B le_rfl hz hc h h' (by omega) (by omega) (k:=centralCut (i+c)) (r:=i)
      (by simp only [centralCut,c]; omega) (by simp only [centralCut,c]; omega))
  convert (((h₁.const_mul 2).add (h₂.const_mul (2*c+1:ℝ))).mul_const D) using 1
  · ext i
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, D, pow_one]
    ring
  · ring_nf

/-- The Gibbs expectation of the commutator with the spin to the left
of the cut converges to the boundary susceptibility times β. -/
theorem corrected_static (hq : qᴴ = q) (hz : ZeroSpin η β q) (hc : η.Conserves q)
    (h : FirstTerm W q m) (h' : LastSites V m' C)
    (he : ∀ᶠ n in atTop, spinDeriv (η.HZ 0 (n+1)) (Y n) = W n - V n) :
    Tendsto (fun i => gibbs (η.HZ 0 (2*i+1)) β
      (spinDeriv (left (centralCut i) q) (Y (2*i))))
      atTop (𝓝 ((β:ℂ)*(edgeResponse η β W q : ℂ))) := by
  have ht : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro i; dsimp; omega) tendsto_id
  have hu := (cut_kubo_limit hz hc h h').add ((edgeResponse_complex_limit hq hz h).comp ht)
  rw [zero_add] at hu
  refine (hu.const_mul (β:ℂ)).congr' ?_
  filter_upwards [ht.eventually he] with i hi
  simp only [Function.comp_apply, sub_add_cancel]
  have hu' := kubo_commutator (η.HZ 0 (2*i+1)) (left (centralCut i) q) (Y (2*i)) β
  rw [kubo_by_parts,hi,mul_neg,neg_inj] at hu'
  exact hu'


end Kpz.ThermalState
