import Kpz.ThermalCorrected.EdgeResponse

/-!
# From the current overlap to the first-site susceptibility

The time evolution may differ from the operator in the Gibbs weight,
provided the two commute. Integration by parts leaves a sum of spin
pairings with the ends. All discarded pairs span the central cut, so
their total contribution decays exponentially in the distance to the
nearer end.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic
namespace Kpz.ThermalState

variable {d m m' n : ℕ} [NeZero d] {M β C : ℝ} {η : Bond d} {q : One d} {W V : ∀ n, Obs d (n+1)}

theorem current_moment {α : Type*} [Fintype α] [DecidableEq α]
    {H D : Matrix α α ℂ} (hc : Commute H D) (Q Z : Matrix α α ℂ) (β : ℝ) :
    gibbs H β (current D Q * Z) = gibbs H β (Q * spinDeriv D Z) := by
  have h := gibbs_spinDeriv H D (Q * Z) β hc
  rw [spinDeriv_mul, gibbs_add] at h
  rw [current, Matrix.neg_mul, gibbs_neg, eq_neg_of_add_eq_zero_left h, neg_neg]

/-- Bounded operators on the last sites of the chains. -/
structure LastSites (V : ∀ n, Obs d (n+1)) (m : ℕ) (C : ℝ) : Prop where
  after : ∀ n, m ≤ n → After (n-m) (V n)
  bound : ∀ n, m ≤ n → ‖V n‖ ≤ C

def edgeLoss (η : Bond d) (β : ℝ) (W V : ∀ n, Obs d (n+1)) (q : One d) (k : Fin (n+1)) :=
  (∑ i ∈ Iio k, gibbs (η.HZ 0 (n+1)) β (loc i q * V n)) +
    ∑ i ∈ (Iio k)ᶜ, gibbs (η.HZ 0 (n+1)) β (edgePair W q i)

theorem edgeLoss_value (η : Bond d) (β : ℝ) (q : One d) (h : FirstSites W m) {k : Fin (n+1)} (hs : Commute (W n) (∑ i : Fin (n+1), loc i q)) (hn : m ≤ n) (hk : m < k.val) :
    gibbs (η.HZ 0 (n+1)) β (left k q * (W n - V n)) =
      edgeProbe η β W q n - edgeLoss η β W V q k := by
  have h₁ : ∑ i ∈ (Iio k)ᶜ, loc i q * W n = ∑ i ∈ (Iio k)ᶜ, edgePair W q i := sum_congr rfl fun i hi => by
    have hw := mem_compl.mp hi
    rw [mem_Iio] at hw
    exact (commute_separate (p:=m+1) (h.before n hn) ((loc_after i q).weaken (by omega))).eq.symm
  have h₂ : left k q * W n = edgeMatrix W q n - ∑ i ∈ (Iio k)ᶜ, edgePair W q i := by
    rw [eq_sub_iff_add_eq,← h₁,left,Finset.sum_mul,sum_add_sum_compl,← Finset.sum_mul,edgeMatrix_value,hs.eq]
  rw [Matrix.mul_sub,gibbs_sub,h₂,gibbs_sub,gibbs_sum,left,Finset.sum_mul,gibbs_sum,edgeLoss,edgeProbe]
  abel

theorem edgeLoss_bound (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) (h : FirstSites W m) (h' : LastSites V m' C) (hn : m ≤ n) (hn' : m' ≤ n) {k : Fin (n+1)} {r : ℕ} (hl : m+r ≤ k.val) (hr : r+k.val ≤ n-m') :
    ‖edgeLoss η β W V q k‖ ≤ (n+1:ℝ) * (B.q * (B.coeff * (max ‖W m‖ C*‖q‖)) * B.rho^r) := by
  obtain ⟨D,hD⟩ : ∃ D, D = B.q * (B.coeff * (max ‖W m‖ C*‖q‖)) * B.rho^r := ⟨_,rfl⟩
  have hc := B.coeff_pos
  have hC : 0 ≤ max ‖W m‖ C := (norm_nonneg _).trans (le_max_left _ _)
  have h₁ {i : Fin (n+1)} (hi : i < k) : ‖gibbs (η.HZ 0 (n+1)) β (loc i q * V n)‖ ≤ D := by
    rw [hD]
    apply B.unweight (by positivity)
    have hs := finite_decay η univ B (half_correction hm) (loc_before i q) (h'.after n hn') (by omega) (t:=r/64) (by omega)
    rw [← HZ_all,connected,hz _ i,zero_mul,sub_zero] at hs
    refine hs.trans ?_
    rw [mul_assoc,mul_comm ‖loc i q‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((h'.bound n hn').trans (le_max_right _ _)) (norm_loc_op_le _ _) (norm_nonneg _) hC) hc.le
  have h₂ {i : Fin (n+1)} (hi : k ≤ i) : ‖gibbs (η.HZ 0 (n+1)) β (edgePair W q i)‖ ≤ D := by
    rw [hD]
    apply B.unweight (by positivity)
    refine (edgePair_decay B hm hz h hn i (t:=r/64) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hc.le
  rw [← hD]
  unfold edgeLoss
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum fun i hi => h₁ (mem_Iio.mp hi)))
    ((norm_sum_le _ _).trans (sum_le_sum fun i hi => h₂ (by
      have hw := mem_compl.mp hi
      rwa [mem_Iio,not_lt] at hw)))).trans ?_)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul,
    ← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

variable {H Z : Obs d (n+1)}

theorem end_overlap (β : ℝ) (hc : Commute (η.HZ 0 (n+1)) H)
    (he : spinDeriv H Z = W n - V n) (h : FirstSites W m) {k : Fin (n+1)} (hs : Commute (W n) (∑ i : Fin (n+1), loc i q)) (hn : m ≤ n) (hk : m < k.val) :
    gibbs (η.HZ 0 (n+1)) β (current H (left k q) * Z) =
      edgeProbe η β W q n - edgeLoss η β W V q k := by
  rw [current_moment hc, he, edgeLoss_value η β q h hs hn hk]

/-- In the interval from `-m` to `m`, this cut is immediately after
site zero whenever the interval has more than one site. -/
def centralCut (m : ℕ) : Fin (2*m+1) := ⟨min (m+1) (2*m), by omega⟩

theorem edgeLoss_tendsto (hz : ZeroSpin η β q) (h : FirstSites W m) (h' : LastSites V m' C) :
    Tendsto (fun i => edgeLoss η β W V q (centralCut i)) atTop (𝓝 0) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  let D := B.q * (B.coeff * (max ‖W m‖ C*‖q‖))
  let c := m+m'+1
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 B.rho_pos.le B.rho_lt
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one B.rho_pos.le B.rho_lt
  rw [← tendsto_add_atTop_iff_nat c]
  apply squeeze_zero_norm
    (fun i => edgeLoss_bound B le_rfl hz h h' (by omega) (by omega) (k:=centralCut (i+c)) (r:=i)
      (by simp only [centralCut,c]; omega) (by simp only [centralCut,c]; omega))
  convert (((h₁.const_mul 2).add (h₂.const_mul (2*c+1:ℝ))).mul_const D) using 1
  · ext i
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, D, pow_one]
    ring
  · ring_nf

/-- The endpoint identity identifies the full complex thermodynamic
current overlap. Here the Hamiltonian `D` can include arbitrary extra
terms conserved by the Gibbs exponent. -/
theorem corrected_overlap (hq : qᴴ = q) (hz : ZeroSpin η β q) (h : FirstTerm W q m) (h' : LastSites V m' C)
    (D Y : ∀ n, Obs d (n+1))
    (hc : ∀ᶠ n in atTop, Commute (η.HZ 0 (n+1)) (D n))
    (he : ∀ᶠ n in atTop, spinDeriv (D n) (Y n) = W n - V n) :
    Tendsto (fun i => gibbs (η.HZ 0 (2*i+1)) β
      (current (D (2*i)) (left (centralCut i) q) * Y (2*i)))
      atTop (𝓝 (edgeResponse η β W q : ℂ)) := by
  have ht : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro i; dsimp; omega) tendsto_id
  have hu := ((edgeResponse_complex_limit hq hz h).comp ht).sub
    (edgeLoss_tendsto hz h.toFirstSites h')
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [ht.eventually hc,ht.eventually he,eventually_ge_atTop (m+1)] with i h₁ h₂ hi
  exact (end_overlap β h₁ h₂ h.toFirstSites (h.spin _ (by omega)) (by omega) (by simp only [centralCut]; omega)).symm

end Kpz.ThermalState
