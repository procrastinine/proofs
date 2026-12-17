import Kpz.YangianBoundary.CanonicalWindow
import Kpz.YangianBoundary.CellMoment

/-!
# An ordinary overlap with an operator at an open end

The operator may act on an entire cell, with arbitrary mean.
Its imaginary-time pairing with a centered local current still
decays exponentially in the distance from that current.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {q : One d}

def chainTerms (η : Bond d) (n : ℕ) (i : Fin (edges n+1)) : Obs d (edges n+1) :=
  Fin.cases 0 (fun j => η.bondF 0 (edges n+1) j.val) i

lemma chain_range (η : Bond d) (n : ℕ) : FiniteRange (chainTerms η n) 2 ‖η.h‖ where
  positive := by decide
  nonneg := norm_nonneg _
  herm i := by
    cases i using Fin.cases with
    | zero => exact conjTranspose_zero
    | succ i => exact η.bondF_conjTranspose _ _ _
  norm i := by
    cases i using Fin.cases with
    | zero => rw [show chainTerms η n 0 = 0 from rfl,norm_zero]; exact norm_nonneg _
    | succ i => exact norm_bond η _ _ _
  before i := by
    cases i using Fin.cases with
    | zero => exact Avoid.zero
    | succ i => exact (around_bond η 0 i).before
  after i := by
    cases i using Fin.cases with
    | zero => exact Avoid.zero
    | succ i => exact (around_bond η 0 i).after.weaken (by simp)

lemma chain_total (η : Bond d) (n : ℕ) (β : ℝ) :
    ∑ i, (β • chainTerms η n) i = β • chainH η n := by
  rw [chainH,HZ_bonds,Fin.sum_univ_succ]
  simp only [Pi.smul_apply,chainTerms,Fin.cases_zero,smul_zero,Fin.cases_succ,zero_add,Finset.smul_sum]

def endCost (η : Bond d) (q : One d) (β : ℝ)
    (D : Buffer (FiniteRange.limitCost 3 (|β| * ‖η.h‖))) :=
  (4+D.coeff) * FiniteRange.limitCost 3 (|β| * ‖η.h‖)^2 * (2 * ‖η.h‖ * ‖q‖)

lemma endCost_nonneg (η : Bond d) (q : One d) (β : ℝ)
    (D : Buffer (FiniteRange.limitCost 3 (|β| * ‖η.h‖))) :
    0 ≤ endCost η q β D := by
  have := D.coeff_pos
  unfold endCost
  positivity

open FiniteRange in
lemma end_strip (D : Buffer (limitCost 3 (|β| * ‖η.h‖))) (hn : 1 ≤ n)
    (hj : gibbs (chainH η n) β (chainJ η q n) = 0)
    {Y : Obs d (edges n+1)} (hy : Before 1 Y ∨ After (edges n) Y)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ‖strip (chainH η n) β Y (chainJ η q n) v‖ * D.q^(n/8) ≤ endCost η q β D * ‖Y‖ := by
  let J := chainJ η q n
  have hA := (chain_range η n).scale β
  have hg : ∃ a b p, Sides a b p J Y ∧ b ≤ edges n+1 ∧ a + 4*(n/8) ≤ b ∧
      After (p-1) Y ∧ Before (p+1) Y := by
    have hb : Before (n+3) J := (around_chainJ η q n 0).before
    have ha : After (n+1) J := (around_chainJ η q n 0).after
    rcases hy with hy|hy
    · exact ⟨1,n+1,1,Or.inr ⟨rfl,ha,hy⟩,by unfold edges; omega,by omega,
        fun _ hi => False.elim (by omega),hy.weaken (by omega)⟩
    exact ⟨n+3,edges n,edges n,Or.inl ⟨rfl,hb,hy⟩,by omega,by unfold edges; omega,
      hy.weaken (by omega),fun i hi => False.elim (by omega)⟩
  obtain ⟨a,b,p,hs,hb,ht,ha,hy'⟩ := hg
  obtain ⟨B,hB,he,hc⟩ := isolate hA ha hy'
  have hv' : |v| ≤ 1 := by rw [abs_of_nonneg hv.1]; exact hv.2
  have hh := strip_decay (hA.widen (Nat.le_add_right 2 1) le_rfl) hB he hv' D hs hb ht hc
  have ei : imaginary (β • chainH η n) v Y = imaginary (chainH η n) (v*β) Y := by
    simp only [imaginary,weight,smul_neg,neg_smul,mul_smul]
  rw [chain_total,ei,connected,gibbs_scale,gibbs_scale,gibbs_scale,
    show gibbs (chainH η n) β J = 0 from hj,mul_zero,sub_zero] at hh
  refine hh.trans ?_
  have := D.coeff_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (chainJ_bound η q n)
    (by positivity)) (norm_nonneg _)

theorem strip_vanish (hj : ∀ n, gibbs (chainH η n) β (chainJ η q n) = 0)
    {Y : ∀ n, Obs d (edges n+1)} {K : ℝ}
    (hY : ∀ᶠ n : ℕ in atTop, (Before 1 (Y n) ∨ After (edges n) (Y n)) ∧ ‖Y n‖ ≤ K) :
    Tendsto (fun n => stripMoment (chainH η n) β (Y n) (chainJ η q n)) atTop (𝓝 0) := by
  obtain ⟨D⟩ := buffer_exists
    (FiniteRange.sufficient (w:=3) (K:=|β| * ‖η.h‖) (by decide) (by positivity))
  have ht : Tendsto (fun n : ℕ => n/8) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (8*k)] with n hn
    omega
  have hp := D.qpos
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp.le)
    (inv_lt_one_of_one_lt₀ D.rate)).comp ht).const_mul (endCost η q β D * K)
  rw [mul_zero] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hY,eventually_ge_atTop 1] with n hn hn'
  refine norm_stripMoment_le fun v hv => ?_
  simp only [Function.comp_apply,inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hp _)]
  exact (end_strip D hn' (hj n) hn.1 hv).trans
    (mul_le_mul_of_nonneg_left hn.2 (endCost_nonneg ..))

end Kpz.ThermalState
