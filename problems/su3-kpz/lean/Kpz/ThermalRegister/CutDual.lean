import Kpz.ThermalRegister.CutGrowth

/-!
# Duality for the extended half of a finite cut

A sufficiently fast exponential approximation to the relative weight
gives a vanishing error even when both arguments are normalized only
in their Gibbs norms. This allows tests that grow with the interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

open Filter
open scoped Topology

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    {F : Gate (α × γ) d}
    (T : Train η R) (W : Train η S) {Z : Train η F} (β : ℝ) (b : Bool)

def pullPrice :=
  Real.sqrt ((2 * remoteCost η (-(β/2)) T.B W.B)^2 *
    (2 * remoteCost η (-β) T.B W.B))

omit [Nonempty α] [Nonempty γ] in
lemma pullPrice_nonneg : 0 ≤ T.pullPrice W β := Real.sqrt_nonneg _

lemma insert_bound {n : ℕ} (hz : T.paired W b (edges n) (n+2) = Z.centre n)
    (A : Joint γ d (edges n+1)) :
    Z.rms β n (insertSide R b (n+2) A) ≤ T.pullPrice W β * W.rms β n A := by
  let U := eB2 α (outward S (!b) (n+2) : Joint γ d (edges n+1))
  let Y := turnBy U (eB2 α A)
  let H := sideState α W b (edges n)
  let K := T.ends W b (edges n)
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  have hu : Uᴴ * U = 1 := right_unit (outward_unit S (!b) _)
  have h₁ : gibbs H β (Yᴴ * Y) = gibbs (W.centre n) β (Aᴴ * A) := by
    rw [← gibbs_hom (eB2 α) (W.centre n),turnBy_gibbs hu β (eB2 α (W.centre n)),centre]
    unfold U at *
    rw [W.other_separate b hk,map_mul,eB2_conjTranspose,turnBy_mul hu,turnBy_star]
    rfl
  have h₂ : gibbs K β (Yᴴ * Y) =
      gibbs (Z.centre n) β ((insertSide R b (n+2) A)ᴴ * insertSide R b (n+2) A) := by
    have he := T.paired_gibbs W b hk β (Aᴴ * A) 1
    rw [hz,Matrix.one_mul,show ∀ X : Joint (α × γ) d (edges n+1), turnBy X 1 = X * Xᴴ
      from fun X => by rw [turnBy,Matrix.mul_one],
      mul_eq_one_comm.mp (left_unit (γ:=γ) (outward_unit (n:=edges n+1) R b (n+2))),Matrix.one_mul,map_mul,map_mul,
      show insertSide R b (n+2) Aᴴ = (insertSide R b (n+2) A)ᴴ from map_star _ A,
      eB2_conjTranspose,turnBy_mul hu,turnBy_star] at he
    exact he.symm
  have hx := T.local_term (edges n) b
  have hy := W.local_term (edges n) (!b)
  have h₃ (u : ℝ) := remote_ratio η u (hx.left γ) (hy.right α) (endpoint_distance b _)
    (endpoint_comm hx.site hy.site) (Nat.zero_le _)
  have h₄ := Auxiliary.second_moment H K β Y (W.sideState_herm b _) (T.ends_herm W b _)
  rw [h₁,h₂,← Z.rms_sq,← W.rms_sq] at h₄
  have hp := remoteCost_pos η (-β) T.B W.B
  have hq := remoteCost_pos η (-(β/2)) T.B W.B
  apply (sq_le_sq₀ (Z.rms_nonneg _ _ _) (mul_nonneg (T.pullPrice_nonneg _ _) (W.rms_nonneg _ _ _))).mp
  rw [mul_pow,pullPrice,Real.sq_sqrt (by positivity)]
  exact h₄.trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (h₃ (β/2)).2.1 _) (h₃ β).1
    (norm_nonneg _) (sq_nonneg _)) (sq_nonneg _))

def pulled (n : ℕ) (B : Joint (α × γ) d (edges n+1)) := (T.pull W β b n Bᴴ)ᴴ

omit [Nonempty α] [Nonempty γ] in
theorem pulled_half {n : ℕ} {B : Joint (α × γ) d (edges n+1)} (h : Half b (n+2) B) :
    Half b (n+2) (T.pulled W β b n B) := (T.pull_half W β b h.star).star


theorem pull_dual (hz : ∀ n, T.paired W b (edges n) (n+2) = Z.centre n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)),
      ‖gibbs (Z.centre n) β (Bᴴ * insertSide R b (n+2) A) -
        gibbs (W.centre n) β ((T.pulled W β b n B)ᴴ * A)‖ ≤ ε * Z.rms β n B * W.rms β n A := by
  let c := Z.baseCost β * W.baseCost β
  let q := 2 + c
  let D := 2 * remoteCost η (-β) T.B W.B
  let L := rapidCost η (-β) T.B W.B q
  have hc : 0 < c := mul_pos (Z.baseCost_pos β) (W.baseCost_pos β)
  have hq : 2 ≤ q := le_add_of_nonneg_right hc.le
  have hq' : 0 < q := by linarith
  have hd : 0 < D := mul_pos (by norm_num) (remoteCost_pos _ _ _ _)
  have hl : 0 < L := Real.exp_pos _
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc.le hq'.le)
    (show c / q < 1 by rw [div_lt_one hq']; unfold q; linarith)
  have hu := ht.const_mul (D * L * c)
  rw [mul_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn A B
  have he := T.pull_error_at W β b hq n A Bᴴ
  dsimp only at he
  rw [hz n,Matrix.l2_opNorm_conjTranspose] at he
  rw [pulled,Matrix.conjTranspose_conjTranspose]
  have hv := Z.rms_nonneg β n B
  have hw := W.rms_nonneg β n A
  refine he.trans ?_
  change D * ((L * (1/q)^n) * (‖B‖ * ‖A‖)) ≤ _
  calc
    _ ≤ D * ((L * (1/q)^n) *
        ((Z.baseCost β ^ (n+1) * Z.rms β n B) * (W.baseCost β ^ (n+1) * W.rms β n A))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (Z.rms_to_op β n B) (W.rms_to_op β n A) (norm_nonneg _)
          (mul_nonneg (pow_nonneg (Z.baseCost_pos β).le _) hv)) (by positivity)) hd.le
    _ = D * L * c * (c/q)^n * Z.rms β n B * W.rms β n A := by
      unfold c
      rw [div_pow,div_pow,mul_pow,pow_succ,pow_succ,one_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn.le hv) hw

theorem pull_rms (hz : ∀ n, T.paired W b (edges n) (n+2) = Z.centre n) :
    ∀ᶠ n in atTop, ∀ B : Joint (α × γ) d (edges n+1),
      W.rms β n (T.pulled W β b n B) ≤ (T.pullPrice W β + 1) * Z.rms β n B := by
  filter_upwards [T.pull_dual W β b hz 1 zero_lt_one] with n h B
  let A := T.pulled W β b n B
  let P := gibbs (Z.centre n) β (Bᴴ * insertSide R b (n+2) A)
  let Q := gibbs (W.centre n) β (Aᴴ * A)
  have ha := W.rms_nonneg β n A
  have hb := Z.rms_nonneg β n B
  have hp := T.pullPrice_nonneg W β
  by_cases he : W.rms β n A = 0
  · exact he.trans_le (by positivity)
  apply le_of_mul_le_mul_right _ (ha.lt_of_ne (Ne.symm he))
  change W.rms β n A * W.rms β n A ≤ _
  rw [← sq,W.rms_sq]
  have h₁ : ‖Q-P‖ ≤ 1 * Z.rms β n B * W.rms β n A := by
    rw [norm_sub_rev]
    exact h A B
  have h₂ : ‖P‖ ≤ Z.rms β n B * (T.pullPrice W β * W.rms β n A) :=
    (Z.rms_pair β n B _).trans (mul_le_mul_of_nonneg_left (T.insert_bound W β b (hz n) A) hb)
  exact (Complex.re_le_norm Q).trans
    ((norm_le_norm_sub_add Q P).trans ((add_le_add h₁ h₂).trans_eq (by ring)))

end Train
end Kpz.ThermalTransport
