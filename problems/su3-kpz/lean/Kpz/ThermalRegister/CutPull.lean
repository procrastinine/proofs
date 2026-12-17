import Kpz.ThermalRegister.CutSides

/-!
# Pulling a test back through a cut inclusion

Move the joint test to the extended endpoint, multiply it on the
left by the local relative weight, then trace out the added register.
The order of these operations retains the ordinary Gibbs pairing.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    (T : Train η R) (W : Train η S) (β : ℝ) (b : Bool)

lemma left_weight {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H K : Matrix ι ι ℂ) (hH : Hᴴ = H) (hK : Kᴴ = K) (A : Matrix ι ι ℂ) :
    gibbs K β A = gibbs K β (relative K H β) * gibbs H β (relative H K β * A) := by
  have h₀ := partition_ne_zero H β hH
  have h₁ := partition_ne_zero K β hK
  rw [Auxiliary.normalizer,gibbs,gibbs,← Matrix.mul_assoc,relative_mul]
  field_simp

def sideState (α : Type) [Fintype α] [DecidableEq α]
    (W : Train η S) (b : Bool) (n : ℕ) : Joint (α × γ) d (n+1) :=
  free η (α × γ) n + eB2 α (W.C n (!b))

omit [Nonempty α] [Nonempty γ] in
lemma sideState_herm (n : ℕ) :
    (sideState α W b n)ᴴ = sideState α W b n :=
  ((W.local_term n (!b)).right α).hermitian η

def normal (n : ℕ) :=
  gibbs (T.ends W b n) β (relative (T.ends W b n) (sideState α W b n) β)

def edgePatch (T : Train η R) (β : ℝ) (b : Bool) (n : ℕ) :=
  ratio η (endSite b (edges n)) 0 (T.C (edges n) b) (-β) n

def unfoldTest (R : Gate α d) (b : Bool) (n : ℕ) (B : Joint (α × γ) d (edges n+1)) :=
  turnBy (eA2 γ (outward R b (n+2))) B

def pull (n : ℕ) (B : Joint (α × γ) d (edges n+1)) :=
  T.normal W β b (edges n) •
    dropFirst (eA2 γ (T.edgePatch β b n) * unfoldTest R b n B)

def pullCost := 2 * remoteCost η (-β) T.B W.B * (2 * Auxiliary.price η (-β) T.B)

lemma normal_bound (n : ℕ) :
    ‖T.normal W β b (edges n)‖ ≤ 2 * remoteCost η (-β) T.B W.B := by
  have hx := T.local_term (edges n) b
  have hy := W.local_term (edges n) (!b)
  have hz := remote_ratio η β (hx.left γ) (hy.right α) (endpoint_distance b _)
    (endpoint_comm hx.site hy.site) (Nat.zero_le _)
  exact (norm_gibbs_le _ _ _ (T.ends_herm W b _)).trans hz.1

lemma patch_bound (n : ℕ) :
    ‖T.edgePatch β b n‖ ≤ 2 * Auxiliary.price η (-β) T.B :=
  (T.local_term _ _).short η β _

omit [Nonempty α] [Nonempty γ] in
lemma patch_half (n : ℕ) : Half b (n+2) (T.edgePatch β b n) :=
  Half.patch (T.local_term _ _).site η β

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma unfoldTest_norm (R : Gate α d) (n : ℕ) (B : Joint (α × γ) d (edges n+1)) :
    ‖unfoldTest R b n B‖ ≤ ‖B‖ :=
  turnBy_norm (left_unit (outward_unit R b _)) B

omit [Nonempty α] [Nonempty γ] in
lemma pull_half {B : Joint (α × γ) d (edges n+1)} (h : Half b (n+2) B) :
    Half b (n+2) (T.pull W β b n B) :=
  (((T.patch_half β b n).first γ).mul
    (h.turn ((outward_half R b _).first γ))).drop.smul _

lemma pull_norm (n : ℕ) (B : Joint (α × γ) d (edges n+1)) :
    ‖T.pull W β b n B‖ ≤ T.pullCost W β * ‖B‖ := by
  have hp := Auxiliary.price_pos η (-β) T.B
  have hc := remoteCost_pos η (-β) T.B W.B
  rw [pull,pullCost,norm_smul,mul_assoc]
  refine mul_le_mul (T.normal_bound W β b n)
    ((dropFirst_norm _).trans ((norm_mul_le _ _).trans ?_)) (norm_nonneg _) (by positivity)
  rw [norm_eA2_eq]
  exact mul_le_mul (T.patch_bound β b n) (unfoldTest_norm _ _ _ _) (norm_nonneg _)
    (by positivity)


lemma pull_exact (n : ℕ) (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)) :
    gibbs (W.cut (edges n) (n+2)) β (T.pull W β b n B * A) =
      T.normal W β b (edges n) * gibbs (sideState α W b (edges n)) β
        (eA2 γ (T.edgePatch β b n) *
          turnBy (eB2 α (outward S (!b) (n+2))) (unfoldTest R b n B * eB2 α A)) := by
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  have hc := outward_other S hk (T.patch_half β b n)
  have hu := right_unit (α:=α) (outward_unit (n:=edges n+1) S (!b) (n+2))
  rw [pull,Matrix.smul_mul,gibbs_smul,← dropFirst_right,← dropFirst_gibbs,
    turnBy_gibbs hu,W.other_separate _ hk,Matrix.mul_assoc,turnBy_mul hu,
    turnBy_move (mul_eq_one_comm.mp hu) hc]
  rfl

lemma pull_difference (n : ℕ) (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)) :
    let E := relative (sideState α W b (edges n)) (T.ends W b (edges n)) β
    let D := eA2 γ (T.edgePatch β b n)
    let V := eB2 α (outward S (!b) (n+2) : Joint γ d (edges n+1))
    gibbs (T.paired W b (edges n) (n+2)) β (B * insertSide R b (n+2) A) -
      gibbs (W.cut (edges n) (n+2)) β (T.pull W β b n B * A) =
        T.normal W β b (edges n) * gibbs (sideState α W b (edges n)) β
          ((E-D) * turnBy V (unfoldTest R b n B * eB2 α A)) := by
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  dsimp only
  rw [T.paired_gibbs W b hk,T.pull_exact,left_weight β _ _ (W.sideState_herm b _)
    (T.ends_herm W b _),Matrix.sub_mul,gibbs_sub,mul_sub]
  rfl


theorem pull_error_at {q : ℝ} (hq : 2 ≤ q) (n : ℕ) (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)) :
    let C := remoteCost η (-β) T.B W.B
    ‖gibbs (T.paired W b (edges n) (n+2)) β (B * insertSide R b (n+2) A) -
      gibbs (W.cut (edges n) (n+2)) β (T.pull W β b n B * A)‖ ≤
        2 * C * ((rapidCost η (-β) T.B W.B q * (1/q)^n) * (‖B‖ * ‖A‖)) := by
  have hx := T.local_term (edges n) b
  have hy := W.local_term (edges n) (!b)
  have hp : 0 < q := by linarith
  have hp' : 0 < rapidCost η (-β) T.B W.B q := Real.exp_pos _
  have hz := (remote_ratio_at η β hq (hx.left γ) (hy.right α) (endpoint_distance b _)
    (endpoint_comm hx.site hy.site) (show n ≤ edges n by unfold edges; omega)).2.2
  rw [ratio_first] at hz
  have hc := remoteCost_pos η (-β) T.B W.B
  have hu := right_unit (α:=α) (outward_unit (n:=edges n+1) S (!b) (n+2))
  dsimp only
  rw [T.pull_difference,norm_mul]
  refine mul_le_mul (T.normal_bound W β b n)
    ((norm_gibbs_le _ _ _ (W.sideState_herm b _)).trans ((norm_mul_le _ _).trans ?_))
    (norm_nonneg _) (by positivity)
  refine mul_le_mul hz ((turnBy_norm hu _).trans ((norm_mul_le _ _).trans ?_))
    (norm_nonneg _) (by positivity)
  rw [norm_eB2_eq]
  exact mul_le_mul_of_nonneg_right (unfoldTest_norm _ _ _ _) (norm_nonneg _)

theorem pull_error (n : ℕ) (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)) :
    let C := remoteCost η (-β) T.B W.B
    ‖gibbs (T.paired W b (edges n) (n+2)) β (B * insertSide R b (n+2) A) -
      gibbs (W.cut (edges n) (n+2)) β (T.pull W β b n B * A)‖ ≤
        2 * C * ((C * (1/2)^n) * (‖B‖ * ‖A‖)) :=
  T.pull_error_at W β b le_rfl n A B

end Train
end Kpz.ThermalTransport
