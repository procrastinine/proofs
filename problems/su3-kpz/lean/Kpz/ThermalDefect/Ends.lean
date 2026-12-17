import Kpz.ThermalRegister.CutCluster
import Kpz.ThermalState.Embedding

/-!
# Ratios of partition functions for two complex boundary terms

Two insertions at opposite ends need independent registers. Evaluating in the
original Gibbs state keeps all norm bounds valid for complex perturbations.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma relative_chain (H K L : Matrix ι ι ℂ) (β : ℝ) :
    relative H K β * relative K L β = relative H L β := by
  rw [relative,Matrix.mul_assoc,relative_mul,relative]

private lemma product_error [Nonempty ι]
    {H A B C W U : Matrix ι ι ℂ} {β R ε δ : ℝ} (hh : Hᴴ = H)
    (ha : ‖A‖ ≤ R) (hu : ‖U‖ ≤ R) (hw : ‖A-W‖ ≤ ε)
    (hb : ‖B-U‖ ≤ ε) (hc : ‖C-U‖ ≤ ε)
    (hd : ‖connected H β W U‖ ≤ δ) :
    ‖gibbs H β (A*B) - gibbs H β A * gibbs H β C‖ ≤ 4*R*ε + δ := by
  have hR := (norm_nonneg _).trans ha
  have he := (norm_nonneg _).trans hw
  have h₁ : ‖gibbs H β (A*B) - gibbs H β (W*U)‖ ≤ R*ε + ε*R := by
    rw [← gibbs_sub]
    refine (norm_gibbs_le _ _ _ hh).trans ?_
    rw [show A*B - W*U = A*(B-U) + (A-W)*U by noncomm_ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hR))
      ((norm_mul_le _ _).trans (mul_le_mul hw hu (norm_nonneg _) he)))
  have h₂ : ‖gibbs H β A * gibbs H β C - gibbs H β W * gibbs H β U‖ ≤ R*ε + ε*R := by
    rw [show gibbs H β A * gibbs H β C - gibbs H β W * gibbs H β U =
      gibbs H β A * gibbs H β (C-U) + gibbs H β (A-W) * gibbs H β U by
        rw [gibbs_sub,gibbs_sub]; ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_gibbs_le _ _ _ hh).trans ha)
        ((norm_gibbs_le _ _ _ hh).trans hc) (norm_nonneg _) hR))
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_gibbs_le _ _ _ hh).trans hw)
        ((norm_gibbs_le _ _ _ hh).trans hu) (norm_nonneg _) he)))
  rw [norm_sub_rev] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gibbs H β (W*U)) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _
    (gibbs H β W * gibbs H β U) _).trans (add_le_add hd h₂))).trans ?_
  exact le_of_eq (by ring)

end

variable {d n k l : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Nonempty α] [Nonempty γ]
    {η : Bond d} {β D : ℝ}

def value (η : Bond d) (β : ℝ) (X : Joint α d (n+1)) : ℂ :=
  partition (free η α n + X) β / partition (free η α n) β

omit [Nonempty α] in
lemma value_eq (η : Bond d) (β : ℝ) (X : Joint α d (n+1)) :
    value η β X = gibbs (free η α n) β (relative (free η α n) (free η α n + X) β) :=
  (Auxiliary.normalizer _ _ _).symm

lemma value_left (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (η : Bond d) (β : ℝ) (X : Joint α d (n+1)) :
    value η β (eA2 γ X) = value η β X := by
  have he (W : Joint α d (n+1)) : ptrA (eA2 γ W) = ptrA W := by
    simpa only [map_one,Matrix.mul_one,Gate.ptrA_one'] using
      Periodic.double_trace W (1 : Joint γ d (n+1))
  rw [value_eq,value_eq,free,free,gibbs_joint,gibbs_joint,
    ← eA2_site (α:=α) (β:=γ),← map_add,relative,weight_hom (eA2 γ),weight_hom (eA2 γ),
    ← map_mul,he]
  rfl

lemma value_right (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (η : Bond d) (β : ℝ) (X : Joint γ d (n+1)) :
    value η β (eB2 α X) = value η β X := by
  have he (W : Joint γ d (n+1)) : ptrA (eB2 α W) = ptrA W := by
    simpa only [map_one,Matrix.one_mul,Gate.ptrA_one'] using
      Periodic.double_trace (1 : Joint α d (n+1)) W
  rw [value_eq,value_eq,free,free,gibbs_joint,gibbs_joint,
    ← eB2_site (α:=α) (β:=γ),← map_add,relative,weight_hom (eB2 α),weight_hom (eB2 α),
    ← map_mul,he]
  rfl


/-- One constant for the norm and for the error after cutting off
a relative exponential, uniform over the closed balls of both couplings. -/
def cost (K β D : ℝ) : ℝ :=
  2 * Real.exp (2 * (|β| * D) + 2 * max (4 * |β| * K) (2 * (|β| * D)) *
    Real.exp (max (4 * |β| * K) (2 * (|β| * D))))

lemma cost_pos (K β D : ℝ) : 0 < cost K β D := mul_pos (by norm_num) (Real.exp_pos _)

variable {K M : ℝ} {X : Joint α d (n+1)} {Y : Joint γ d (n+1)}

lemma local_cost (hk : ‖η.h‖ ≤ K) (β D : ℝ) :
    2 * price η (-β) D ≤ cost K β D := by
  have h : 4 * |β| * ‖η.h‖ ≤ max (4 * |β| * K) (2 * (|β| * D)) :=
    (mul_le_mul_of_nonneg_left hk (by positivity)).trans (le_max_left _ _)
  have hm := (by positivity : 0 ≤ 4 * |β| * ‖η.h‖).trans h
  unfold cost price
  rw [abs_neg]
  gcongr

lemma far_cost (hk : ‖η.h‖ ≤ K) (β D : ℝ) :
    rapidCost η (-β) D D 2 ≤ cost K β D := by
  have h : max (4 * |β| * ‖η.h‖) (2 * (|β| * D)) ≤ max (4 * |β| * K) (2 * (|β| * D)) :=
    max_le_max (mul_le_mul_of_nonneg_left hk (by positivity)) le_rfl
  have hm := (by positivity : 0 ≤ 4 * |β| * ‖η.h‖).trans
    ((le_max_left _ _).trans h)
  have hm' := (by positivity : 0 ≤ 4 * |β| * ‖η.h‖).trans
    (le_max_left _ (2 * (|β| * D)))
  unfold cost rapidCost layerCost
  rw [abs_neg]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  gcongr

lemma patch_estimates {i : Fin (n+1)} (hk : ‖η.h‖ ≤ K) (β : ℝ) (hx : OnSite i X)
    (hb : ‖X‖ ≤ D) (hl : l ≤ n) :
    let A := relative (free η α n) (free η α n + X) β
    let W := ratio η i 0 X (-β) l
    ‖A‖ ≤ cost K β D ∧ ‖W‖ ≤ cost K β D ∧ ‖A-W‖ ≤ cost K β D * (1/2)^l := by
  have hd := (norm_nonneg _).trans hb
  have h := ratio_norm η i 0 X (-β) (zero_onSite _) hx hd (norm_zero.trans_le hd) hb
  have ht := ratio_tail η i 0 X (-β) (zero_onSite _) hx hd (norm_zero.trans_le hd) hb hl
  have hc := local_cost hk β D
  have he := relative_eq η β i (0 : Joint α d (n+1)) X
  rw [add_zero] at he
  dsimp only
  rw [he]
  refine ⟨(h n).trans hc,(h l).trans hc,ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  exact (le_mul_of_one_le_left (price_pos η (-β) D).le (by norm_num : (1:ℝ) ≤ 2)).trans hc

lemma value_bound {i : Fin (n+1)} (hk : ‖η.h‖ ≤ K) (β : ℝ)
    (hx : OnSite i X) (hb : ‖X‖ ≤ D) :
    ‖value η β X‖ ≤ cost K β D := by
  rw [value_eq]
  exact (norm_gibbs_le _ _ _ (free_herm η)).trans (patch_estimates hk β hx hb le_rfl).1


lemma patch_decay (L : Buffer M) (hk : ‖η.h‖ ≤ K) (hm : correctionBound η (β/2) ≤ M)
    (hx : OnSite 0 X) (hy : OnSite (Fin.last n) Y)
    (hb : ‖X‖ ≤ D) (hd : ‖Y‖ ≤ D) (hl : 4*l+2 ≤ n) :
    let W := ratio η 0 0 (eA2 γ X) (-β) l
    let U := ratio η (Fin.last n) 0 (eB2 α Y) (-β) l
    ‖connected (free η (α × γ) n) β W U‖ ≤
      L.coeff * cost K β D * cost K β D * L.q⁻¹^l := by
  dsimp only
  rw [ratio_first,ratio_second,free_cross,HZ_all]
  let W := ratio η 0 0 X (-β) l
  let U := ratio η (Fin.last n) 0 Y (-β) l
  have hw : Before (l+1) (ptrA W) := by
    intro i hi
    apply ratio_away η _ (zero_onSite _) hx
    simp [offset]
    omega
  have hu : After (n-l) (ptrA U) := by
    intro i hi
    apply ratio_away η _ (zero_onSite _) hy
    simp only [offset,Fin.val_last]
    omega
  have h₁ : ‖ptrA W‖ ≤ cost K β D :=
    (norm_ptrA _).trans (patch_estimates hk β hx hb (by omega : l ≤ n)).2.1
  have h₂ : ‖ptrA U‖ ≤ cost K β D :=
    (norm_ptrA _).trans (patch_estimates hk β hy hd (by omega : l ≤ n)).2.1
  have h₃ := finite_decay η univ L hm hw hu (by omega) (Or.inr (by omega : l+1+2*l+1 ≤ n-l))
  have hq := L.qpos
  have hc := L.coeff_pos
  have hR := cost_pos K β D
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact h₃.trans (by gcongr)

def loss {M : ℝ} (L : Buffer M) (K β D : ℝ) :=
  (4 + L.coeff) * cost K β D ^ 2

lemma loss_pos (L : Buffer M) (K β D : ℝ) : 0 < loss L K β D := by
  have h := L.coeff_pos
  have hR := cost_pos K β D
  unfold loss
  positivity

/-- The error in the product rule decays exponentially in the separation,
uniformly in both register dimensions. -/
theorem separation (L : Buffer M) (hk : ‖η.h‖ ≤ K) (hm : correctionBound η (β/2) ≤ M)
    (hx : OnSite 0 X) (hy : OnSite (Fin.last n) Y)
    (hb : ‖X‖ ≤ D) (hd : ‖Y‖ ≤ D) (hl : 4*l+2 ≤ n) :
    ‖value η β (eA2 γ X + eB2 α Y) - value η β X * value η β Y‖ ≤
      loss L K β D * L.q⁻¹^l := by
  have h₁ := hx.left γ
  have h₂ := hy.right α
  have he : ‖eA2 γ X‖ ≤ D := by rw [norm_eA2_eq]; exact hb
  have hf : ‖eB2 α Y‖ ≤ D := by rw [norm_eB2_eq]; exact hd
  have hg := hx.opposite hy (by simp [Fin.ext_iff]; omega)
  have h := patch_estimates hk β h₁ he (by omega : l ≤ n)
  have k := patch_estimates hk β h₂ hf (by omega : l ≤ n)
  have hw := remote_layer_of_norm η (-β) (le_rfl : (2:ℝ) ≤ 2) (zero_onSite _) h₂
    h₁ he ((norm_nonneg _).trans hd) (norm_zero.trans_le ((norm_nonneg _).trans hd)) hf
    (by simp [offset]) (Commute.zero_left _) hg.symm (by omega : l ≤ n)
  dsimp only at hw
  rw [add_zero,neg_neg,add_right_comm _ (eB2 α Y)] at hw
  rw [← value_left γ η β X,← value_right α η β Y,value_eq,value_eq,value_eq,
    ← add_assoc,← relative_chain _ (free η (α × γ) n + eA2 γ X)]
  have hR := cost_pos K β D
  have hq : (1:ℝ)/2 ≤ L.q⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le L.qpos (by linarith [L.small_rate])
  refine (product_error (free_herm η) h.1 k.2.1 h.2.2
    (hw.2.trans (mul_le_mul_of_nonneg_right (far_cost hk β D) (by positivity)))
    k.2.2 (patch_decay L hk hm hx hy hb hd hl)).trans ?_
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hq l
  unfold loss
  calc
    _ ≤ 4 * cost K β D * (cost K β D * L.q⁻¹ ^ l) +
        L.coeff * cost K β D * cost K β D * L.q⁻¹ ^ l := by gcongr
    _ = _ := by ring

end Kpz.ThermalDefect
