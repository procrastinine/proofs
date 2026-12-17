import Kpz.ThermalRegister.CutCluster

/-!
# Removing a distant register from a Gibbs pairing

The bound is independent of the dimensions of the two registers.
The local boundary operators may vary with chain length.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] [Nonempty α] [Nonempty γ]
    {r t : ℕ} {b : Bool} {η : Bond d} {β B D : ℝ}
    {X : Joint α d (edges n+1)} {Y A : Joint γ d (edges n+1)}

lemma endpoint_distance (b : Bool) (n : ℕ) :
    (offset (endSite b n) (endSite (!b) n)).natAbs = n := by
  cases b <;> simp [offset,endSite]

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma endpoint_comm (hx : OnSite (endSite b (edges n)) X)
    (hy : OnSite (endSite (!b) (edges n)) Y) :
    Commute (eA2 γ X) (eB2 α Y) := by
  refine hx.opposite hy (fun h => ?_)
  have hh := endpoint_distance b (edges n)
  rw [h] at hh
  simp [offset,edges] at hh

def crossError (L : Buffer (correctionBound η (β/2))) (B D : ℝ) (t : ℕ) :=
  2 * (remoteCost η (-β) B D * (1/2)^t) * (2 * price η (-β) D) +
    2 * (2 * price η (-β) B) * (price η (-β) D * (1/2)^t) +
    L.coeff * (2 * price η (-β) B) * (2 * price η (-β) D) * L.q⁻¹^t

theorem cross_estimate (L : Buffer (correctionBound η (β/2)))
    (hx : Perturbation (endSite b (edges n)) X B)
    (hy : Perturbation (endSite (!b) (edges n)) Y D)
    (ha : Separated b n r A) (ht : 3*t + r + 1 ≤ n) :
    let F := free η (α × γ) (edges n)
    let H := F + eB2 α Y
    let K := F + eA2 γ X + eB2 α Y
    ‖connected F β (relative H K β) (eB2 α A * (relative F H β)ᴴ)‖ ≤
      crossError L B D t * ‖eB2 α A‖ := by
  have hl : t ≤ edges n := by unfold edges; omega
  have hz := hy.right α
  have hc := remote_ratio η β (hx.left γ) hz (endpoint_distance b _)
    (endpoint_comm hx.site hy.site) hl
  refine connected_replace _ β (free_herm η) _ _ _ _ _ ((hx.left γ).short η β t)
    ?_ hc.2.2 ?_ (cross_decay L hx hy ha ht)
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact hz.relative_norm η β
  · rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    exact hz.relative_tail η β hl

theorem cross_variation (L : Buffer (correctionBound η (β/2)))
    (hx : Perturbation (endSite b (edges n)) X B)
    (hy : Perturbation (endSite (!b) (edges n)) Y D)
    (ha : Separated b n r A) (ht : 3*t + r + 1 ≤ n) :
    let F := free η (α × γ) (edges n)
    let K := F + eA2 γ X + eB2 α Y
    ‖gibbs K β (eB2 α A) - gibbs (free η γ (edges n) + Y) β A‖ ≤
      2 * crossError L B D t * ‖A‖ * (2 * price η (-β) D) * (2 * remoteCost η (-β) B D) := by
  have hz := hy.right α
  have hc := remote_ratio η β (hx.left γ) hz (endpoint_distance b _)
    (endpoint_comm hx.site hy.site) (Nat.zero_le _)
  have he := cross_estimate L hx hy (separated_one (α:=γ) (r:=r)) ht
  simp only [map_one,Matrix.one_mul,norm_one,mul_one] at he
  have hh := cross_estimate L hx hy ha ht
  have hk : (free η (α × γ) (edges n) + eA2 γ X + eB2 α Y)ᴴ =
      free η (α × γ) (edges n) + eA2 γ X + eB2 α Y := by
    rw [Matrix.conjTranspose_add,(hx.left γ).hermitian,hz.herm]
  have hf := compare_weight _ _ _ β (free_herm η) (hz.hermitian η) hk _
    (hz.relative_inv η β) hc.1 hh he
  have hs := gibbs_hom (eB2 α) (free η γ (edges n) + Y) A β
  rw [map_add,free,eB2_site] at hs
  rw [norm_eB2_eq] at hf
  exact (show gibbs (free η (α × γ) (edges n) + eB2 α Y) β (eB2 α A) =
    gibbs (free η γ (edges n) + Y) β A from hs) ▸ hf


open Filter
open scoped Topology

lemma cross_limit (L : Buffer (correctionBound η (β/2))) (B D : ℝ) :
    Tendsto (fun n : ℕ => crossError L B D (n/4)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (4*k)] with n hn
    omega
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp ht
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr L.qpos.le)
    (inv_lt_one_of_one_lt₀ L.rate)).comp ht
  simpa only [Function.comp_def,crossError,mul_zero,zero_mul,add_zero] using
    ((((h₁.const_mul (remoteCost η (-β) B D)).const_mul 2).mul_const
      (2 * price η (-β) D)).add
      ((h₁.const_mul (price η (-β) D)).const_mul (2 * (2 * price η (-β) B)))).add
      (h₂.const_mul (L.coeff * (2 * price η (-β) B) * (2 * price η (-β) D)))

theorem remove_opposite (η : Bond d) (β : ℝ) (b : Bool)
    {X : ∀ n, Joint α d (edges n+1)} {Y A : ∀ n, Joint γ d (edges n+1)} {M : ℝ}
    (hx : ∀ n, Perturbation (endSite b (edges n)) (X n) B)
    (hy : ∀ n, Perturbation (endSite (!b) (edges n)) (Y n) D)
    (ha : ∀ᶠ n in atTop, Separated b n r (A n))
    (hm : ∀ᶠ n in atTop, ‖A n‖ ≤ M) :
    Tendsto (fun n => gibbs (free η (α × γ) (edges n) + eA2 γ (X n) + eB2 α (Y n)) β
      (eB2 α (A n)) - gibbs (free η γ (edges n) + Y n) β (A n)) atTop (𝓝 0) := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  have hl := ((((cross_limit L B D).const_mul 2).mul_const M).mul_const
    (2 * price η (-β) D)).mul_const (2 * remoteCost η (-β) B D)
  simp only [mul_zero,zero_mul] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop (4*(r+1)),ha,hm] with n hn hs hd
  refine (cross_variation L (hx n) (hy n) hs (t:=n/4) (by omega)).trans ?_
  have h₁ := price_pos η (-β) D
  have h₂ := price_pos η (-β) B
  have h₃ := remoteCost_pos η (-β) B D
  have hq := L.qpos
  have hc := L.coeff_pos
  have he : 0 ≤ crossError L B D (n/4) := by unfold crossError; positivity
  gcongr

end Auxiliary
end Kpz.ThermalTransport
