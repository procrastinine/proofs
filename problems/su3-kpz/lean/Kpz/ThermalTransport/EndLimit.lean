import Kpz.ThermalTransport.EndEstimate

/-!
# Far boundary perturbations do not change local thermal averages

In the open chain we let the register interact at either end, with
uniformly bounded strength. The perturbation itself may change as the
chain grows. Its effect on a test with fixed support tends to zero by
the competition between localization of the relative weight and Gibbs
clustering on disjoint intervals.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
variable {d n r t : ℕ} [NeZero d] {η : Bond d} {B β : ℝ}

/-- Left end for false, right end for true. -/
def endSite (b : Bool) (m : ℕ) : Fin (m+1) := if b then Fin.last m else ⟨0,by omega⟩

def Central (n r : ℕ) (A : Obs d (edges n+1)) : Prop :=
  Before (n+1+r+1) A ∧ After (n+1-r) A

theorem fixed_central {v : Loc d} (hv : Supported v r) (n : ℕ) :
    Central n r (inBox n 0 v) := by
  refine ⟨hv.before n,?_⟩
  intro i hi
  apply comm_toMat hv
  simp only [Iv,Set.mem_ofPred_eq]
  push_cast
  omega

omit [NeZero d] in
theorem Central.adjoint {A : Obs d (edges n+1)} (h : Central n r A) :
    Central n r Aᴴ := ⟨h.1.adjoint,h.2.adjoint⟩

omit [NeZero d] in
theorem Central.mul {A D : Obs d (edges n+1)} (h : Central n r A) (h' : Central n r D) :
    Central n r (A*D) := ⟨h.1.mul h'.1,h.2.mul h'.2⟩

theorem distant (L : Buffer (correctionBound η (β/2))) (b : Bool)
    {A W : Obs d (edges n+1)} (ha : Central n r A)
    (hw : ∀ j, t < (offset (endSite b (edges n)) j).natAbs → (siteMU j).Comm W)
    (ht : 3*t + r + 1 ≤ n) :
    ‖connected (chainH η n) β W A‖ ≤ L.coeff * ‖W‖ * ‖A‖ * L.q⁻¹^t := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos L.qpos _)]
  have he : bondEnergy η (Finset.univ : Finset (Fin (edges n))) = chainH η n := by
    rw [bondEnergy,chainH,Yangian.HZ_bonds]
  rw [← he]
  cases b with
  | false =>
    have hW : Before (t+1) W := by
      intro j hj
      apply hw
      simp only [offset,endSite,Bool.false_eq_true,ite_false]
      omega
    exact finite_decay η _ L le_rfl hW ha.2 (by unfold edges; omega) (Or.inr (by omega))
  | true =>
    have hW : After (edges n-t) W := by
      intro j hj
      apply hw
      simp only [offset,endSite,ite_true,Fin.val_last]
      omega
    have hc := commute_separate (Before.weaken ha.1
      (show n+1+r+1 ≤ edges n-t by unfold edges; omega)) hW
    have hs : connected (bondEnergy η (Finset.univ : Finset (Fin (edges n)))) β W A =
        connected (bondEnergy η (Finset.univ : Finset (Fin (edges n)))) β A W := by
      rw [connected,connected,hc.eq,mul_comm (gibbs _ β W)]
    rw [hs,mul_right_comm L.coeff]
    exact finite_decay η _ L le_rfl ha.1 hW (by omega) (Or.inr (by unfold edges; omega))

/-- No limiting assumption on the register state is needed. -/
theorem end_limit (η : Bond d) (β : ℝ) (b : Bool)
    {X : ∀ n : ℕ, Joint α d (edges n+1)}
    (hX : ∀ n, Perturbation (endSite b (edges n)) (X n) B)
    {A : ∀ n, Obs d (edges n+1)} {D : ℝ}
    (ha : ∀ n, Central n r (A n)) (hd : ∀ᶠ n in atTop, ‖A n‖ ≤ D) :
    Tendsto (fun n => gibbs (free η α (edges n) + X n) β (siteHom α _ (A n)) -
      gibbs (chainH η n) β (A n)) atTop (𝓝 0) := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  let C := price η (-β) B
  have ht : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (4*k)] with n hn
    omega
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp ht
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr L.qpos.le)
    (inv_lt_one_of_one_lt₀ L.rate)).comp ht
  have hlim : Tendsto (fun n : ℕ => (2 * (C * (1/2)^(n/4)) * D +
      L.coeff * (2*C) * D * L.q⁻¹^(n/4)) * (2*C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul,add_zero] using
      (((((h₁.const_mul C).const_mul 2).mul_const D).add
        (h₂.const_mul (L.coeff * (2*C) * D))).mul_const (2*C))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (4*(r+1)),hd] with n hn hd'
  have hp := price_pos η (-β) B
  have hq := L.qpos
  have hl := L.coeff_pos
  have hD := (norm_nonneg _).trans hd'
  have h := (hX n).stability η β (A n) (r := n/4) (by unfold edges; omega)
    (D := L.coeff * (2*C) * D * L.q⁻¹^(n/4)) (by
      intro W hw hw'
      exact (distant L b (ha n) hw (by omega)).trans (by unfold C; gcongr))
  refine h.trans ?_
  unfold C
  gcongr

end Kpz.ThermalTransport.Auxiliary
