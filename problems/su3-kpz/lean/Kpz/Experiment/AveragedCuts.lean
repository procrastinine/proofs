import Kpz.Experiment.ColourBasis
import Kpz.Transport.CutFourier

/-!
# Averaging the transfer over cuts

Second step of the proof of thm:transfer-moments.  With the colours of all sites
measured at both times, let `J_r` be the transfer through the cut `(r, r+1)` and
`J̄_L = L⁻¹ Σ_{r=1}^L J_r`.  Then `J̄_L = F(σ) - F(ρ)` with
`F = Σ_{x ≤ 0} q_x + Σ_{x=1}^L w_x q_x`, `w_x = (L-x+1)/L` (proof of thm:transfer-moments), and
`E J̄_L² = ‖F - τ^Λ_t(F)‖²` converges, as the volume grows, to
`‖L⁻¹ Σ_{r=1}^L 𝖲^r N_t‖²` (`tendsto_averaged_cut_second`, proof of thm:transfer-moments), where
`N_t = ∫_0^t U_u j_0 du`.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Topology
namespace Kpz.Experiment

open Kpz.Rows Kpz.Setting
open Kpz.Lax Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- The weights `w_x = (L-x+1)/L` on the sites `x = 1, …, L` to the right of the cut, on the
interval `[-N+1, N]` (the site `x` has the index `N + x - 1`). -/
def cutW (N L : ℕ) : Fin (2 * N) → ℝ :=
  fun i => if N ≤ (i : ℕ) ∧ (i : ℕ) < N + L then ((L : ℝ) - (((i : ℕ) - N : ℕ) : ℝ)) / L else 0

lemma wCharge_add {r : ℕ} (q : Matrix (Fin d) (Fin d) ℂ) (a a' : Fin r → ℝ) :
    wCharge q (a + a') = wCharge q a + wCharge q a' := by
  unfold wCharge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Complex.ofReal_add, add_smul]

lemma colSum_add {r : ℕ} (μ : Fin d → ℝ) (a a' : Fin r → ℝ) (σ : Cfg d r) :
    colSum μ (a + a') σ = colSum μ a σ + colSum μ a' σ := by
  unfold colSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, add_mul]

lemma wCharge_cutW (q : Matrix (Fin d) (Fin d) ℂ) {N L : ℕ} (hLN : L ≤ N) :
    wCharge q (cutW N L) = ∑ x ∈ range L,
      ((((L : ℝ) - x) / L : ℝ) : ℂ) • siteCharge q (1 - (N : ℤ)) (2 * N) ((x : ℤ) + 1) := by
  unfold wCharge cutW
  rw [Finset.sum_fin_eq_sum_range]
  have hsub : Finset.Ico N (N + L) ⊆ Finset.range (2 * N) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    have h2 : N + x < 2 * N := by omega
    have hs : (1 - (N : ℤ)) ≤ (x : ℤ) + 1 ∧ (x : ℤ) + 1 < 1 - (N : ℤ) + (2 * N : ℕ) := by
      push_cast; omega
    have hfin : (⟨(((x : ℤ) + 1) - (1 - (N : ℤ))).toNat, by omega⟩ : Fin (2 * N)) = ⟨N + x, h2⟩ :=
      Fin.ext (by simp only; omega)
    rw [dif_pos h2, siteCharge, dif_pos hs, hfin]
    simp only
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · intro i hi hi'
    have h2 := Finset.mem_range.1 hi
    have h3 : ¬ (N ≤ i ∧ i < N + L) := fun h => hi' (Finset.mem_Ico.2 h)
    rw [dif_pos h2]
    simp [h3]

/-- The vector of `J̄_L` converges as the volume grows (proof of thm:transfer-moments): the left charge contributes the
integrated current through the bond `(0,1)` and each site `x = 1, …, L` contributes
`w_x (q_x - U_t q_x)`. -/
theorem tendsto_cut_vector (q : Matrix (Fin d) (Fin d) ℂ) (L : ℕ) (t : ℝ) :
    Tendsto (fun N : ℕ => emb (1 - (N : ℤ)) (2 * N) (wCharge q (leftW N + cutW N L) -
        heisenberg t (wCharge q (leftW N + cutW N L)))) atTop
      (𝓝 (Nt q t + ∑ x ∈ range L, ((((L : ℝ) - x) / L : ℝ) : ℂ) •
        (qv q ((x : ℤ) + 1) - U t (qv q ((x : ℤ) + 1))))) := by
  have h1 := tendsto_integrated_bond_current q t
  have h2 : Tendsto (fun N : ℕ => ∑ x ∈ range L, ((((L : ℝ) - x) / L : ℝ) : ℂ) •
      (qv q ((x : ℤ) + 1) - UΛ (1 - (N : ℤ)) (2 * N) t (qv q ((x : ℤ) + 1)))) atTop
      (𝓝 (∑ x ∈ range L, ((((L : ℝ) - x) / L : ℝ) : ℂ) •
        (qv q ((x : ℤ) + 1) - U t (qv q ((x : ℤ) + 1))))) := by
    apply tendsto_finsetSum
    intro x _
    exact (tendsto_const_nhds.sub ((swapBond d).tendsto_UΛ_open t _)).const_smul _
  apply (h1.add h2).congr'
  filter_upwards [eventually_ge_atTop (L + 1)] with N hN
  have hN0 : 0 < N := by omega
  have hLN : L ≤ N := by omega
  have key : ∀ x ∈ range L, emb (1 - (N : ℤ)) (2 * N)
      (((((L : ℝ) - x) / L : ℝ) : ℂ) • siteCharge q (1 - (N : ℤ)) (2 * N) ((x : ℤ) + 1)) =
      ((((L : ℝ) - x) / L : ℝ) : ℂ) • qv q ((x : ℤ) + 1) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    rw [emb_smul, emb_siteCharge _ _ _ _ ⟨by omega, by push_cast; omega⟩]
  have e1 := Finset.sum_congr rfl key
  have e2 : ∑ x ∈ range L, UΛ (1 - (N : ℤ)) (2 * N) t (emb (1 - (N : ℤ)) (2 * N)
      (((((L : ℝ) - x) / L : ℝ) : ℂ) • siteCharge q (1 - (N : ℤ)) (2 * N) ((x : ℤ) + 1))) =
      ∑ x ∈ range L, ((((L : ℝ) - x) / L : ℝ) : ℂ) •
        UΛ (1 - (N : ℤ)) (2 * N) t (qv q ((x : ℤ) + 1)) :=
    Finset.sum_congr rfl fun x hx => by rw [key x hx, map_smul]
  rw [← finite_charge_change q N hN0 t, wCharge_add, ← leftCharge_eq_wCharge, wCharge_cutW q hLN,
    emb_sub, emb_sub, ← UΛ_emb_heisenberg, ← UΛ_emb_heisenberg, emb_add, map_add, emb_sum, map_sum,
    e1, e2]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- Summation by parts for the weights `w_x = (L-x)/L`, `0 ≤ x < L`. -/
lemma abel_cut_weights {E : Type*} [AddCommGroup E] [Module ℂ E] (v : ℕ → E) {L : ℕ}
    (hL : 0 < L) :
    v 0 + ∑ x ∈ range L, ((((L : ℝ) - x) / L : ℝ) : ℂ) • (v (x + 1) - v x) =
      (L : ℂ)⁻¹ • ∑ x ∈ range L, v (x + 1) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have key : ∀ m : ℕ, ∑ x ∈ range m, ((((L : ℝ) - x) / L : ℝ) : ℂ) • (v (x + 1) - v x) =
      (L : ℂ)⁻¹ • ∑ x ∈ range m, v (x + 1) - v 0 + (((L : ℂ) - m) / L) • v m := by
    intro m
    induction m with
    | zero => simp [div_self hL0]
    | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      push_cast
      module
  rw [key L, sub_self, zero_div, zero_smul]
  abel

/-- **The averaged cut** (proof of thm:transfer-moments): as the volume grows, `E J̄_L²` converges to
`‖L⁻¹ Σ_{r=1}^L 𝖲^r N_t‖²`.  Here the charge is real diagonal with entries `μ`, the pair of colour
configurations has the law `d^{-2N}|⟨ρ|e^{-itH}|σ⟩|²` and `J̄_L = F(σ) - F(ρ)` with the weighted
colour sum `F` of weights `1` on the sites `x ≤ 0` and `(L-x+1)/L` on the sites `1 ≤ x ≤ L`. -/
theorem tendsto_averaged_cut_second (μ : Fin d → ℝ) {L : ℕ} (hL : 0 < L) (t : ℝ) :
    Tendsto (fun N : ℕ => ∫ j, j ^ 2 ∂twoLaw (spinUnitary d (2 * N) (-t))
        (colSum μ (leftW N + cutW N L))) atTop
      (𝓝 (‖(L : ℂ)⁻¹ • ∑ x ∈ range L,
        Sh ((x : ℤ) + 1) (Nt (diagonal fun c => (μ c : ℂ)) t)‖ ^ 2)) := by
  set q : Matrix (Fin d) (Fin d) ℂ := diagonal fun c => (μ c : ℂ) with hq
  have h := (tendsto_cut_vector q L t).norm.pow 2
  have e : Nt q t + ∑ x ∈ range L, ((((L : ℝ) - x) / L : ℝ) : ℂ) •
        (qv q ((x : ℤ) + 1) - U t (qv q ((x : ℤ) + 1))) =
      (L : ℂ)⁻¹ • ∑ x ∈ range L, Sh ((x : ℤ) + 1) (Nt q t) := by
    have hab := abel_cut_weights (fun x : ℕ => Sh (x : ℤ) (Nt q t)) hL
    simp only [Nat.cast_zero, Sh_zero, Nat.cast_add, Nat.cast_one] at hab
    rw [← hab]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hU := U_qv_sub (q := q) ((x : ℤ) + 1) t
    rw [add_sub_cancel_right, Kpz.Fibre.ShL_apply, Kpz.Fibre.ShL_apply] at hU
    rw [← neg_sub, hU, neg_sub]
  rw [e] at h
  refine h.congr fun N => ?_
  rw [twoLaw_spin_second (1 - (N : ℤ))]

end Kpz.Experiment
