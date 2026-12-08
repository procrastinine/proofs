import Kpz.Experiment.FiniteChain
import Kpz.Experiment.CurrentLimit

/-! The trace limit is independent of the choice of expanding open boundaries. -/
noncomputable section
open Matrix Filter
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

/-- Any sequence of finite open chains which eventually contains each fixed interval
reproduces the same two-point function, for every pair of fixed local observables. -/
theorem tendsto_open_spinPair {b : ℕ → ℤ} {L : ℕ → ℕ}
    (hframe : ∀ M : ℕ, ∀ᶠ n in atTop, b n ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b n+L n)
    {v w : Hs d} (hv : v ∈ Loc d) (hw : w ∈ Loc d) (t : ℝ) :
    Tendsto (fun n => spinPair (toMat (b n) (L n) v) (heisenberg t (toMat (b n) (L n) w)))
      atTop (𝓝 ⟪v,U t w⟫_ℂ) := by
  obtain ⟨Nv,hv⟩ := hv
  obtain ⟨Nw,hw⟩ := hw
  apply ((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ) ((swapBond d).tendsto_UΛ_of_frames hframe t w)).congr'
  filter_upwards [hframe Nv,hframe Nw] with n hNv hNw
  have sub {m : ℕ} (hm : b n ≤ -(m:ℤ) ∧ (m:ℤ)+1 ≤ b n+L n) :
      Iv (-(m:ℤ)) (2*m+1) ⊆ Iv (b n) (L n) := Iv_subset hm.1 (by push_cast; omega)
  rw [spinPair_heisenberg (b n),emb_eq_of_mem (HL_mono (sub hNv) hv),emb_eq_of_mem (HL_mono (sub hNw) hw)]

/-- Literal trace of the finite SWAP-spin correlation for an arbitrary two-sided exhaustion. -/
theorem tendsto_open_trace_swap_chain {b : ℕ → ℤ} {L : ℕ → ℕ}
    (hframe : ∀ M : ℕ, ∀ᶠ n in atTop, b n ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b n+L n)
    {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (t : ℝ) (x : ℤ) :
    Tendsto (fun n => trace (siteCharge q (b n) (L n) x *
      (spinUnitary d (L n) t * siteCharge q (b n) (L n) 0 * spinUnitary d (L n) (-t))) /
      ((d:ℂ)^L n*(chi q:ℂ))) atTop (𝓝 (ct q t x : ℂ)) := by
  rw [ct_eq hH]
  have h := tendsto_open_spinPair hframe (mem_Loc_of_mem (qv_mem (q:=q) x)) (mem_Loc_of_mem (qv_mem (q:=q) 0)) t
  apply (h.div_const (chi q:ℂ)).congr'
  filter_upwards [hframe x.natAbs] with n hn
  have hx : b n ≤ x ∧ x < b n+L n := by omega
  have hz : b n ≤ 0 ∧ 0 < b n+L n := by omega
  have hqv (y : ℤ) (hy : b n ≤ y ∧ y < b n+L n) :
      toMat (b n) (L n) (qv q y) = siteCharge q (b n) (L n) y := by
    rw [toMat_qv hy.1 hy.2,siteCharge,dif_pos hy]
  change spinPair _ (heisenberg t _)/(chi q:ℂ) = _
  rw [hqv _ hx,hqv _ hz]
  simp only [spinPair,siteCharge_hermitian hH,heisenberg,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Kpz.Experiment

