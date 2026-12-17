import Kpz.ThermalCurrent.VertexShiftLag
import Kpz.ThermalTransport.Wave

/-!
# Finite waves from approximately centered cuts
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


def waveCut (R : Gate α d) (A : CutSeries α d) (k : ℝ) (N : ℕ) : CutSeries α d :=
  fun n => ∑ j ∈ Finset.range N, ph k j • shiftCut R A j n

lemma lag_row {i r N : ℕ} {f : ℕ → ℝ} {D M : ℝ}
    (hd : 0 ≤ D) (hm : 0 ≤ M)
    (hf : ∀ j ∈ Finset.range N, f j ≤ M ∧ (i+r < j ∨ j+r < i → f j ≤ D)) :
    ∑ j ∈ Finset.range N, f j ≤ (2*(r:ℝ)+1)*M + N*D := by
  let s := (Finset.range N).filter (· ∈ Icc (i-r) (i+r))
  have ht : s.card ≤ 2*r+1 := by
    have hh : s ⊆ Icc (i-r) (i+r) := fun j hj => (mem_filter.mp hj).2
    refine (card_le_card hh).trans ?_
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((if j ∈ Icc (i-r) (i+r) then M else 0) + D) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h,g⟩ := hf j hj
      split_ifs with hh
      · exact h.trans (le_add_of_nonneg_right hd)
      rw [mem_Icc] at hh
      rw [zero_add]
      exact g (by omega)
    _ = (s.card:ℝ)*M + N*D := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast ht

end Auxiliary

namespace Train

variable [Nonempty α] {U : Train η R} {A : CutSeries α d} {D M : ℝ} {b : Bool}

lemma wave_sum_le (U : Train η R) (β : ℝ) (A : CutSeries α d) (k : ℝ) (N n : ℕ) :
    U.rms β n (waveCut R A k N n) ^ 2 ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ‖gibbs (U.centre n) β ((shiftCut R A i n)ᴴ * shiftCut R A j n)‖ := by
  rw [rms_sq]
  refine (Complex.re_le_norm _).trans ?_
  simp only [waveCut,conjTranspose_sum,conjTranspose_smul,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,gibbs_sum,gibbs_smul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  rw [norm_mul,norm_ph,norm_mul,norm_star,norm_ph,one_mul,one_mul,swap_gibbs_norm]

lemma wave_cost (hu : U.FixedEnds) (ha : LocalCut A)
    (hs : ∀ᶠ n in atTop, Middle n r (A n)) (hm : U.NormBound β A M)
    (hp : U.HalfBound β b A D) (hd : 0 ≤ D) (k : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, U.rms β n (waveCut R A k N n) ^ 2 ≤
      N * ((2*(r:ℝ)+1)*(M+ε)^2 + N*((D+ε)*(M+ε)+ε)) := by
  have hc := hm.nonneg
  let f (n i j : ℕ) := ‖gibbs (U.centre n) β ((shiftCut R A i n)ᴴ * shiftCut R A j n)‖
  have hh (i j : ℕ) : ∀ᶠ n in atTop, f n i j ≤ (M+ε)^2 ∧
      (i+r < j ∨ j+r < i → f n i j ≤ (D+ε)*(M+ε)+ε) := by
    apply Eventually.and
    · filter_upwards [(hm.shift hu ha true i) ε hε,(hm.shift hu ha true j) ε hε] with n hi hj
      rw [sq]
      exact (U.rms_pair β n _ _).trans (mul_le_mul hi hj (U.rms_nonneg _ _ _) (by positivity))
    by_cases H : i+r < j ∨ j+r < i
    · rcases H with h | h
      · filter_upwards [hp.lag hu ha hm hs hd h hε] with n hn _ using hn
      filter_upwards [hp.lag hu ha hm hs hd h hε] with n hn _
      exact (swap_gibbs_norm U β n _ _).trans_le hn
    exact .of_forall (fun _ ht => (H ht).elim)
  have he := (eventually_all_finset (Finset.range N)).mpr fun i _ =>
    (eventually_all_finset (Finset.range N)).mpr fun j _ => hh i j
  filter_upwards [he] with n hn
  apply (wave_sum_le U β A k N n).trans
  have hrow := fun i hi => lag_row (f:=f n i) (by positivity) (sq_nonneg _) (hn i hi)
  exact (sum_le_sum hrow).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

theorem wave_bound (hu : U.FixedEnds) (ha : LocalCut A)
    (hs : ∀ᶠ n in atTop, Middle n r (A n)) (hm : U.NormBound β A M)
    (hp : U.HalfBound β b A D) (hd : 0 ≤ D) (k : ℝ) (N : ℕ) :
    U.NormBound β (waveCut R A k N)
      (Real.sqrt ((2*(r:ℝ)+1)*N)*M + N*Real.sqrt (D*M)) := by
  have hc := hm.nonneg
  let f (ε : ℝ) := Real.sqrt (N * ((2*(r:ℝ)+1)*(M+ε)^2 + N*((D+ε)*(M+ε)+ε)))
  have hf : Continuous f := by unfold f; fun_prop
  have hb : f 0 ≤ Real.sqrt ((2*(r:ℝ)+1)*N)*M + N*Real.sqrt (D*M) := by
    unfold f
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    simp only [add_zero]
    rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ 2 * (Real.sqrt ((2*(r:ℝ)+1)*N)*M) *
      (N*Real.sqrt (D*M)) from by positivity]
  intro δ hδ
  have hx : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hg : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  obtain ⟨ε,hε,he⟩ := (hx.and (hg.eventually
    (gt_mem_nhds (lt_add_of_pos_right (f 0) hδ)))).exists
  filter_upwards [wave_cost hu ha hs hm hp hd k N hε] with n hn
  exact ((Real.le_sqrt_of_sq_le hn).trans (le_of_lt he)).trans (add_le_add_left hb δ)

end Train
end Kpz.ThermalTransport
