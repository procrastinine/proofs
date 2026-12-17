import Kpz.ThermalState.MarkCurrent
import Kpz.ThermalState.MarkProjection

/-!
# Mean spin variance of one block

A spin paired with the total spin sees only the block containing
the first observed site. Summing over the position of that site
within each length recovers the block variance. The stationary
normalization is exactly the reciprocal mean length.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- Complex covariance of a single spin with a full block spin. -/
def siteCovariance (η : Bond d) (β : ℝ) (q : One d) (p : Position) :=
  ntr (state η β p.1 * (loc p.2 q * sumSpin q (p.1+1)))

/-- Spin variance in a block of physical length n+1. -/
def blockVariance (η : Bond d) (β : ℝ) (q : One d) (n : ℕ) :=
  (ntr (state η β n * (sumSpin q (n+1) * sumSpin q (n+1)))).re

theorem site_sum_block (η : Bond d) (β : ℝ) (q : One d) (n : ℕ) :
    ∑ i : Fin (n+1), siteCovariance η β q ⟨n,i⟩ =
      ntr (state η β n * (sumSpin q (n+1) * sumSpin q (n+1))) := by
  simp only [siteCovariance, sumSpin, Finset.sum_mul, Finset.mul_sum, ntr_sum]
  rw [sum_comm]

theorem blockVariance_nonnegative (η : Bond d) (β : ℝ) {q : One d} (hq : qᴴ = q) (n : ℕ) :
    0 ≤ blockVariance η β q n := by
  have he : (sumSpin q (n+1))ᴴ = sumSpin q (n+1) := by
    simp only [sumSpin, conjTranspose_sum, conjTranspose_loc, hq]
  have hp : 0 ≤ sumSpin q (n+1) * sumSpin q (n+1) := by
    simpa only [star_eq_conjTranspose, he] using star_mul_self_nonneg (sumSpin q (n+1))
  exact (Complex.nonneg_iff.mp (nonneg_ntr_product (state_positive η β _) hp)).1

theorem blockVariance_moment (η : Bond d) (β : ℝ) (L : Law) (q : One d) (k : ℕ) :
    Summable (fun n => L.w n * ((n+1:ℕ):ℝ)^k * |blockVariance η β q n|) := by
  apply ((L.length_moment (k+2)).mul_left (‖q‖^2)).of_nonneg_of_le
  · exact fun _ => mul_nonneg (mul_nonneg (L.wpos _).le (by positivity)) (abs_nonneg _)
  · intro n
    have h : |blockVariance η β q n| ≤
        (‖q‖ * ((n+1:ℕ):ℝ)^1) * (‖q‖ * ((n+1:ℕ):ℝ)^1) :=
      (Complex.abs_re_le_norm _).trans ((state_estimate (state_positive η β _)
        (state_normalized η β _) _).trans ((norm_mul_le _ _).trans
          (mul_le_mul (spin_norm _ _) (spin_norm _ _) (norm_nonneg _) (by positivity))))
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (L.wpos n).le
      (by positivity : 0 ≤ ((n+1:ℕ):ℝ)^k))).trans_eq (by rw [pow_add]; ring)


variable {q : One d} {β : ℝ}

/-- A centered spin has zero total expectation on every renewal block. -/
def BlockCentered (η : Bond d) (β : ℝ) (q : One d) :=
  ∀ j, ntr (state η β j * sumSpin q (j+1)) = 0

theorem BlockCentered.sum_zero (hz : BlockCentered η β q) (js : List ℕ) :
    ntr ((chain η β js).mat * sumSpin q (chain η β js).len) = 0 := by
  induction js with
  | nil =>
    change ntr ((1 : Obs d 0) * sumSpin q 0) = 0
    rw [sumSpin,Fin.sum_univ_zero,Matrix.mul_zero,ntr_zero]
  | cons j js ih =>
    let P := chain η β js
    change ntr (tensor (state η β j) P.mat * sumSpin q (j+1+P.len)) = 0
    rw [split_spin,Matrix.mul_add,ntr_add,tensor_front _ _ _ P.normalized,
      tensor_back _ _ _ (state_normalized _ _ _),hz j,ih,add_zero]

lemma BlockCentered.first_site (hz : BlockCentered η β q) (js : List ℕ) (j : ℕ)
    (i : Fin (j+1)) (hi : i.val + 2 ≤ j+1 + span js 0) :
    onChain η β (loc 0 q) (sumSpin q) i.val (j::js) =
      siteCovariance η β q ⟨j,i⟩ := by
  let P := chain η β js
  change ntr (tensor (state η β j) P.mat * (padL d 0 (j+1+P.len) i.val 2 (loc 0 q) *
    sumSpin q (j+1+P.len))) = _
  have h : i.val + 2 ≤ j+1+P.len := by rw [chain_length]; exact hi
  rw [padL_loc h 0 0 (Fin.castAdd P.len i) (by simp),← front_loc,split_spin,
    Matrix.mul_add,← front_mul,Matrix.mul_add,ntr_add,tensor_front _ _ _ P.normalized,
    tensor_front_back,hz.sum_zero js,mul_zero,add_zero]
  rfl

theorem BlockCentered.sees (hz : BlockCentered η β q) :
    SeesBond (onChain η β (loc 0 q) (sumSpin q)) where
  before i j js hj hi := by
    let P := chain η β js
    have h : i-j-1+2 ≤ P.len := by rw [chain_length]; rw [span] at hi; omega
    have he := pairing_tail (loc (0 : Fin 2) q) (sumSpin q) (interval η β j) P h
    rw [show (interval η β j).len+(i-j-1) = i by change j+1+(i-j-1)=i;omega] at he
    rw [onChain,chain,he,split_spin,Matrix.mul_add,← back_mul,Matrix.mul_add,ntr_add,
      (commute_parts _ _).symm.eq,tensor_front_back,
      show ntr ((interval η β j).mat * sumSpin q (interval η β j).len) = 0 from hz j,
      zero_mul,zero_add,tensor_back _ _ _ (interval η β j).normalized]
    rfl
  single i j js := by
    let k : Fin (i+j+1+1) := ⟨i,by omega⟩
    exact (hz.first_site js _ k (by dsimp [k];omega)).trans
      (hz.first_site [] _ k (by dsimp [k];omega)).symm
  crossing i j js := by
    exact (hz.first_site (j::js) _ (Fin.last i) (by simp only [span,Fin.val_last];omega)).trans
      (hz.first_site [j] _ (Fin.last i) (by simp only [span,Fin.val_last];omega)).symm

theorem BlockCentered.site (hz : BlockCentered η β q) (m : Mark) :
    markedPair η β (loc 0 q) (sumSpin q) m = siteCovariance η β q (Mark.first m) := by
  rw [← markedPair_eq]
  rcases m with ⟨i,j⟩|⟨i,j⟩
  · exact hz.first_site [] (i+j+1) ⟨i,by omega⟩ (by dsimp;omega)
  · exact hz.first_site [j] i (Fin.last i) (by simp only [span,Fin.val_last];omega)

theorem centre_exhausts :
    Tendsto (fun n => univ.image (offset (middle n).castSucc)) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [eventually_ge_atTop (A.sup Int.natAbs)] with n hn
  intro z hz
  have he := (le_sup (f:=Int.natAbs) hz).trans hn
  refine mem_image.mpr ⟨⟨(z+(n+1:ℤ)).toNat,by unfold edges;omega⟩,mem_univ _,?_⟩
  simp only [offset,Fin.val_castSucc,middle]
  omega

theorem centre_limit (hq : qᴴ = q) (hz : ZeroSpin η β q) :
    Tendsto (fun n => gibbs (chainH η n) β
      (padL d 0 (edges n+1) (n+1) 2 (loc 0 q) * sumSpin q (edges n+1)))
      atTop (𝓝 (susceptibility η q β:ℂ)) := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η β)
  have hp := L.coeff_pos
  have ha := L.qpos
  have hb := L.rho_pos
  have hs : Summable (spinCorrelation η q β) := by
    refine ((geom_summable hb.le L.rho_lt).mul_left (L.q * (L.coeff * ‖q‖^2))).of_norm_bounded ?_
    intro z
    rw [Real.norm_eq_abs]
    exact (pair_bulk L le_rfl hz z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hb.le L.rho_lt.le (by omega)) (by positivity))
  have ht : Tendsto (fun n => (↑(∑ z ∈ univ.image (offset (middle n).castSucc),
      spinCorrelation η q β z):ℂ)) atTop (𝓝 (susceptibility η q β:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hs.hasSum.comp centre_exhausts)
  have hk := mul_nonneg ha.le (L.pairConstant_nonneg q)
  have he := boxCost_tendsto_zero 1 hk hb.le L.rho_lt
  simp only [pow_one] at he
  refine ht.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he
  rw [dist_comm,dist_eq_norm,
    padL_loc (by unfold edges;omega) 0 0 (middle n).castSucc (by simp [middle]),
    sumSpin,Finset.mul_sum,gibbs_sum,sum_image (offset_injective _).injOn,
    Complex.ofReal_sum,← Finset.sum_sub_distrib]
  refine norm_box_sum _ (mul_nonneg hk (pow_nonneg hb.le _))
    (fun j _ => pair_error L le_rfl hz hq _ j ?_ ?_)
  · simp only [Fin.le_def,innerLeft,margin,Fin.val_castSucc,middle];omega
  · simp only [Fin.le_def,innerRight,margin,edges,Fin.val_castSucc,middle];omega

theorem BlockCentered.marked (hz : BlockCentered η β q) (hq : qᴴ = q)
    (h₀ : ZeroSpin η β q) (S : Scale (Z η β)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) * siteCovariance η β q (Mark.first m))
      (susceptibility η q β:ℂ) := by
  let L := law η β S
  let f := onChain η β (loc 0 q) (sumSpin q)
  have hs : Summable (fun m => (L.markRaw m:ℂ) * Mark.eval f m) :=
    L.integrable (k:=1) (C:=‖loc (0 : Fin 2) q‖*‖q‖) fun m => by
      rw [show Mark.eval f m = _ from markedPair_eq η β (loc 0 q) (sumSpin q) m]
      exact markedPair_norm η β _ (spin_norm _) _
  have hu : Tendsto (fun n : ℕ => edges n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by unfold edges; dsimp; omega) tendsto_id
  have ht : Tendsto (fun n => L.allPieces f (n+1) (n+1+n+2)) atTop
      (𝓝 ((L.c:ℂ)*(susceptibility η q β:ℂ))) := by
    refine ((L.complex_converges.comp hu).mul (centre_limit hq h₀)).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [L,f,show n+1+n+2 = edges n+1 by unfold edges;omega,
      Function.comp_apply,pieces_pairing,chainH]
  refine (L.marked_sum hz.sees hs (tendsto_add_atTop_nat 1) tendsto_id ht).congr_fun ?_
  intro m
  rw [markedPair_eq,hz.site]

theorem BlockCentered.mean (hz : BlockCentered η β q) (hq : qᴴ = q)
    (h₀ : ZeroSpin η β q) (S : Scale (Z η β)) :
    HasSum (fun n => (law η β S).w n * blockVariance η β q n)
      ((law η β S).c⁻¹ * susceptibility η q β) := by
  have h := (law η β S).first_length (hz.marked hq h₀ S)
  simp_rw [site_sum_block] at h
  simpa only [blockVariance, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    ← Complex.ofReal_inv, zero_mul, sub_zero] using Complex.hasSum_re h

variable (he : η.h = toCfg h) (hi : Invariant V h)
include he hi

theorem centered_act (v : Fin N → ℝ) (β : ℝ) : BlockCentered η β (V.act v) :=
  fun j => (interval_invariant he hi β j).sum_act v

theorem site_mark (v : Fin N → ℝ) (β : ℝ) (m : Mark) :
    markedPair η β (loc 0 (V.act v)) (sumSpin (V.act v)) m =
      siteCovariance η β (V.act v) (Mark.first m) :=
  (centered_act he hi v β).site m

theorem central_spin_sum (v : Fin N → ℝ) (β : ℝ) :
    Tendsto (fun n => gibbs (chainH η n) β
      (padL d 0 (edges n+1) (n+1) 2 (loc 0 (V.act v)) * sumSpin (V.act v) (edges n+1)))
      atTop (𝓝 (susceptibility η (V.act v) β:ℂ)) :=
  centre_limit (V.act_herm v) (zeroSpin_act he hi v β)

theorem marked_site_spin (v : Fin N → ℝ) (β : ℝ) (S : Scale (Z η β)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) * siteCovariance η β (V.act v) (Mark.first m))
      (susceptibility η (V.act v) β:ℂ) :=
  (centered_act he hi v β).marked (V.act_herm v) (zeroSpin_act he hi v β) S

/-- The mean block variance is the mean physical length times the
infinite-chain susceptibility in the same direction. -/
theorem mean_block_variance (v : Fin N → ℝ) (β : ℝ) (S : Scale (Z η β)) :
    HasSum (fun n => (law η β S).w n * blockVariance η β (V.act v) n)
      ((law η β S).c⁻¹ * susceptibility η (V.act v) β) :=
  (centered_act he hi v β).mean (V.act_herm v) (zeroSpin_act he hi v β) S

end Kpz.ThermalState.Block
