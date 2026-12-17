import Kpz.YangianBoundary.OpenCrossing
import Kpz.YangianBoundary.CellCrossing
import Kpz.YangianEnergy.MomentVariation

/-!
# The infinite-volume crossing moment of open cells

We use the physical inverse temperature as a parameter. A uniform
comparison with rings proves convergence at any fixed temperature.
At zero inverse temperature the same estimate will let us take the
first derivative as well.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Periodic

open Kpz.Setting

variable {d n k : ℕ} [NeZero d] (η : Bond d) (q : One d)

def fullMoment (n : ℕ) (β : ℝ) :=
  (gibbs (chainH η n) β (crossing q 0 (n+2) (edges n+1))).re

lemma fullMoment_real (hq : qᴴ = q) (n : ℕ) (β : ℝ) :
    (fullMoment η q n β : ℂ) =
      gibbs (chainH η n) β (crossing q 0 (n+2) (edges n+1)) := by
  apply Complex.conj_eq_iff_re.mp
  have hs (a b : ℕ) : (segmentSpin (L:=edges n+1) q a b)ᴴ = segmentSpin q a b := by
    simp only [segmentSpin,conjTranspose_sum,conjTranspose_loc,hq]
  rw [Kpz.ThermalTransport.gibbs_star _ _ _ (chain_Hermitian ..),crossing,
    conjTranspose_mul,hs,hs,(commute_separate (segmentSpin_before _ _ _)
    (segmentSpin_after _ _ _)).eq]

lemma fullMoment_deriv (n : ℕ) (β : ℝ) :
    HasDerivAt (fullMoment η q n)
      (-(connected (chainH η n) β (chainH η n) (crossing q 0 (n+2) (edges n+1))).re) β :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt β (hasDerivAt_gibbs _ _ _ (chain_Hermitian ..))

lemma gibbs_scale {ι : Type} [Fintype ι] [DecidableEq ι] (H A : Matrix ι ι ℂ) (β : ℝ) :
    gibbs (β • H) 1 A = gibbs H β A := by
  simp only [gibbs,partition,weight,one_smul,smul_neg]

lemma scaled_chain {h : Two d} (hh : hᴴ = h) (β : ℝ)
    (hs : (β • h)ᴴ = β • h) (n : ℕ) :
    bondEnergy (openBond hs) (univ : Finset (Fin (edges n))) =
      β • chainH (openBond hh) n := by
  rw [chainH,HZ_all,bondEnergy,bondEnergy,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [bond_at (η:=openBond hs) (h:=β • h) rfl,bond_at (η:=openBond hh) (h:=h) rfl,
    ← place_apply,← place_apply,← Complex.coe_smul,map_smul,Complex.coe_smul]

def momentIndex (n : ℕ) := (n+1)/16

lemma momentIndex_bounds (n : ℕ) : 16*momentIndex n ≤ n+1 ∧ n+1 < 16*(momentIndex n+1) := by
  unfold momentIndex
  omega

lemma momentIndex_top : Tendsto momentIndex atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (16*b)] with n hn
  unfold momentIndex
  omega

lemma fullMoment_remainder {n k : ℕ} [NeZero k] (hn : n+1 < 16*(k+1))
    {s : ℝ} (hs : 0 < s) :
    |fullMoment η q n (0+s) - fullMoment η q n 0 - s * deriv (fullMoment η q n) 0| ≤
      (6 * (64*‖η.h‖)^2 * (‖q‖*64)^2) * (k:ℝ)^4 * s^2 := by
  let A : Obs d (edges n+1) := crossing q 0 (n+2) (edges n+1)
  have hr := tilt_remainder 1 (H:=0) (conjTranspose_zero) (chain_Hermitian η n)
    (Commute.zero_left _) A (L:=1) (by simp) 0 hs
  simp only [tilt,one_smul,zero_add,gibbs_scale,div_one,connected] at hr
  rw [(fullMoment_deriv η q n 0).deriv,zero_add]
  unfold fullMoment connected
  have hn' := NeZero.pos k
  have he : edges n = 2*(n+1) := rfl
  have ht : ‖chainH η n‖ ≤ 64*(k:ℝ)*‖η.h‖ := by
    rw [chainH,HZ_all]
    refine (bondEnergy_norm ..).trans ?_
    rw [card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : edges n ≤ 64*k)) (norm_nonneg _)
  have ha : ‖A‖ ≤ (‖q‖*(64*(k:ℝ)))^2 := by
    refine (crossing_norm ..).trans ?_
    have : ((edges n+1:ℕ):ℝ) ≤ 64*(k:ℝ) := by exact_mod_cast (by omega : edges n+1 ≤ 64*k)
    gcongr
  refine hr.trans ?_
  calc
    _ ≤ 6 * (64*(k:ℝ)*‖η.h‖)^2 * (‖q‖*(64*k))^2 * s^2 := by gcongr
    _ = _ := by ring

end Kpz.Yangian.Periodic

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

theorem cellMoment_compare {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ T →
      |fullMoment (Q.cellEnergy hc) (cellSpin (V.act v) m) n t -
        Q.momentCurve v m 0 c (momentIndex n) t| ≤
        C * ((momentIndex n:ℝ)^2 * ρ^(momentIndex n)) := by
  let q := cellSpin (V.act v) m
  let h := (Q.localTerm (Nat.le_of_succ_le hc)).bond
  have hh : hᴴ = h := (Q.localTerm _).bond_herm
  obtain ⟨U⟩ := UniformRing.exists_uniform (d^m) (K:=T*‖h‖) (by positivity)
  have hp := U.pos
  refine ⟨5*U.C*(‖q‖*64)^2,U.ρ,by positivity,U.rate,U.decay,?_⟩
  filter_upwards [momentIndex_top.eventually (eventually_gt_atTop 0)] with n hn t ht
  let k := momentIndex n
  let _ : NeZero k := ⟨hn.ne'⟩
  have hL : 4 ≤ k*32 := by change 0 < k at hn; omega
  have hs : (t • h)ᴴ = t • h := by rw [conjTranspose_smul,star_trivial,hh]
  have hk : ‖t • h‖ ≤ T*‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hx := U.open_compare hs hk q hL (momentIndex_bounds n).1 (momentIndex_bounds n).2
  have hs' : bondEnergy (openBond hs) (univ : Finset (Fin (edges n))) =
      t • chainH (Q.cellEnergy hc) n := scaled_chain hh t hs n
  simp only [hs',gibbs_scale] at hx
  have h₀ (x y : ℕ) : gibbs (chainH (Q.cellEnergy hc) n) t (segmentSpin q x y) = 0 := by
    rw [segmentSpin,gibbs_sum]
    exact sum_eq_zero fun i _ => Q.cell_zero_spin hc v t _ i
  have he : reindex (pack d m (k*32)) (pack d m (k*32)) (Q.flow (m*(k*32)) (0+t • c)) =
      hamiltonian hL (t • h) := by
    rw [zero_add,map_smul,show reindex (pack d m (k*32)) (pack d m (k*32))
      (t • Q.flow (m*(k*32)) c) = t • reindex (pack d m (k*32)) (pack d m (k*32))
      (Q.flow (m*(k*32)) c) by rfl,Q.flow_grouped (Nat.le_of_succ_le hc) hL]
    simp only [h,hamiltonian,link,← Complex.coe_smul,map_smul,Finset.smul_sum]
  change |fullMoment _ _ _ _ - Q.momentCurve v m 0 c k t| ≤ _
  rw [fullMoment,momentCurve, Q.ringMoment_explicit v _ (Nat.mul_assoc m k 32),
    Nat.mul_assoc m k 12,Nat.mul_assoc m k 16,Nat.mul_assoc m k 20,
    ← gibbs_change (pack d m (k*32)),he,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖_ - gibbs _ 1 (cellMap d m (k*32) _)‖ ≤ _
  rw [crossing_grouped]
  exact hx h₀

end Kpz.Yangian.RationalSquare
