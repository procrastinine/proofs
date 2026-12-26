import Kpz.ThermalCorrected.CoreOverlap
import Kpz.ThermalCorrected.CorrectedLine

/-!
# Overlaps of the spin current

The overlap of the spin current with the total spin vanishes. Its overlap
with the corrected charge is the measured overlap that appears in the
transport bounds.
-/

noncomputable section

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window Kpz.ThermalState.Block Renewal
open Matrix Finset Filter
open scoped Kronecker Matrix.Norms.L2Operator Topology ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i m r : ℕ} [NeZero d] {S : Cartesian (One d)}
  {η : Bond d} {β κ : ℝ} {Θ : Scale (Z η β)} {M : Obs d 2}
  {γ : Type} [Fintype γ] [DecidableEq γ]

lemma sym_state (P : Obs d n) (J X : Obs d n) (hP : P = free η β Θ n 0 n) :
    symTest P J X = ((law η β Θ).u n : ℂ) *
      ((gibbs (η.HZ 0 n) β (J*X) + gibbs (η.HZ 0 n) β (X*J))/2) := by
  have hN := normalizer_pos (η.HZ_conjTranspose 0 n) β
  have h (A : Obs d n) : ntr (free η β Θ n 0 n * A) =
      ((law η β Θ).u n : ℂ) * gibbs (η.HZ 0 n) β A := by
    rw [free_state,← Complex.coe_smul,Matrix.smul_mul,ntr_smul,
      ← normalizer_gibbs (η.HZ_conjTranspose 0 n) β A,← mul_assoc,← Complex.ofReal_mul,mul_assoc,
      inv_mul_cancel₀ hN.ne',mul_one]
  rw [hP,symTest_eq,h,h]
  ring

/-- The spin current on one bond is the flow out of the sites before it. -/
lemma current_bond {q : One d} (hc : η.Conserves q) (i : Fin n) :
    Kpz.ThermalState.current (η.HZ 0 (n+1)) (Kpz.Yangian.left i.succ q) =
      padL d 0 (n+1) i.val 2 (η.jcur2 q) := by
  have h := left_derivative hc (density_eq η q) i
  rw [leftWave_eq] at h
  rw [Kpz.ThermalState.current,h,neg_neg,place_apply,density_eq]

lemma cut_succ (hm : 1 ≤ m) : centralCut m = (⟨m,by omega⟩ : Fin (2*m)).succ := by
  apply Fin.ext
  change min (m+1) (2*m) = m+1
  omega

section Spin

lemma whole_spin (n : ℕ) (a : Fin 3) : spinOn S n 0 n a = sumSpin (S a) n := by
  have h := spinOn_pad (S:=S) (n:=n) (a:=0) (k:=n) (by omega) a
  rw [Nat.zero_add] at h
  rw [h]
  exact padL_self _ _ _

lemma spin_extensive (Y : Pattern S γ) (hc : ∀ i, η.Conserves (S i)) (M : Obs d 2) :
    Extensive η β Θ m M (fun n => spinOn S n 0 n 2) ‖S 2‖ where
  framed hn := framed_spin hn hc Y
  size n hn := by
    refine (spinOn_norm 2).trans ?_
    rw [Nat.sub_zero,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

end Spin

/-- The two equilibrium measurements needed by the series for a row.
The matrix M can be a physical current even when a separate operator
specifies the Gibbs weight, as in a product state with a fixed field. -/
def pairValue (η : Bond d) (β : ℝ) (M : Obs d 2) (X : ∀ n, Obs d n) (i : ℕ) :=
  gibbs (η.HZ 0 (2*i+1)) β (padL d 0 (2*i+1) i 2 M * X (2*i+1))

theorem weighted_total {X : ∀ n, Obs d n} {B L : ℝ}
    (he : Extensive η β Θ m M X B) (R : Cluster.Rates (law η β Θ) m)
    (hx : ∀ n, (X n)ᴴ = X n) (hm : Mᴴ = M)
    (hl : Tendsto (pairValue η β M X) atTop (𝓝 (L:ℂ))) :
    HasSum (fun x : Core m => (Core.mass (law η β Θ) x : ℂ) *
      coreTest η β M x (X (Core.size x)))
      ((L/Cell.intensity (law η β Θ) m : ℝ) : ℂ) := by
  have hc₀ := (law η β Θ).cpos
  have h := he.total R (Λ:=((law η β Θ).c : ℂ) * L) ?_
  · convert h using 1
    push_cast
    rw [mul_comm ((Cell.intensity _ _ : ℝ) : ℂ),mul_div_mul_left _ _
      (Complex.ofReal_ne_zero.mpr hc₀.ne')]
  · have hu : Tendsto (fun i : ℕ => ((law η β Θ).u (2*i+1) : ℂ)) atTop
        (𝓝 ((law η β Θ).c : ℂ)) := by
      have hz : Tendsto (fun j : ℕ => (law η β Θ).K*(law η β Θ).ρ^j) atTop
          (𝓝 ((law η β Θ).K*0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (law η β Θ).rate.le (law η β Θ).small).const_mul _
      rw [mul_zero] at hz
      have hj : Tendsto (law η β Θ).u atTop (𝓝 (law η β Θ).c) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (law η β Θ).error hz
      exact (Complex.continuous_ofReal.tendsto _).comp
        (hj.comp (tendsto_atTop_mono (f:=id) (fun i => by dsimp only [id]; omega) tendsto_id))
    have hs := (Complex.continuous_conj.tendsto _).comp hl
    rw [Complex.conj_ofReal] at hs
    have ht := hu.mul ((hl.add hs).div_const 2)
    rw [add_self_div_two] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    rw [sym_state _ _ _ rfl]
    refine congrArg (_ * ·) (congrArg (·/2) ?_)
    rw [Function.comp_apply,pairValue,gibbs_star _ _ _ (η.HZ_conjTranspose 0 _),conjTranspose_mul,
      hx,← padL_conjTranspose (by omega),hm]

section Charge
variable (Y : Pattern S γ)

/-- The corrected charge of a chain of given length. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Pattern.charge (n : ℕ) : Obs d n :=
  (Y.family n).corrected (Y.inside n) 0 n 2

/-- Constant for the size of the corrected charge. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Pattern.chargeCost : ℝ :=
  2*‖S‖^2 + 2*(Fintype.card γ:ℝ)*∑ c, ‖Y.term c 2‖

lemma charge_star (n : ℕ) : (Y.charge n)ᴴ = Y.charge n := by
  have hs := (Y.family_star n).spin
  rw [Pattern.charge,Family.corrected,Family.Z,Pi.add_apply,conjTranspose_add,pairs,
    Finset.sum_apply,Finset.sum_apply,conjTranspose_sum,conjTranspose_sum]
  refine congrArg₂ (·+·) (sum_congr rfl fun y _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [Finset.sum_apply,conjTranspose_sum]
    refine sum_congr rfl fun x hx => ?_
    have hc (a b : Fin 3) : (Y.family n).S x a * (Y.family n).S y b =
        (Y.family n).S y b * (Y.family n).S x a :=
      sub_eq_zero.mp ((Y.family n).separate x y (mem_Ico.mp hx).2 a b)
    change ((Y.family n).S x 0 * (Y.family n).S y 1 -
      (Y.family n).S x 1 * (Y.family n).S y 0)ᴴ =
      (Y.family n).S x 0 * (Y.family n).S y 1 - (Y.family n).S x 1 * (Y.family n).S y 0
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hs,hs,hs,hs,hc 0 1,hc 1 0]
  · rw [one_smul]
    exact (Y.family_star n).term i 2

lemma charge_size (n : ℕ) (hn : 1 ≤ n) : ‖Y.charge n‖ ≤ Y.chargeCost*(n:ℝ)^2 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs (x : ℕ) : ‖Pattern.spinAt S n x‖ ≤ ‖S‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => by
      rw [Pattern.spinAt]
      split
      · exact (Kpz.Experiment.norm_loc_op_le _ _).trans (norm_le_pi_norm S a)
      · rw [norm_zero]
        exact norm_nonneg _
  have hp (y : ℕ) (hy : y ∈ Ico 0 n) :
      ‖(∑ x ∈ Ico 0 y, cross (Pattern.spinAt S n x) (Pattern.spinAt S n y)) 2‖ ≤
        (n:ℝ)*(2*‖S‖^2) := by
    rw [Finset.sum_apply]
    refine (norm_sum_le_of_le _ (n:=fun _ => 2*‖S‖^2) fun x _ => ?_).trans ?_
    · refine (Rotation.cross_norm _ _ 2).trans ?_
      rw [pow_two,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hs x) (by norm_num)) (hs y) (norm_nonneg _)
        (by positivity)
    · rw [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hy).2.le) (by positivity)
  have ht (i : γ × ℕ) : ‖Y.place n i 2‖ ≤ ∑ c, ‖Y.term c 2‖ := by
    rw [Pattern.place]
    split
    · next h =>
      exact (Kpz.Experiment.norm_padL_le h 0 _).trans
        (single_le_sum (f:=fun c => ‖Y.term c 2‖) (fun _ _ => norm_nonneg _) (mem_univ _))
    · rw [norm_zero]
      exact sum_nonneg fun _ _ => norm_nonneg _
  have hc : (((Y.family n).active (Y.inside n) 0 n).card:ℝ) ≤ (Fintype.card γ:ℝ)*(2*n) := by
    have h : ((Y.family n).active (Y.inside n) 0 n).card ≤ Fintype.card γ*(n+1) := by
      refine (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq ?_)
      rw [card_product,card_range,card_univ]
    have h' : (((Y.family n).active (Y.inside n) 0 n).card:ℝ) ≤ (Fintype.card γ:ℝ)*(n+1) := by
      exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hT : 0 ≤ ∑ c, ‖Y.term c 2‖ := sum_nonneg fun _ _ => norm_nonneg _
  rw [Pattern.charge,Family.corrected,Family.Z,Pi.add_apply,pairs,Finset.sum_apply,
    Finset.sum_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ hp)
    (norm_sum_le_of_le _ (n:=fun _ => ∑ c, ‖Y.term c 2‖) fun i _ => ?_)).trans ?_)
  · rw [one_smul]
    exact ht i
  · rw [sum_const,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,nsmul_eq_mul,
      Pattern.chargeCost]
    calc
      _ ≤ (n:ℝ)*((n:ℝ)*(2*‖S‖^2)) + (Fintype.card γ:ℝ)*(2*n)*∑ c, ‖Y.term c 2‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hT)
      _ ≤ (n:ℝ)*((n:ℝ)*(2*‖S‖^2)) + (Fintype.card γ:ℝ)*(2*(n*n))*∑ c, ‖Y.term c 2‖ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hT)
        nlinarith
      _ = _ := by ring

lemma charge_extensive (hc : ∀ i, η.Conserves (S i)) (hw : ∀ c, Y.width c ≤ r)
    (hr : r ≤ m+1) (M : Obs d 2) :
    Extensive η β Θ m M Y.charge Y.chargeCost where
  framed hn := framed_charge hn hc Y hw hr
  size := charge_size Y


/-- A Hermitian bond observable with known overlaps against the total
spin and the charge of the pattern. -/
structure MarkLimits (Y : Pattern S γ) (η : Bond d) (β : ℝ) (M : Obs d 2) (L : ℝ) : Prop where
  herm : Mᴴ = M
  spin : Tendsto (pairValue η β M (fun n => spinOn S n 0 n 2)) atTop (𝓝 0)
  charge : Tendsto (pairValue η β M Y.charge) atTop (𝓝 (L:ℂ))

lemma current_pairValue (hc : η.Conserves (S 2)) (hi : 1 ≤ i) (X : ∀ n, Obs d n) :
    pairValue η β (η.jcur2 (S 2)) X i = Kpz.ThermalState.overlap (η.HZ 0 (2*i+1))
      (Kpz.Yangian.left (centralCut i) (S 2)) (X (2*i+1)) β := by
  rw [Kpz.ThermalState.overlap,cut_succ hi,current_bond hc]
  rfl

lemma current_mark (hc : η.Conserves (S 2)) {L : ℝ}
    (hl : Tendsto (fun i => Kpz.ThermalState.overlap (η.HZ 0 (2*i+1))
      (Kpz.Yangian.left (centralCut i) (S 2)) (Y.charge (2*i+1)) β) atTop (𝓝 (L:ℂ))) :
    MarkLimits Y η β (η.jcur2 (S 2)) L where
  herm := η.jcur2_conjTranspose (Y.real 2)
  spin := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have ht := η.HZ_comm_total hc 0 (2*i+1)
    rw [current_pairValue hc hi,Kpz.ThermalState.overlap,whole_spin,current_moment (Commute.refl _)]
    rw [spinDeriv,sumSpin,ht.eq,sub_self,smul_zero,Matrix.mul_zero,gibbs_zero_matrix]
  charge := by
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact (current_pairValue hc hi _).symm

theorem spin_total (hc : ∀ i, η.Conserves (S i)) (R : Cluster.Rates (law η β Θ) m)
    {L : ℝ} (hl : MarkLimits Y η β M L) :
    HasSum (fun x : Core m => (Core.mass (law η β Θ) x : ℂ) *
      coreTest η β M x (spinOn S (Core.size x) 0 (Core.size x) 2)) 0 := by
  have hs (n : ℕ) : (spinOn S n 0 n 2)ᴴ = spinOn S n 0 n 2 := by
    rw [whole_spin,sumSpin,conjTranspose_sum]
    exact sum_congr rfl fun _ _ => by rw [conjTranspose_loc,Y.real]
  have h := weighted_total (L:=0) (spin_extensive Y hc M) R hs hl.herm
    (by rw [Complex.ofReal_zero]; exact hl.spin)
  rwa [zero_div,Complex.ofReal_zero] at h

theorem charge_total (hc : ∀ i, η.Conserves (S i)) (hw : ∀ c, Y.width c ≤ r) (hr : r ≤ m+1)
    (R : Cluster.Rates (law η β Θ) m) {L : ℝ} (hl : MarkLimits Y η β M L) :
    HasSum (fun x : Core m => (Core.mass (law η β Θ) x : ℂ) *
      coreTest η β M x (Y.charge (Core.size x)))
      ((L/Cell.intensity (law η β Θ) m : ℝ) : ℂ) :=
  weighted_total (charge_extensive Y hc hw hr M) R (charge_star Y) hl.herm hl.charge

end Charge

end Kpz.ThermalTransport.FiniteRow.SpinMoment
