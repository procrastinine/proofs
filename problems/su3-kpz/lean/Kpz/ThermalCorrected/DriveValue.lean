import Kpz.ThermalCorrected.ResponseSeries
import Kpz.ThermalCorrected.CutLimit
import Kpz.ThermalCorrected.StripExcess

/-!
# Source of the response

The source of the renewal equation at distance D is, up to terms of the
order of the inverse register spin, the probability that a cell is longer
than D. Its sum over all distances is therefore the mean length of a cell.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m : ℕ} {L : Law}

namespace Cell

/-- Probability of a cell with more than E sites. -/
def after (L : Law) (m E : ℕ) : ℝ := 1 - ∑ x ∈ upTo m E, prob L x

lemma after_sum (L : Law) (m E : ℕ) :
    HasSum (fun x : Cell m => if E < size x then prob L x else 0) (after L m E) := by
  have h : HasSum (fun x : Cell m => if size x ≤ E then prob L x else 0)
      (∑ x ∈ upTo m E, prob L x) := by
    have h : HasSum (fun x : Cell m => if size x ≤ E then prob L x else 0)
        (∑ x ∈ upTo m E, if size x ≤ E then prob L x else 0) :=
      hasSum_sum_of_ne_finset_zero fun x hx => ite_eq_right fun h => hx (mem_upTo.mpr h)
    rwa [sum_congr rfl fun x hx => ite_eq_left (mem_upTo.mp hx)] at h
  refine ((normalized L m).sub h).congr_fun fun x => ?_
  by_cases hx : size x ≤ E
  · rw [ite_eq_left hx,ite_eq_right (not_lt.mpr hx),sub_self]
  · rw [ite_eq_right hx,ite_eq_left (not_le.mp hx),sub_zero]

lemma after_nonneg (L : Law) (m E : ℕ) : 0 ≤ after L m E :=
  (after_sum L m E).nonneg fun x => by
    split
    · exact (positive L x).le
    · exact le_rfl

/-- The lengths beyond all distances add up to the mean length. -/
theorem after_total (L : Law) (m : ℕ) : HasSum (after L m) (intensity L m)⁻¹ := by
  let f : Cell m × ℕ → ℝ := fun p => if p.2 < size p.1 then prob L p.1 else 0
  have hf : ∀ p, 0 ≤ f p := fun p => by
    unfold f
    split
    · exact (positive L p.1).le
    · exact le_rfl
  have hr (x : Cell m) : HasSum (fun E => f (x,E)) (prob L x * size x) := by
    have h : HasSum (fun E => f (x,E)) (∑ E ∈ range (size x), f (x,E)) :=
      hasSum_sum_of_ne_finset_zero fun E hE => ite_eq_right fun h => hE (mem_range.mpr h)
    rwa [sum_congr rfl fun E hE => show f (x,E) = prob L x from ite_eq_left (mem_range.mp hE),
      sum_const,card_range,nsmul_eq_mul,mul_comm] at h
  have hs : Summable f := (summable_prod_of_nonneg hf).mpr
    ⟨fun x => (hr x).summable,(mean L m).summable.congr fun x => (hr x).tsum_eq.symm⟩
  have ht : HasSum f (intensity L m)⁻¹ :=
    hs.hasSum_iff.mpr ((hs.hasSum.prod_fiberwise hr).unique (mean L m))
  exact ((Equiv.prodComm ℕ (Cell m)).hasSum_iff.mpr ht).prod_fiberwise fun E => after_sum L m E

end Cell

section Decay
variable (R : Cluster.Rates L m)

lemma exp_decay (k : ℕ) : Real.exp (-(R.c*k)) ≤ (R.cutRate^2)^k := by
  rw [show -(R.c*k) = k*(-R.c) by ring,Real.exp_nat_mul,cutRate_sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _

lemma law_decay (k : ℕ) : L.ρ^k ≤ (R.cutRate^2)^k := by
  rw [cutRate_sq]
  exact pow_le_pow_left₀ L.rate.le (le_max_left _ _) _

lemma cell_decay {s : Finset (Cell m)} {N : ℕ} (hs : ∀ x ∈ s, Cell.size x ≤ N) :
    ∑ x ∈ s, Cell.prob L x * (R.cutRate^2)^(N-Cell.size x) ≤ R.cellMass*(R.cutRate^2)^N := by
  have hq : 0 < R.cutRate^2 := pow_pos (cutRate_pos R) 2
  have h : ∀ x ∈ s, Cell.prob L x * (R.cutRate^2)^(N-Cell.size x) ≤
      (Cell.prob L x * Real.exp (R.c*Cell.size x)) * (R.cutRate^2)^N := by
    intro x hx
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hs x hx)
    rw [hk,Nat.add_sub_cancel_left,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Cell.positive L x).le
    have h₁ : 1 ≤ Real.exp (R.c*Cell.size x) * (R.cutRate^2)^Cell.size x := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_decay R _) (Real.exp_pos _).le)
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [pow_add,← mul_assoc]
    exact le_mul_of_one_le_left (pow_nonneg hq.le _) h₁
  refine (sum_le_sum h).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (R.cell_exp.sum_le_tsum s fun x _ =>
    mul_nonneg (Cell.positive L x).le (Real.exp_pos _).le) (pow_nonneg hq.le _)

lemma after_decay (E : ℕ) : Cell.after L m E ≤ R.cellMass*(R.cutRate^2)^E := by
  refine le_trans (hasSum_le_of_sum_le (Cell.after_sum L m E) fun s => ?_)
    (mul_le_mul_of_nonneg_left (exp_decay R E) R.cellMass_nonneg)
  rw [← sum_filter]
  exact R.long_mass _ fun x hx => (mem_filter.mp hx).2.le

end Decay

end Kpz.ThermalTransport.FiniteRow.Renewal

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n e s m D E δ : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}

/-- Mass of the configurations whose first cell is longer than E. -/
def beyondMass (L : Law) (m n E : ℕ) : ℝ :=
  L.u n - ∑ x ∈ Cell.upTo m E, Cell.prob L x * L.u (n-Cell.size x)

lemma beyond_mass (hE : E ≤ n) :
    ntr (beyond η β Θ m n 0 n E) = (beyondMass (law η β Θ) m n E : ℂ) := by
  have h := free_expose (η:=η) (β:=β) (T:=Θ) m (a:=0) (k:=n) (n:=n) (e:=E) (by omega) hE
  have h₁ := (free_weighted (n:=n) (a:=0) (k:=n) η β Θ (by omega)).mass
  have h₂ : ntr (∑ x ∈ Cell.upTo m E, Cell.prob (law η β Θ) x •
      (cellAt η β n 0 x * free η β Θ n (0+Cell.size x) (n-Cell.size x))) =
      ((∑ x ∈ Cell.upTo m E, Cell.prob (law η β Θ) x * (law η β Θ).u (n-Cell.size x) : ℝ) : ℂ) := by
    rw [ntr_sum]
    push_cast
    refine sum_congr rfl fun x hx => ?_
    have hx' := Cell.mem_upTo.mp hx
    have h := ((cellAt_weighted (n:=n) (a:=0) (x:=x) η β (by omega)).mul
      (free_weighted (n:=n) (a:=0+Cell.size x) (k:=n-Cell.size x) η β Θ (by omega))
        (Nat.le_add_right ..) (by omega)).mass
    rw [← Complex.coe_smul,ntr_smul,h,one_mul]
  rw [h,ntr_add,h₂] at h₁
  rw [beyondMass,Complex.ofReal_sub,← h₁,add_sub_cancel_left]

lemma beyondMass_limit {L : Law} (R : Cluster.Rates L m) (hn : n = E+δ) :
    |beyondMass L m n E - L.c*Cell.after L m E| ≤
      L.K*(1+R.cellMass)*(R.cutRate^2)^δ*(R.cutRate^2)^E := by
  have hq : 0 < R.cutRate^2 := pow_pos (cutRate_pos R) 2
  have hu (k : ℕ) : |L.u k - L.c| ≤ L.K*(R.cutRate^2)^k :=
    (L.error k).trans (mul_le_mul_of_nonneg_left (law_decay R k) L.bound)
  have he : beyondMass L m n E - L.c*Cell.after L m E =
      (L.u n-L.c) - ∑ x ∈ Cell.upTo m E, Cell.prob L x * (L.u (n-Cell.size x)-L.c) := by
    simp only [beyondMass,Cell.after,mul_sub,sum_sub_distrib,← Finset.sum_mul]
    ring
  rw [he]
  have h₁ : |∑ x ∈ Cell.upTo m E, Cell.prob L x * (L.u (n-Cell.size x)-L.c)| ≤
      L.K*(R.cutRate^2)^δ*(R.cellMass*(R.cutRate^2)^E) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => ?_).trans
      (((Finset.mul_sum _ _ _).symm).trans_le (mul_le_mul_of_nonneg_left
        (cell_decay R fun x hx => Cell.mem_upTo.mp hx)
        (mul_nonneg L.bound (pow_nonneg hq.le δ)))))
    have hx' := Cell.mem_upTo.mp hx
    rw [abs_mul,abs_of_pos (Cell.positive L x)]
    refine (mul_le_mul_of_nonneg_left (hu _) (Cell.positive L x).le).trans_eq ?_
    rw [show n-Cell.size x = δ+(E-Cell.size x) by omega,pow_add]
    ring
  refine (abs_sub _ _).trans ((add_le_add (hu n) h₁).trans_eq ?_)
  rw [hn,pow_add]
  ring

/-- Constant in the estimate of the source. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.driveCost
    {L : Law} (R : Cluster.Rates L m) (f σ : ℝ) : ℝ :=
  6*(R.cellMass*(f*R.excess*R.stringMass) + R.excess*(f+2*σ))

lemma _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.driveCost_nonneg
    {L : Law} (R : Cluster.Rates L m) {f σ : ℝ} (hf : 0 ≤ f) (hσ : 0 ≤ σ) :
    0 ≤ R.driveCost f σ := by
  have := R.cellMass_nonneg
  have := R.excess_nonneg
  have := R.stringMass_nonneg
  unfold Cluster.Rates.driveCost
  positivity

theorem Sweeps.drive_mass (H : Sweeps W S e ε) (hs : 0 < s) (R : Cluster.Rates (law η β Θ) m)
    (hq : 2*ε ≤ R.q) (hm : e ≤ m+1) (he : e ≤ δ) (hD : e ≤ D) {f : ℝ}
    (hf : 2*ε*‖measuredAt (W (D+δ)) S D e 2‖ ≤ f)
    (hFT : ‖measuredAt (W (D+δ)) S D e 2 - axis (Symmetric.spin s) _‖ ≤ f) :
    ‖drive Θ W S e m δ D - (beyondMass (law η β Θ) m (D+δ) (D-e) : ℂ)‖ ≤
      R.driveCost f ‖S 2‖/s*((1+(D:ℝ))*(R.cutRate^2)^(D-e)) := by
  obtain ⟨n,hn⟩ : ∃ n, n = D+δ := ⟨_,rfl⟩
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  have hE := R.excess_nonneg
  have hM := R.stringMass_nonneg
  have hZ := R.cellMass_nonneg
  have hf₀ : 0 ≤ f := (norm_nonneg _).trans hFT
  have hκ : 0 < R.cutRate^2 := pow_pos (cutRate_pos R) 2
  have hr := reading_norm hs
  rw [drive]
  rw [← hn] at hf hFT ⊢
  obtain ⟨F,hF⟩ : ∃ F, F = measuredAt (W n) S D e := ⟨_,rfl⟩
  rw [← hF] at hf hFT ⊢
  have H' := H.strip n
  -- the strings behind the first cell
  have h₁ : ‖∑ x ∈ Cell.upTo m (D-e-0), Cell.prob (law η β Θ) x •
      openRight Θ (W n) D e m F (cellAt η β n 0 x)
        (readout s d n * turn (row (W n) 0 (0+Cell.size x))⁻¹) (0+Cell.size x)‖ ≤
      6/s*(R.cellMass*(f*R.excess*R.stringMass))*(R.cutRate^2)^(D-e) := by
    have hx : ∀ x ∈ Cell.upTo m (D-e-0), ‖Cell.prob (law η β Θ) x •
        openRight Θ (W n) D e m F (cellAt η β n 0 x)
          (readout s d n * turn (row (W n) 0 (0+Cell.size x))⁻¹) (0+Cell.size x)‖ ≤
        6/s*(f*R.excess*R.stringMass)*
          (Cell.prob (law η β Θ) x*(R.cutRate^2)^(D-e-Cell.size x)) := by
      intro x hx
      have hx' := Cell.mem_upTo.mp hx
      have hl := Cell.lower x
      have h := H'.open_right (Θ:=Θ) (F:=F) (j:=D) (z:=0+Cell.size x) (v:=6/s) R H.small hq hm
        (by omega) (by omega) (by omega)
        (cellAt_weighted (n:=n) (a:=0) (x:=x) η β (by omega)) (by positivity)
        (Λ:=readout s d n * turn (row (W n) 0 (0+Cell.size x))⁻¹) (fun Z => by
          rw [after_apply,readout_apply]
          refine (norm_mul_le _ _).trans ?_
          rw [turn_norm]
          exact mul_le_mul_of_nonneg_right ((Pair.norm_aux _).trans hr) (norm_nonneg _))
      rw [norm_smul,Real.norm_of_nonneg (Cell.positive _ x).le]
      have h' := exp_decay R (D-e-(0+Cell.size x))
      rw [Nat.zero_add] at h' h
      rw [Nat.zero_add]
      calc
        _ ≤ Cell.prob (law η β Θ) x * (1*(6/s)*f*R.excess*R.stringMass*
            (R.cutRate^2)^(D-e-Cell.size x)) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (Cell.positive _ x).le
          gcongr
        _ = _ := by ring
    refine (norm_sum_le_of_le _ hx).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (cell_decay R (N:=D-e) fun x hx => by
      have := Cell.mem_upTo.mp hx; omega) (by positivity)).trans_eq (by ring)
  -- a long first cell
  obtain ⟨w,hw,hB⟩ := beyond_weighted (n:=n) (a:=0) (k:=n) (e:=D-e) η β Θ R (by omega) (by omega)
  rw [Nat.zero_add] at hB
  have h₂ : ‖ntr (siteHom _ _ (beyond η β Θ m n 0 (n-0) (D-e-0)) *
        (auxHom _ _ (reading s) * seen (W n) D F 0 2)) -
        (beyondMass (law η β Θ) m n (D-e) : ℂ)‖ ≤
      R.excess*(R.cutRate^2)^(D-e)*(6/s*(f+2*(D*‖S 2‖))) := by
    have hz : ntr (siteHom _ _ (beyond η β Θ m n 0 n (D-e)) *
        (auxHom _ _ (reading s) * axis (Symmetric.spin s) (Cfg d n))) =
        (beyondMass (law η β Θ) m n (D-e) : ℂ) := by
      rw [← beyond_mass (η:=η) (β:=β) (Θ:=Θ) (by omega),← scalar_reading]
      refine scalar_eq hs ?_
      rw [axis_eq,contract_aux]
    rw [Nat.sub_zero,Nat.sub_zero,← hz,← ntr_sub,← Matrix.mul_sub,← Matrix.mul_sub]
    refine (hB.joint _).trans (mul_le_mul (hw.trans (mul_le_mul_of_nonneg_left
      (exp_decay R _) hE)) ((norm_mul_le _ _).trans (mul_le_mul
        ((Pair.norm_aux _).trans hr) ?_ (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity))
    have h := H'.seen_close (F:=F) (a:=0) (j:=D) (Nat.zero_le _) (by omega)
    rw [Nat.sub_zero] at h
    exact h.trans (add_le_add_left hFT _)
  rw [source,add_sub_assoc]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hσ := norm_nonneg (S 2)
  have hD₀ : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have hp := pow_nonneg hκ.le (D-e)
  calc
    _ = 6/s*(R.cutRate^2)^(D-e)*(R.cellMass*(f*R.excess*R.stringMass) +
        R.excess*(f+2*(D*‖S 2‖))) := by ring
    _ ≤ 6/s*(R.cutRate^2)^(D-e)*((R.cellMass*(f*R.excess*R.stringMass) +
        R.excess*(f+2*‖S 2‖))*(1+D)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a₁ : 0 ≤ R.cellMass*(f*R.excess*R.stringMass)*D := by positivity
      have a₂ : 0 ≤ R.excess*(f*D+2*‖S 2‖) := by positivity
      nlinarith
    _ = _ := by
      unfold Cluster.Rates.driveCost
      ring

end Kpz.ThermalTransport.FiniteRow.SpinMoment
