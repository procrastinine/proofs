import Kpz.ThermalCorrected.ReplySum
import Kpz.ThermalCorrected.Components

/-!
# Thermal pairs in a chain with an end interaction

The thermal state of a chain with an interaction at its left end is the
free state multiplied by an operator near that end. The pairs of a current
with the transported spins, and the pairs of transported spins, are
estimated in this state.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j a e s m w N : ℕ} [NeZero d] {J C g T κ γ : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}
  {H₀ G : Joint (SymIdx 2 s) d n} {t : ℂ} {M : Obs d 2}

/-- The symmetrized average of a product. -/
def symMean (H₀ : Joint (SymIdx 2 s) d n) (β : ℝ) (A B : Joint (SymIdx 2 s) d n) : ℂ :=
  (gibbs H₀ β (A*B) + gibbs H₀ β (B*A))/2

lemma symMean_comm (A B : Joint (SymIdx 2 s) d n) : symMean H₀ β A B = symMean H₀ β B A := by
  rw [symMean,symMean,add_comm]

/-- A thermal state that is close to the free state with a factor near the
left end. -/
structure EndState (S : Cartesian (One d)) (Θ : Scale (Block.Z η β)) (H₀ G : Joint (SymIdx 2 s) d n)
    (t : ℂ) (κ T g : ℝ) : Prop where
  average : ∀ A, ‖gibbs H₀ β A - ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*A))/t‖ ≤ κ*‖A‖
  unit : gibbs H₀ β 1 = 1
  bound : ∀ A, ‖gibbs H₀ β A‖ ≤ ‖A‖
  past : Past (2*s) G
  norm : ‖G‖ ≤ g
  spin : ∀ i, Commute G (totalSpin S n s 0 (2*s) i)
  lower : ‖t‖⁻¹ ≤ T
  positive : 0 ≤ κ
  small : (s:ℝ)^20*κ ≤ 1

namespace EndState
variable (E : EndState S Θ H₀ G t κ T g)
include E

lemma cost_nonneg : 0 ≤ T := (inv_nonneg.mpr (norm_nonneg _)).trans E.lower

lemma factor_nonneg : 0 ≤ g := (norm_nonneg _).trans E.norm

lemma weight_unit : ‖endWeight η β Θ G n/t - 1‖ ≤ κ := by
  have h := E.average 1
  rw [Matrix.mul_one,E.unit] at h
  rw [norm_sub_rev]
  exact h.trans (mul_le_of_le_one_right E.positive norm_one.le)

lemma mean_bound (A B : Joint (SymIdx 2 s) d n) : ‖symMean H₀ β A B‖ ≤ ‖A‖*‖B‖ :=
  mean_le ((E.bound _).trans (norm_mul_le _ _))
    ((E.bound _).trans ((norm_mul_le _ _).trans_eq (mul_comm _ _)))

/-- The symmetrized average in terms of the free state. -/
lemma mean_close (A B : Joint (SymIdx 2 s) d n) :
    ‖symMean H₀ β A B - (ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(A*B))) +
      ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(B*A))))/2/t‖ ≤ κ*(‖A‖*‖B‖) := by
  have h₁ := (E.average (A*B)).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) E.positive)
  have h₂ := (E.average (B*A)).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans_eq (mul_comm _ _)) E.positive)
  have h := mean_le h₁ h₂
  refine le_trans (le_of_eq (congrArg _ ?_)) h
  rw [symMean]
  ring

end EndState

/-- Bound for the sum over all marked groups. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.bulkSize {L : Law}
    (R : Cluster.Rates L m) (p C : ℝ) : ℝ := (L.c+L.K)*(6*(1+p))*(Margin.bound R 0*C)

namespace Sweeps
variable (H : Sweeps W S e (J/s)) (hJ : 0 ≤ J) (hc : ∀ i, η.Conserves (S i))
  (R : Cluster.Rates (law η β Θ) m) (hR : R.Scales w e s) (hq : 2*(J/s) ≤ R.q)
  (he₀ : 0 < e) (hm : e ≤ m+1) (E : EndState S Θ H₀ G t κ T g)
  (hi : s^4 ≤ i) (hn : n ≤ 8*s^16)

include H hJ hR in
lemma bulkSum_bound (hC : ∀ x : Margin m, ‖meanMark η β W e M x‖ ≤ Margin.envelope R x * C)
    (D : ℤ) : ‖bulkSum Θ W S e m s M D‖ ≤ R.bulkSize (probeCost J ‖S 2‖ e) C := by
  have h₄ := hR.low
  have hw := hR.wide
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hp := probeCost_nonneg (e:=e) hJ (norm_nonneg (S 2))
  have hv := (law η β Θ).survival_nonneg m
  obtain ⟨h₁,h₂⟩ := Margin.controlled R hC 0
  have ht (x : Margin m) : ‖(((law η β Θ).survival m*Margin.mass (law η β Θ) x : ℝ) : ℂ) *
      meanMark η β W e M x * replyAt Θ W S e s (D+Margin.site x-Margin.size x)‖ ≤
      ((law η β Θ).c+(law η β Θ).K)*(6*(1+probeCost J ‖S 2‖ e)) *
        (Margin.mass (law η β Θ) x*‖meanMark η β W e M x‖*(Margin.size x:ℝ)^0) := by
    have hM := Margin.positive (law η β Θ) x
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hv hM),pow_zero,
      mul_one,mul_comm (((law η β Θ).c+_)*_)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hM (survival_le _ m))
      (norm_nonneg _)) (H.replyAt_bound (by omega) hJ (by omega) _) (norm_nonneg _) (by positivity)
  have hs := (h₁.mul_left (((law η β Θ).c+(law η β Θ).K)*(6*(1+probeCost J ‖S 2‖ e))))
  have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) ht
  refine (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum ht hs).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

include H hJ hc hR hq he₀ hm E hi hn

/-- The pairs of one current with the transported spins at all cuts. -/
theorem current_row (ha : s^4 ≤ a) (hN : a+N+s ≤ n) (hN' : N ≤ s^16) (hi' : i+2 ≤ n) (hC₀ : 0 ≤ C)
    (hC : ∀ x : Margin m, ‖meanMark η β W e M x‖ ≤ Margin.envelope R x * C)
    (hJ₀ : ∀ z ≤ i, ntr (Renewal.free η β Θ n z (n-z) * padL d 0 n i 2 M) = 0) :
    ∑ y ∈ range N, ‖symMean H₀ β (siteHom _ _ (padL d 0 n i 2 M))
        (seen (W n) (a+y) (measuredAt (W n) S (a+y) e) 0 2) -
          bulkSum Θ W S e m s M (((a+y:ℕ):ℤ)-i)‖ ≤
      T*(g*R.rowCost e ‖M‖ (probeCost J ‖S 2‖ e) ‖S 2‖ C) +
        (‖M‖*(1+probeCost J ‖S 2‖ e) + R.bulkSize (probeCost J ‖S 2‖ e) C) := by
  have hrow := H.pair_row (Θ:=Θ) hJ hc R hR hq he₀ hm E.past E.norm E.spin hi hn ha hN hN' hi' hC₀ hC hJ₀
  have hB := fun D : ℤ => H.bulkSum_bound (Θ:=Θ) hJ R hR hC D
  obtain ⟨p,hp⟩ : ∃ p, p = probeCost J ‖S 2‖ e := ⟨_,rfl⟩
  have hp₀ : 0 ≤ p := hp ▸ probeCost_nonneg hJ (norm_nonneg _)
  rw [← hp] at hrow hB ⊢
  have h₄ := hR.low
  have hw := hR.wide
  have hs₁ := hR.one_le
  have hs₀ := hR.pos
  have hκ := E.positive
  have hB₀ : 0 ≤ R.bulkSize p C := (norm_nonneg _).trans (hB 0)
  have hsq : s^4 = s^2*s^2 := by ring
  have hsq' : 16 ≤ s^2 := by nlinarith
  have ht (y : ℕ) (hy : y ∈ range N) : ‖symMean H₀ β (siteHom _ _ (padL d 0 n i 2 M))
        (seen (W n) (a+y) (measuredAt (W n) S (a+y) e) 0 2) -
          bulkSum Θ W S e m s M (((a+y:ℕ):ℤ)-i)‖ ≤
      T*‖meanPair Θ (W n) S e i (a+y) M G -
        endWeight η β Θ G n * bulkSum Θ W S e m s M (((a+y:ℕ):ℤ)-i)‖ +
      κ*(‖M‖*((1+p)*s) + R.bulkSize p C) := by
    have hy' := mem_range.mp hy
    have h₁ := E.mean_close (siteHom _ _ (padL d 0 n i 2 M))
      (seen (W n) (a+y) (measuredAt (W n) S (a+y) e) 0 2)
    have h₂ : ‖siteHom (SymIdx 2 s) (Cfg d n) (padL d 0 n i 2 M)‖ ≤ ‖M‖ :=
      (norm_siteHom _ _).trans (Kpz.Experiment.norm_padL_le hi' 0 M)
    have h₃ : ‖seen (W n) (a+y) (measuredAt (W n) S (a+y) e) 0 2‖ ≤ (1+p)*s := by
      rw [Strip.seen_norm,hp]
      exact measured_norm (H.strip n) (by omega) hJ (by nlinarith) (by omega)
    change ‖_ - meanPair Θ (W n) S e i (a+y) M G/t‖ ≤ _ at h₁
    obtain ⟨b,hb⟩ : ∃ b, b = bulkSum Θ W S e m s M (((a+y:ℕ):ℤ)-i) := ⟨_,rfl⟩
    have hb' : ‖b‖ ≤ R.bulkSize p C := hb ▸ hB _
    rw [← hb]
    have h₅ : meanPair Θ (W n) S e i (a+y) M G/t - b =
        (meanPair Θ (W n) S e i (a+y) M G - endWeight η β Θ G n*b)*t⁻¹ +
          (endWeight η β Θ G n/t - 1)*b := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
    refine (norm_sub_le_norm_sub_add_norm_sub _ (meanPair Θ (W n) S e i (a+y) M G/t) _).trans ?_
    rw [h₅]
    have h₆ : ‖(meanPair Θ (W n) S e i (a+y) M G - endWeight η β Θ G n*b)*t⁻¹‖ ≤
        T*‖meanPair Θ (W n) S e i (a+y) M G - endWeight η β Θ G n*b‖ := by
      rw [norm_mul,norm_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right E.lower (norm_nonneg _)
    have h₇ : ‖(endWeight η β Θ G n/t - 1)*b‖ ≤ κ*R.bulkSize p C := by
      rw [norm_mul]
      exact mul_le_mul E.weight_unit hb' (norm_nonneg _) hκ
    have h₈ : κ*(‖siteHom (SymIdx 2 s) (Cfg d n) (padL d 0 n i 2 M)‖ *
        ‖seen (W n) (a+y) (measuredAt (W n) S (a+y) e) 0 2‖) ≤ κ*(‖M‖*((1+p)*s)) := by gcongr
    refine (add_le_add (h₁.trans h₈) ((norm_add_le _ _).trans (add_le_add h₆ h₇))).trans
      (le_of_eq (by ring))
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hrow E.cost_nonneg) ?_
  have hN₀ : (N:ℝ) ≤ (s:ℝ)^16 := by exact_mod_cast hN'
  have h₁ : (N:ℝ)*κ*s ≤ 1 := by
    calc
      _ ≤ (s:ℝ)^16*κ*s := by gcongr
      _ = (s:ℝ)^17*κ := by ring
      _ ≤ (s:ℝ)^20*κ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs₁ (by norm_num)) hκ
      _ ≤ 1 := E.small
  have h₂ : (N:ℝ)*κ ≤ 1 := (le_mul_of_one_le_right (by positivity) hs₁).trans h₁
  calc
    _ = ((N:ℝ)*κ*s)*(‖M‖*(1+p)) + ((N:ℝ)*κ)*R.bulkSize p C := by ring
    _ ≤ 1*(‖M‖*(1+p)) + 1*R.bulkSize p C := by gcongr
    _ = _ := by ring

omit he₀ hi hn in
/-- The pairs of one transported spin with the spins at all later cuts. -/
theorem later_spins (hi : 2*s ≤ i) {u : Finset ℕ} (hu : ∀ j ∈ u, i+2*e < j ∧ j+s ≤ n)
    (hu' : u.card*κ*(s:ℝ)^2 ≤ 1) (hγ : 0 < γ) (hf : Summable fun c => ‖flow Θ W e m c‖)
    (hf' : ∑' c, ‖flow Θ W e m c‖ ≤ 1-γ) :
    ∑ j ∈ u, ‖symMean H₀ β (seen (W n) i (measuredAt (W n) S i e) 0 2)
        (seen (W n) j (measuredAt (W n) S j e) 0 2)‖ ≤
      T*(g*((1+probeCost J ‖S 2‖ e)*s)*((law η β Θ).c+(law η β Θ).K)*
        R.laterCost ((1+probeCost J ‖S 2‖ e)*s) (probeCost J ‖S 2‖ e*R.excess*R.stringMass)
          (γ⁻¹*R.driveMass e (probeCost J ‖S 2‖ e) ‖S 2‖) ((1+probeCost J ‖S 2‖ e)*s)) +
        (1+probeCost J ‖S 2‖ e)^2 := by
  have hp₀ : 0 ≤ probeCost J ‖S 2‖ e := probeCost_nonneg hJ (norm_nonneg _)
  have h₄ := hR.low
  have hw := hR.wide
  have hs₁ := hR.one_le
  have hs₀ := hR.pos
  have hs : 0 < s := by omega
  have hκ := E.positive
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  obtain ⟨hd₀,-,-⟩ := driveAt_sum (e:=e) R hp₀ (norm_nonneg (S 2))
  obtain ⟨D,hD⟩ : ∃ D : ℕ → Joint (SymIdx 2 s) d n,
      D = fun j => seen (W n) j (measuredAt (W n) S j e) 0 2 := ⟨_,rfl⟩
  have hDn (j : ℕ) (hj : e ≤ j) (hj' : j+e ≤ n) : ‖D j‖ ≤ (1+probeCost J ‖S 2‖ e)*s := by
    rw [hD]
    change ‖seen (W n) j (measuredAt (W n) S j e) 0 2‖ ≤ _
    rw [Strip.seen_norm]
    exact measured_norm (H.strip n) hs hJ hj hj'
  by_cases hin : i+e ≤ n
  swap
  · have hue : u = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by have := hu j hj; omega
    rw [hue,sum_empty]
    have hlc : 0 ≤ R.laterCost ((1+probeCost J ‖S 2‖ e)*s)
        (probeCost J ‖S 2‖ e*R.excess*R.stringMass)
        (γ⁻¹*R.driveMass e (probeCost J ‖S 2‖ e) ‖S 2‖) ((1+probeCost J ‖S 2‖ e)*s) := by
      have h₁ := R.excess_nonneg
      have h₂ := R.stringMass_nonneg
      have h₃ := R.tailMass_nonneg
      have h₅ := R.cellMass_nonneg
      have h₆ := driveMass_nonneg R e hp₀ (norm_nonneg (S 2))
      unfold Cluster.Rates.laterCost
      positivity
    have h₁ := E.cost_nonneg
    have h₂ := E.factor_nonneg
    positivity
  have hpast : Past (i+e) (D i) := by
    rw [hD]
    exact (H.strip n).seen_past ((H.strip n).measured_misses (by omega) (fun _ h => .inr h) 2)
  have hGi : Past (i+e) G := E.past.mono fun _ h => by omega
  have hrow (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n))
      (hΦ' : ∀ Z, ‖Φ Z‖ ≤ (1+probeCost J ‖S 2‖ e)*s*‖Z‖)
      (hΦ : ∀ a, i+e ≤ a → Passes a Φ) :
      ∑ j ∈ u, ‖pairing Θ (W n) j (measuredAt (W n) S j e) G Φ‖ ≤
        g*((1+probeCost J ‖S 2‖ e)*s)*((law η β Θ).c+(law η β Θ).K)*
        R.laterCost ((1+probeCost J ‖S 2‖ e)*s) (probeCost J ‖S 2‖ e*R.excess*R.stringMass)
          (γ⁻¹*R.driveMass e (probeCost J ‖S 2‖ e) ‖S 2‖) ((1+probeCost J ‖S 2‖ e)*s) := by
    have hax : ‖axis (Symmetric.spin s) (Cfg d n)‖ ≤ (1+probeCost J ‖S 2‖ e)*s :=
      (axis_norm hs).trans (le_mul_of_one_le_left hs₀.le (le_add_of_nonneg_right hp₀))
    have k₁ (j : ℕ) (hj : j ∈ u) : Probe S j e (measuredAt (W n) S j e) := by
      have hj' := hu j hj
      exact (H.strip n).measured_probe H.spin (by omega) (by omega)
    have k₂ (j : ℕ) (hj : j ∈ u) : i+e+e < j ∧ j ≤ n := by
      have hj' := hu j hj
      omega
    have k₃ (j : ℕ) (hj : j ∈ u) (a : ℕ) (ha : a+e ≤ j) :
        ‖answer η β Θ (W n) j (measuredAt (W n) S j e) a‖ ≤
          majorant (driveAt R e (probeCost J ‖S 2‖ e) ‖S 2‖) (flow Θ W e m)
            Cluster.size (Cluster.upTo m) e (j-a) := by
      have hj' := hu j hj
      rw [H.answer_reply (δ:=n-j) (by omega) ha (by omega)]
      exact H.reply_major hs hJ hc R hq hm (by omega) (by omega)
    have k₄ (j : ℕ) (hj : j ∈ u) :
        ‖measuredAt (W n) S j e 2‖ ≤ (1+probeCost J ‖S 2‖ e)*s := by
      have hj' := hu j hj
      exact measured_norm (H.strip n) hs hJ (by omega) (by omega)
    have k₅ (j : ℕ) (hj : j ∈ u) :
        2*(J/s)*‖measuredAt (W n) S j e 2‖ ≤ probeCost J ‖S 2‖ e := by
      have hj' := hu j hj
      exact measured_small (H.strip n) hs hJ (by omega) (by omega)
    have k₆ : ∀ k, 0 ≤ majorant (driveAt R e (probeCost J ‖S 2‖ e) ‖S 2‖) (flow Θ W e m)
        Cluster.size (Cluster.upTo m) e k := majorant_nonneg hd₀
    have k₇ := major_sum (S:=S) (e:=e) R hJ hγ hf hf'
    have k₈ : 0 ≤ (1+probeCost J ‖S 2‖ e)*(s:ℝ) := by positivity
    have h := later_row (Θ:=Θ) (V:=W n) (i:=i+e) (H.strip n) hc hs k₁ R
      (div_nonneg hJ hs₀.le) hq hm k₆ k₇ (by omega) k₂ k₃ k₈ hΦ' hGi hΦ hax k₄ hp₀ k₅
    refine h.trans ?_
    have hlc : 0 ≤ R.laterCost ((1+probeCost J ‖S 2‖ e)*s)
        (probeCost J ‖S 2‖ e*R.excess*R.stringMass)
        (γ⁻¹*R.driveMass e (probeCost J ‖S 2‖ e) ‖S 2‖) ((1+probeCost J ‖S 2‖ e)*s) := by
      have h₁ := R.excess_nonneg
      have h₂ := R.stringMass_nonneg
      have h₃ := R.tailMass_nonneg
      have h₅ := R.cellMass_nonneg
      have h₆ := driveMass_nonneg R e hp₀ (norm_nonneg (S 2))
      unfold Cluster.Rates.laterCost
      positivity
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right E.norm (by positivity)) hc₀) hlc
  have hDi := hDn i (by omega) hin
  have hl := hrow (AddMonoidHom.mulLeft (D i))
    (fun Z => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hDi (norm_nonneg _)))
    (fun a ha => Passes.left (hpast.mono fun _ h => by omega))
  have hr := hrow (AddMonoidHom.mulRight (D i))
    (fun Z => (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hDi (norm_nonneg _)).trans_eq
      (mul_comm _ _)))
    (fun a ha => Passes.right (hpast.mono fun _ h => by omega))
  obtain ⟨Y,hY⟩ : ∃ Y, Y = g*((1+probeCost J ‖S 2‖ e)*s)*((law η β Θ).c+(law η β Θ).K)*
        R.laterCost ((1+probeCost J ‖S 2‖ e)*s) (probeCost J ‖S 2‖ e*R.excess*R.stringMass)
          (γ⁻¹*R.driveMass e (probeCost J ‖S 2‖ e) ‖S 2‖) ((1+probeCost J ‖S 2‖ e)*s) := ⟨_,rfl⟩
  rw [← hY] at hl hr ⊢
  have ht (j : ℕ) (hj : j ∈ u) : ‖symMean H₀ β (D i) (D j)‖ ≤
      T/2*(‖pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulLeft (D i))‖ +
        ‖pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulRight (D i))‖) +
      κ*((1+probeCost J ‖S 2‖ e)*s*((1+probeCost J ‖S 2‖ e)*s)) := by
    have hj' := hu j hj
    have h₁ := E.mean_close (D i) (D j)
    have h₂ := norm_le_norm_sub_add (symMean H₀ β (D i) (D j))
      ((ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(D i*D j))) +
        ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(D j*D i))))/2/t)
    have h₃ : ‖(ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(D i*D j))) +
        ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(D j*D i))))/2/t‖ ≤
        T/2*(‖pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulLeft (D i))‖ +
          ‖pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulRight (D i))‖) := by
      rw [norm_div,norm_div,Complex.norm_ofNat,div_eq_mul_inv _ ‖t‖,mul_comm _ ‖t‖⁻¹]
      have e₁ : ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(D i*D j))) =
          pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulLeft (D i)) := by
        rw [hD]; rfl
      have e₂ : ntr (siteHom _ _ (Renewal.free η β Θ n 0 n) * (G*(D j*D i))) =
          pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulRight (D i)) := by
        rw [hD]; rfl
      rw [e₁,e₂]
      have h := norm_add_le
        (pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulLeft (D i)))
        (pairing Θ (W n) j (measuredAt (W n) S j e) G (AddMonoidHom.mulRight (D i)))
      refine (mul_le_mul E.lower (div_le_div_of_nonneg_right h (by norm_num)) (by positivity)
        E.cost_nonneg).trans (le_of_eq (by ring))
    refine h₂.trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul hDi
      (hDn j (by omega) (by omega)) (norm_nonneg _) (by positivity)) hκ)) h₃).trans_eq
        (add_comm _ _))
  have hlhs : ∑ j ∈ u, ‖symMean H₀ β (seen (W n) i (measuredAt (W n) S i e) 0 2)
        (seen (W n) j (measuredAt (W n) S j e) 0 2)‖ = ∑ j ∈ u, ‖symMean H₀ β (D i) (D j)‖ := by
    rw [hD]
  rw [hlhs]
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ T/2*(Y+Y) := mul_le_mul_of_nonneg_left (add_le_add hl hr)
        (div_nonneg E.cost_nonneg (by norm_num))
      _ = _ := by ring
  · calc
      _ = (u.card*κ*(s:ℝ)^2)*(1+probeCost J ‖S 2‖ e)^2 := by ring
      _ ≤ 1*(1+probeCost J ‖S 2‖ e)^2 := mul_le_mul_of_nonneg_right hu' (by positivity)
      _ = _ := one_mul _

end Sweeps

end Kpz.ThermalTransport.FiniteRow.SpinMoment
