import Kpz.ThermalCorrected.PairValue

/-!
# The pairs of one current with all measured cuts

For a current far from both ends of a chain, the errors of the pairs with
all measured cuts in a long window have a bounded sum. The bound does not
depend on the spin of the register.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow

namespace Renewal

variable {m : ℕ} {L : Law}

/-- The spin of the register is large compared with all fixed lengths. -/
structure Cluster.Rates.Scales (R : Cluster.Rates L m) (w e s : ℕ) : Prop where
  low : 4 ≤ s
  wide : w+e+m+2 ≤ s
  half : (s:ℝ)^40*(1/2)^s ≤ 1
  cut : (s:ℝ)^40*R.cutRate^(s-e) ≤ 1

lemma scales_eventually (R : Cluster.Rates L m) (w e : ℕ) :
    ∀ᶠ s : ℕ in Filter.atTop, R.Scales w e s := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 40 (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one 40 (cutRate_pos R).le
    (cutRate_lt R)).const_mul (R.cutRate^e)⁻¹
  rw [mul_zero] at h₂
  filter_upwards [Filter.eventually_ge_atTop (w+e+m+4),h₁.eventually (ge_mem_nhds one_pos),
    h₂.eventually (ge_mem_nhds one_pos)] with s hs h₃ h₄
  refine ⟨by omega,by omega,h₃,?_⟩
  have hp : R.cutRate^s = R.cutRate^e*R.cutRate^(s-e) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp] at h₄
  have h₅ := pow_pos (cutRate_pos R) e
  refine le_trans (le_of_eq ?_) h₄
  field_simp

namespace Cluster.Rates.Scales
variable {R : Cluster.Rates L m} {w e s i : ℕ} (h : R.Scales w e s)
include h

lemma pos : (0:ℝ) < s := by
  have := h.low
  exact_mod_cast (by omega : 0 < s)

lemma one_le : (1:ℝ) ≤ s := by
  have := h.low
  exact_mod_cast (by omega : 1 ≤ s)

lemma room {i : ℕ} (hi : s^4 ≤ i) : 2*s^2+m+2*s ≤ i := by
  have h₁ := h.low
  have h₂ := h.wide
  have h₃ : 16 ≤ s^2 := by nlinarith
  have h₄ : s^4 = s^2*s^2 := by ring
  nlinarith

lemma cut_small {k : ℕ} (hk : s ≤ k) : R.cutRate^(k-e) ≤ 1/(s:ℝ)^40 := by
  rw [le_div_iff₀ (pow_pos h.pos 40),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.cut
  exact pow_le_pow_of_le_one (cutRate_pos R).le (cutRate_lt R).le (by omega)

lemma exp_small {k : ℕ} (hk : s ≤ k) : Real.exp (-(R.c*k)) ≤ 1/(s:ℝ)^40 := by
  have h₁ := (cutRate_pos R).le
  refine (exp_decay R k).trans (le_trans ?_ (h.cut_small hk))
  rw [← pow_mul]
  exact pow_le_pow_of_le_one h₁ (cutRate_lt R).le (by omega)

lemma half_small {k : ℕ} (hk : s ≤ k) : ((1:ℝ)/2)^k ≤ 1/(s:ℝ)^40 := by
  rw [le_div_iff₀ (pow_pos h.pos 40),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.half
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

/-- Exponentially small terms remain small after a sum over the window. -/
lemma end_small {k i : ℕ} {F B : ℝ} (hk : s ≤ k) (hi : i ≤ 8*s^16) (hF₀ : 0 ≤ F)
    (hF : F ≤ B*s) :
    (1+F)*(((i+1:ℕ):ℝ)*Real.exp (-(R.c*k))) ≤ 9*(1+B)/(s:ℝ)^16 := by
  have h₁ := h.one_le
  have h₀ := h.pos
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (hF₀.trans hF) h₀
  have h₂ : 1+F ≤ (1+B)*s := by linarith
  have h₃ : ((i+1:ℕ):ℝ) ≤ 9*(s:ℝ)^16 := by
    have h₄ : (i:ℝ) ≤ 8*(s:ℝ)^16 := by exact_mod_cast hi
    have h₅ : (1:ℝ) ≤ (s:ℝ)^16 := one_le_pow₀ h₁
    push_cast
    linarith
  calc
    _ ≤ ((1+B)*s)*((9*(s:ℝ)^16)*(1/(s:ℝ)^40)) := mul_le_mul h₂
      (mul_le_mul h₃ (h.exp_small hk) (Real.exp_pos _).le (by positivity)) (by positivity)
      (by positivity)
    _ = 9*(1+B)*(1/(s:ℝ)^23) := by field_simp
    _ ≤ 9*(1+B)*(1/(s:ℝ)^16) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by norm_num))
    _ = _ := by ring

end Cluster.Rates.Scales

lemma Cluster.Rates.nearCost_nonneg (R : Cluster.Rates L m) {f σ : ℝ} (hf : 0 ≤ f) (hσ : 0 ≤ σ) :
    0 ≤ R.nearCost f σ := by
  have h₁ := R.excess_nonneg
  have h₂ := R.stringMass_nonneg
  have h₃ := R.coreMass_nonneg
  have h₄ := R.outerCost_nonneg
  have h₅ := R.tailMass_nonneg
  have h₆ := R.gapFactor_nonneg hf hσ
  have h₇ := add_nonneg L.cpos.le L.bound
  unfold Cluster.Rates.nearCost
  positivity

lemma Cluster.Rates.endCost_nonneg (R : Cluster.Rates L m) {f A : ℝ} (hf : 0 ≤ f) (hA : 0 ≤ A) :
    0 ≤ R.endCost f A := by
  have h₁ := R.excess_nonneg
  have h₂ := R.stringMass_nonneg
  have h₃ := R.coreMass_nonneg
  have h₄ := R.innerCost_nonneg
  have h₇ := add_nonneg L.cpos.le L.bound
  unfold Cluster.Rates.endCost
  positivity

lemma Cluster.Rates.afterCost_nonneg (R : Cluster.Rates L m) {e : ℕ} {f σ : ℝ} (hf : 0 ≤ f)
    (hσ : 0 ≤ σ) : 0 ≤ R.afterCost e f σ := by
  have h₁ := R.excess_nonneg
  have h₂ := R.cellMass_nonneg
  have h₄ := R.innerCost_nonneg
  have h₅ := R.tailMass_nonneg
  have h₆ := R.gapFactor_nonneg hf hσ
  have h₇ := add_nonneg L.cpos.le L.bound
  unfold Cluster.Rates.afterCost Cluster.Rates.gapCost
  positivity

/-- Sum of the errors over the cuts behind a current. -/
lemma near_sum (R : Cluster.Rates L m) (e N i a : ℕ) :
    ∑ y ∈ range N, (if i+e < a+y then
      (1+((a+y-i:ℕ):ℝ))*Real.exp (-(R.c*(a+y-e-i:ℕ))) else 0) ≤ (1+(e:ℝ))*R.tailMass := by
  classical
  rw [← sum_filter]
  have h₁ : ∀ y ∈ (range N).filter (fun y => i+e < a+y),
      (1+((a+y-i:ℕ):ℝ))*Real.exp (-(R.c*(a+y-e-i:ℕ))) ≤
        (1+(e:ℝ))*((1+((a+y-e-i:ℕ):ℝ))*Real.exp (-(R.c*(a+y-e-i:ℕ)))) := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    have h₂ : ((a+y-i:ℕ):ℝ) = e+((a+y-e-i:ℕ):ℝ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [h₂,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h₃ : (0:ℝ) ≤ (e:ℝ)*((a+y-e-i:ℕ):ℝ) := by positivity
    linarith
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₂ : Set.InjOn (fun y => a+y-e-i) ((range N).filter (fun y => i+e < a+y)) := by
    intro y hy z hz hh
    have h₃ := (mem_filter.mp hy).2
    have h₄ := (mem_filter.mp hz).2
    dsimp only at hh
    omega
  rw [← sum_image (g:=fun y => a+y-e-i)
    (f:=fun k : ℕ => (1+(k:ℝ))*Real.exp (-(R.c*k))) h₂]
  exact R.tail_summable.sum_le_tsum _ fun k _ =>
    mul_nonneg (by positivity) (Real.exp_pos _).le

/-- Sum of the errors over the cuts before a current. -/
lemma early_sum (R : Cluster.Rates L m) (e N i a : ℕ) :
    ∑ y ∈ range N, (if a+y ≤ i+e then Real.exp (-(R.c*(i-(a+y+e):ℕ))) else 0) ≤
      (2*(e:ℝ)+1)+R.tailMass := by
  classical
  rw [← sum_filter,← sum_filter_add_sum_filter_not _ (fun y => i < a+y+e)]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ 1 fun y _ => Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg R.tilt.le (Nat.cast_nonneg _)))).trans ?_
    rw [nsmul_eq_mul,mul_one]
    have hc : (((range N).filter (fun y => a+y ≤ i+e)).filter (fun y => i < a+y+e)).card ≤
        2*e+1 := by
      refine (card_le_card_of_injOn (t:=Ico (i+1) (i+1+(2*e+1))) (fun y => a+y+e) ?_ ?_).trans ?_
      · intro y hy
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
        have h₃ := (mem_filter.mp h₁).2
        exact mem_coe.mpr (mem_Ico.mpr (by dsimp only; omega))
      · intro y _ z _ hh
        dsimp only at hh
        omega
      · rw [Nat.card_Ico,Nat.add_sub_cancel_left]
    exact_mod_cast hc
  · have h₂ : Set.InjOn (fun y => i-(a+y+e))
        (((range N).filter (fun y => a+y ≤ i+e)).filter (fun y => ¬i < a+y+e)) := by
      intro y hy z hz hh
      have h₃ := (mem_filter.mp hy).2
      have h₄ := (mem_filter.mp hz).2
      dsimp only at hh
      omega
    refine le_trans (sum_le_sum fun y _ => ?_) (le_trans (le_of_eq (sum_image
      (g:=fun y => i-(a+y+e)) (f:=fun k : ℕ => (1+(k:ℝ))*Real.exp (-(R.c*k))) h₂).symm)
      (R.tail_summable.sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (Real.exp_pos _).le))
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Constant for the terms from the ends of a chain. -/
def Cluster.Rates.farCost (R : Cluster.Rates L m) (M p C : ℝ) : ℝ :=
  M*(R.endCost p ((L.c+L.K)*(6*(1+p)))*(9*(1+(1+p)))) + R.bulkCost (6*(1+p)) C*3

/-- Constant for the terms from the left end when the cut comes first. -/
def Cluster.Rates.firstCost (R : Cluster.Rates L m) (M p : ℝ) : ℝ :=
  M*((L.c+L.K)*R.innerCost*(9*(1+(1+p))))

/-- Constant for the pairs of one current with all measured cuts. -/
def Cluster.Rates.rowCost (R : Cluster.Rates L m) (e : ℕ) (M p σ C : ℝ) : ℝ :=
  M*R.nearCost p σ*((1+(e:ℝ))*R.tailMass) + M*R.afterCost e p σ*((2*(e:ℝ)+1)+R.tailMass) +
    (R.farCost M p C + R.firstCost M p)

end Renewal

namespace SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j a e s m w δ N : ℕ} [NeZero d] {J C g : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}
  {G : Joint (SymIdx 2 s) d n} {M : Obs d 2}

lemma sided_local (hi : i+2 ≤ n) (M : Obs d 2) (b : Bool) :
    Local2 i ‖M‖ (sided s (padL d 0 n i 2 M) b) := by
  have h : Local2 i ‖padL d 0 n i 2 M‖ (sided s (padL d 0 n i 2 M) b) := by
    cases b
    · exact Local2.left (pad_after M) (pad_before M)
    · exact Local2.right (pad_after M) (pad_before M)
  exact ⟨h.follows,h.passes,h.blind,norm_nonneg _,fun Z => (h.bound Z).trans
    (mul_le_mul_of_nonneg_right (Kpz.Experiment.norm_padL_le hi 0 M) (norm_nonneg _))⟩

lemma sided_centred (hi : i ≤ n)
    (h : ∀ z ≤ i, ntr (free η β Θ n z (n-z) * padL d 0 n i 2 M) = 0) (b : Bool) :
    Centred Θ i (sided s (padL d 0 n i 2 M) b) := by
  cases b
  · exact Centred.left hi (pad_after M) h
  · exact Centred.right hi (pad_after M) h

lemma mean_le {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖(x+y)/2‖ ≤ B := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  linarith [norm_add_le x y]

lemma bulkSum_near {D : ℤ} (hD : D ≤ e) : bulkSum Θ W S e m δ M D = 0 := by
  rw [bulkSum]
  refine (tsum_congr fun x => ?_).trans tsum_zero
  have h := Margin.right x
  rw [replyAt,ite_eq_right (by omega),mul_zero]

namespace Sweeps
variable (H : Sweeps W S e (J/s)) (hJ : 0 ≤ J) (hc : ∀ i, η.Conserves (S i))
  (R : Cluster.Rates (law η β Θ) m) (hR : R.Scales w e s) (hq : 2*(J/s) ≤ R.q)
  (he₀ : 0 < e) (hm : e ≤ m+1) (hG : Past (2*s) G) (hg : ‖G‖ ≤ g)
  (hGS : ∀ i, Commute G (totalSpin S n s 0 (2*s) i))
  (hi : s^4 ≤ i) (hn : n ≤ 8*s^16)
include H hJ hc hR hq he₀ hm hG hg hGS hi hn

theorem pair_far (hij : i+e < j) (hj : j+δ = n) (hδ : s ≤ δ) (hC₀ : 0 ≤ C)
    (hC : ∀ x : Margin m, ‖meanMark η β W e M x‖ ≤ Margin.envelope R x * C) :
    ‖meanPair Θ (W n) S e i j M G - endWeight η β Θ G n * bulkSum Θ W S e m s M ((j:ℤ)-i)‖ ≤
      g*(‖M‖*R.nearCost (probeCost J ‖S 2‖ e) ‖S 2‖)*
        ((1+((j-i:ℕ):ℝ))*Real.exp (-(R.c*(j-e-i:ℕ)))) +
      g*(R.farCost ‖M‖ (probeCost J ‖S 2‖ e) C/(s:ℝ)^16) := by
  obtain ⟨p,hp⟩ : ∃ p, p = probeCost J ‖S 2‖ e := ⟨_,rfl⟩
  have hp₀ : 0 ≤ p := hp ▸ probeCost_nonneg hJ (norm_nonneg _)
  have h₄ := hR.low
  have hw := hR.wide
  have hs : 0 < s := by omega
  have hs₀ := hR.pos
  have hs₁ := hR.one_le
  have hr := hR.room hi
  have hsq : 4*s ≤ s^2 := by nlinarith
  have hg₀ : 0 ≤ g := (norm_nonneg _).trans hg
  have hF := H.strip n
  have hF₁ := measured_axis' hF hs hJ (j:=j) (by omega) (by omega)
  have hF₂ := measured_small hF hs hJ (j:=j) (by omega) (by omega)
  have hF₃ := measured_norm hF hs hJ (j:=j) (by omega) (by omega)
  have hprobe := hF.measured_probe H.spin (j:=j) (by omega) (by omega)
  rw [← hp] at hF₁ hF₂ hF₃ ⊢
  have hT : 2*(J/s)*‖axis (Symmetric.spin s) (Cfg d n)‖ ≤ p := by
    calc
      _ ≤ 2*(J/s)*s := by gcongr; exact axis_norm hs
      _ = 2*J := by field_simp
      _ ≤ p := by
        rw [hp,probeCost]
        have : 0 ≤ 2*J*(2*J*(e*‖S 2‖)) + 2*J*(e*‖S 2‖) := by positivity
        linarith
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hA (a : ℕ) (ha : a ≤ n) : ‖answer η β Θ (W n) j (measuredAt (W n) S j e) a‖ ≤
      ((law η β Θ).c+(law η β Θ).K)*(6*(1+p)) := by
    refine (Strip.answer_bound hs ha).trans (mul_le_mul_of_nonneg_left ?_ hc₀)
    calc
      _ ≤ 6/s*((1+p)*s) := mul_le_mul_of_nonneg_left hF₃ (by positivity)
      _ = _ := by field_simp
  have h₁ (b : Bool) := hF.pair_expansion (Θ:=Θ) (G:=G) (o:=2*s) hc hs hprobe R
    (div_nonneg hJ hs₀.le) hq hm (by omega) (by omega) hG hGS (by omega) hij (by omega)
    (sided_local (s:=s) (by omega : i+2 ≤ n) M b) hA hT hF₂ hF₁
  have h₂ := H.main_value (Θ:=Θ) (M:=M) (K:=s^2) (δ₀:=s) hs hJ R hm (by omega) hδ (by omega) hj
    (by omega : 2*s ≤ i) hG hg (by positivity) (by omega) hC₀ hC
  rw [← hp] at h₂
  have h₃ := hR.end_small (k:=i-2*s) (i:=i) (F:=‖measuredAt (W n) S j e 2‖) (B:=1+p)
    (by omega) (by omega) (norm_nonneg _) hF₃
  have hN := R.nearCost_nonneg hp₀ (norm_nonneg (S 2))
  have hE : 0 ≤ R.endCost p (((law η β Θ).c+(law η β Θ).K)*(6*(1+p))) :=
    R.endCost_nonneg hp₀ (by positivity)
  obtain ⟨X,hX⟩ : ∃ X, X = (1+((j-i:ℕ):ℝ))*Real.exp (-(R.c*(j-e-i:ℕ))) := ⟨_,rfl⟩
  have hX₀ : 0 ≤ X := by rw [hX]; positivity
  have h₅ (b : Bool) : ‖pairing Θ (W n) j (measuredAt (W n) S j e) G
        (sided s (padL d 0 n i 2 M) b) - pairMain Θ (W n) i j e (2*s) m (measuredAt (W n) S j e) G
          (sided s (padL d 0 n i 2 M) b)‖ ≤
      g*(‖M‖*R.nearCost p ‖S 2‖)*X + g*(‖M‖*(R.endCost p
        (((law η β Θ).c+(law η β Θ).K)*(6*(1+p)))*(9*(1+(1+p))/(s:ℝ)^16))) := by
    refine (h₁ b).trans ?_
    rw [← hX]
    calc
      _ ≤ g*‖M‖*(R.nearCost p ‖S 2‖*X + R.endCost p
          (((law η β Θ).c+(law η β Θ).K)*(6*(1+p)))*(9*(1+(1+p))/(s:ℝ)^16)) := by gcongr
      _ = _ := by ring
  have h₆ : R.cutRate^(s^2) + R.cutRate^(s-e) + 1/((s^2:ℕ):ℝ)^8 ≤ 3/(s:ℝ)^16 := by
    have h₇ := hR.cut_small (k:=s^2+e) (by nlinarith)
    have h₈ := hR.cut_small (k:=s) le_rfl
    rw [Nat.add_sub_cancel] at h₇
    have h₉ : 1/(s:ℝ)^40 ≤ 1/(s:ℝ)^16 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hs₁ (by norm_num))
    have h₁₀ : 1/((s^2:ℕ):ℝ)^8 = 1/(s:ℝ)^16 := by push_cast; ring
    rw [h₁₀]
    have : 3/(s:ℝ)^16 = 3*(1/(s:ℝ)^16) := by ring
    linarith
  have hB : 0 ≤ R.bulkCost (6*(1+p)) C := by
    have h := cutCost_ge R
    have h' : 0 ≤ R.cutCost := hc₀.trans h
    have h₀ := Margin.bound_nonneg R 0
    have h₈ := Margin.bound_nonneg R 8
    unfold Cluster.Rates.bulkCost
    positivity
  have h₇ : meanPair Θ (W n) S e i j M G - endWeight η β Θ G n *
      bulkSum Θ W S e m s M ((j:ℤ)-i) =
      ((pairing Θ (W n) j (measuredAt (W n) S j e) G (sided s (padL d 0 n i 2 M) false) -
        pairMain Θ (W n) i j e (2*s) m (measuredAt (W n) S j e) G
          (sided s (padL d 0 n i 2 M) false)) +
      (pairing Θ (W n) j (measuredAt (W n) S j e) G (sided s (padL d 0 n i 2 M) true) -
        pairMain Θ (W n) i j e (2*s) m (measuredAt (W n) S j e) G
          (sided s (padL d 0 n i 2 M) true)))/2 +
      ((pairMain Θ (W n) i j e (2*s) m (measuredAt (W n) S j e) G
          (sided s (padL d 0 n i 2 M) false) +
        pairMain Θ (W n) i j e (2*s) m (measuredAt (W n) S j e) G
          (sided s (padL d 0 n i 2 M) true))/2 -
        endWeight η β Θ G n * bulkSum Θ W S e m s M ((j:ℤ)-i)) := by
    rw [meanPair]
    ring
  rw [h₇,← hX]
  refine (norm_add_le _ _).trans ((add_le_add (mean_le (h₅ false) (h₅ true))
    (h₂.trans (mul_le_mul_of_nonneg_left h₆ (by positivity)))).trans (le_of_eq ?_))
  unfold Cluster.Rates.farCost
  ring

theorem pair_near (hij : j ≤ i+e) (hoj : s^4 ≤ j) (hj : j+δ = n) (hδ : s ≤ δ) (hi' : i+2 ≤ n)
    (hJ₀ : ∀ z ≤ i, ntr (free η β Θ n z (n-z) * padL d 0 n i 2 M) = 0) :
    ‖meanPair Θ (W n) S e i j M G‖ ≤
      g*(‖M‖*R.afterCost e (probeCost J ‖S 2‖ e) ‖S 2‖)*Real.exp (-(R.c*(i-(j+e):ℕ))) +
      g*(R.firstCost ‖M‖ (probeCost J ‖S 2‖ e)/(s:ℝ)^16) := by
  obtain ⟨p,hp⟩ : ∃ p, p = probeCost J ‖S 2‖ e := ⟨_,rfl⟩
  have hp₀ : 0 ≤ p := hp ▸ probeCost_nonneg hJ (norm_nonneg _)
  have h₄ := hR.low
  have hw := hR.wide
  have hs : 0 < s := by omega
  have hs₀ := hR.pos
  have hr := hR.room hi
  have hr' := hR.room hoj
  have h₂ : 4*s ≤ s^2 := by nlinarith
  have hg₀ : 0 ≤ g := (norm_nonneg _).trans hg
  have hF := H.strip n
  have hF₁ := measured_axis' hF hs hJ (j:=j) (by omega) (by omega)
  have hF₂ := measured_small hF hs hJ (j:=j) (by omega) (by omega)
  have hF₃ := measured_norm hF hs hJ (j:=j) (by omega) (by omega)
  have hprobe := hF.measured_probe H.spin (j:=j) (by omega) (by omega)
  have hpast : Past (j+e) (measuredAt (W n) S j e 2) :=
    hF.measured_misses (by omega) (fun _ h => .inr h) 2
  rw [← hp] at hF₁ hF₂ hF₃ ⊢
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hI := R.innerCost_nonneg
  have h₃ := hR.end_small (k:=j-e-2*s) (i:=j) (F:=‖measuredAt (W n) S j e 2‖) (B:=1+p)
    (by omega) (by omega) (norm_nonneg _) hF₃
  have h₅ : ‖measuredAt (W n) S j e 2‖*((j:ℝ)*Real.exp (-(R.c*(j-e-2*s:ℕ)))) ≤
      9*(1+(1+p))/(s:ℝ)^16 := by
    refine le_trans ?_ h₃
    refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (by positivity) (by positivity)
    exact_mod_cast Nat.le_succ j
  have hA : 0 ≤ R.afterCost e p ‖S 2‖ := R.afterCost_nonneg hp₀ (norm_nonneg _)
  have h₁ (b : Bool) : ‖pairing Θ (W n) j (measuredAt (W n) S j e) G
      (sided s (padL d 0 n i 2 M) b)‖ ≤
      g*(‖M‖*R.afterCost e p ‖S 2‖)*Real.exp (-(R.c*(i-(j+e):ℕ))) +
        g*(R.firstCost ‖M‖ p/(s:ℝ)^16) := by
    have h := hF.pair_after (Θ:=Θ) (G:=G) (o:=2*s) hc hprobe hpast R (div_nonneg hJ hs₀.le) hq hm he₀
      (by omega) hG hGS (by omega) hij (by omega) (by omega)
      (sided_local (s:=s) hi' M b) (sided_centred (by omega) hJ₀ b) hF₂ hF₁
    refine h.trans ?_
    calc
      _ ≤ g*‖M‖*(R.afterCost e p ‖S 2‖*Real.exp (-(R.c*(i-(j+e):ℕ))) +
          ((law η β Θ).c+(law η β Θ).K)*R.innerCost*(9*(1+(1+p))/(s:ℝ)^16)) := by gcongr
      _ = _ := by unfold Cluster.Rates.firstCost; ring
  exact mean_le (h₁ false) (h₁ true)

/-- The errors for one current have a bounded sum over the measured cuts. -/
theorem pair_row (ha : s^4 ≤ a) (hN : a+N+s ≤ n) (hN' : N ≤ s^16) (hi' : i+2 ≤ n) (hC₀ : 0 ≤ C)
    (hC : ∀ x : Margin m, ‖meanMark η β W e M x‖ ≤ Margin.envelope R x * C)
    (hJ₀ : ∀ z ≤ i, ntr (free η β Θ n z (n-z) * padL d 0 n i 2 M) = 0) :
    ∑ y ∈ range N, ‖meanPair Θ (W n) S e i (a+y) M G -
        endWeight η β Θ G n * bulkSum Θ W S e m s M (((a+y:ℕ):ℤ)-i)‖ ≤
      g*R.rowCost e ‖M‖ (probeCost J ‖S 2‖ e) ‖S 2‖ C := by
  obtain ⟨p,hp⟩ : ∃ p, p = probeCost J ‖S 2‖ e := ⟨_,rfl⟩
  have hp₀ : 0 ≤ p := hp ▸ probeCost_nonneg hJ (norm_nonneg _)
  have hs₀ := hR.pos
  have hg₀ : 0 ≤ g := (norm_nonneg _).trans hg
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hI := R.innerCost_nonneg
  have hF : 0 ≤ R.farCost ‖M‖ p C := by
    have h := cutCost_ge R
    have h' : 0 ≤ R.cutCost := hc₀.trans h
    have h₀ := Margin.bound_nonneg R 0
    have h₈ := Margin.bound_nonneg R 8
    have hE : 0 ≤ R.endCost p (((law η β Θ).c+(law η β Θ).K)*(6*(1+p))) :=
      R.endCost_nonneg hp₀ (by positivity)
    unfold Cluster.Rates.farCost Cluster.Rates.bulkCost
    positivity
  have hF' : 0 ≤ R.firstCost ‖M‖ p := by unfold Cluster.Rates.firstCost; positivity
  have hA : 0 ≤ R.afterCost e p ‖S 2‖ := R.afterCost_nonneg hp₀ (norm_nonneg _)
  have hB : 0 ≤ R.nearCost p ‖S 2‖ := R.nearCost_nonneg hp₀ (norm_nonneg _)
  have ht (y : ℕ) (hy : y ∈ range N) : ‖meanPair Θ (W n) S e i (a+y) M G -
        endWeight η β Θ G n * bulkSum Θ W S e m s M (((a+y:ℕ):ℤ)-i)‖ ≤
      g*(‖M‖*R.nearCost p ‖S 2‖)*(if i+e < a+y then
        (1+((a+y-i:ℕ):ℝ))*Real.exp (-(R.c*(a+y-e-i:ℕ))) else 0) +
      g*(‖M‖*R.afterCost e p ‖S 2‖)*(if a+y ≤ i+e then
        Real.exp (-(R.c*(i-(a+y+e):ℕ))) else 0) +
      g*((R.farCost ‖M‖ p C+R.firstCost ‖M‖ p)/(s:ℝ)^16) := by
    have hy' := mem_range.mp hy
    by_cases h : i+e < a+y
    · have h₁ := H.pair_far (Θ:=Θ) (M:=M) (j:=a+y) (δ:=n-(a+y)) hJ hc R hR hq he₀ hm hG hg hGS hi hn h
        (by omega) (by omega) hC₀ hC
      rw [← hp] at h₁
      rw [ite_eq_left h,ite_eq_right (by omega),mul_zero,add_zero]
      refine h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hg₀))
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hF') (by positivity)
    · have h₁ := H.pair_near (Θ:=Θ) (M:=M) (j:=a+y) (δ:=n-(a+y)) hJ hc R hR hq he₀ hm hG hg hGS hi hn
        (by omega) (by omega) (by omega) (by omega) hi' hJ₀
      rw [← hp] at h₁
      rw [ite_eq_right h,ite_eq_left (by omega : a+y ≤ i+e),mul_zero,zero_add,
        bulkSum_near (by omega),mul_zero,sub_zero]
      refine h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hg₀))
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hF) (by positivity)
  have hN₀ : (N:ℝ) ≤ (s:ℝ)^16 := by exact_mod_cast hN'
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul,← hp]
  have h₁ := mul_le_mul_of_nonneg_left (near_sum R e N i a)
    (show 0 ≤ g*(‖M‖*R.nearCost p ‖S 2‖) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (early_sum R e N i a)
    (show 0 ≤ g*(‖M‖*R.afterCost e p ‖S 2‖) by positivity)
  have h₃ : (N:ℝ)*(g*((R.farCost ‖M‖ p C+R.firstCost ‖M‖ p)/(s:ℝ)^16)) ≤
      g*(R.farCost ‖M‖ p C+R.firstCost ‖M‖ p) := by
    calc
      _ ≤ (s:ℝ)^16*(g*((R.farCost ‖M‖ p C+R.firstCost ‖M‖ p)/(s:ℝ)^16)) :=
        mul_le_mul_of_nonneg_right hN₀ (by positivity)
      _ = _ := by field_simp
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans (le_of_eq ?_)
  unfold Cluster.Rates.rowCost
  ring

end Sweeps

end SpinMoment

end Kpz.ThermalTransport.FiniteRow
