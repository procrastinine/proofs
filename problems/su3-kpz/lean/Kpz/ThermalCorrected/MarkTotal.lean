import Kpz.ThermalCorrected.RowState
import Kpz.ThermalCorrected.CurrentOverlap
import Kpz.ThermalCorrected.MarkedBound
import Kpz.ThermalCorrected.CorrectedLine

/-!
# The total amplitude of the current

The amplitudes of all marked groups add up to the measured overlap of the
corrected charge, with the errors allowed in the stationary response. The
amplitudes and their delays are summable uniformly in the size of the
register.
-/

noncomputable section

open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block FiniteRow.Renewal
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m r s w p L : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {β u a b τ : ℝ}
  {Θ : Scale (Block.Z η β)} {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ}

variable {M : Obs d 2}

lemma core_test (k : Core m) (Y : ∀ n, Obs d n) :
    Margin.test η β M (Margin.alone k) (Margin.size (Margin.alone k)-1+1)
      (Y (Margin.size (Margin.alone k)-1+1)) = coreTest η β M k (Y (Core.size k)) := by
  have hn : Margin.size (Margin.alone k)-1+1 = Core.size k :=
    (Nat.sub_add_cancel ((Nat.le_add_left 1 m).trans (Margin.lower _))).trans (alone_size k)
  have hh (N : ℕ) (hN : N = Core.size k) :
      Margin.test η β M (Margin.alone k) N (Y N) = coreTest η β M k (Y (Core.size k)) := by
    subst hN
    rw [Margin.test,coreTest,alone_site,← string_margin (alone_size k)]
    congr 2
  exact hh _ hn


/-- The leading terms of the marked groups with their exact sums. -/
theorem core_terms (P : Pattern S γ) (hc : ∀ i, η.Conserves (S i)) (hw : ∀ c, P.width c ≤ r)
    (hr : r ≤ m+1) (R : Cluster.Rates (law η β Θ) m) {l : ℝ}
    (hl : MarkLimits P η β M l) :
    HasSum (fun k : Core m => (Core.mass (law η β Θ) k:ℂ) *
      Margin.spinTerm η β M (P.family (Margin.size (Margin.alone k)-1+1))
        (Margin.alone k)) 0 ∧
    HasSum (fun k : Core m => (Core.mass (law η β Θ) k:ℂ) *
      Margin.chargeTerm η β M (P.family (Margin.size (Margin.alone k)-1+1))
        (P.inside (Margin.size (Margin.alone k)-1+1)) (Margin.alone k))
      ((l/Cell.intensity (law η β Θ) m : ℝ) : ℂ) := by
  constructor
  · refine (spin_total P hc R hl).congr_fun fun k => congrArg (_ * ·) ?_
    refine Eq.trans ?_ (core_test (η:=η) (β:=β) (M:=M) k fun n => spinOn S n 0 n 2)
    rw [Margin.spinTerm]
    congr 1
    change Q (Pattern.spinAt S _) 0 _ 2 = _
    rw [Pattern.sum_spin]
  · refine (charge_total P hc hw hr R hl).congr_fun fun k => congrArg (_ * ·) ?_
    exact core_test (η:=η) (β:=β) (M:=M) k P.charge

lemma spin_size (S : Cartesian (One d)) (n : ℕ) (i : Fin 3) :
    ‖SpinMoment.spinOn S n 0 n i‖ ≤ (n:ℝ)*‖S i‖ := by
  refine (norm_sum_le_of_le _ (n:=fun _ => ‖S i‖) fun x hx => ?_).trans_eq ?_
  · have hx' := (mem_Ico.mp hx).2
    rw [dite_eq_left hx']
    exact Kpz.Experiment.norm_loc_op_le _ _
  · rw [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul]

lemma lag_size (x : Margin m) : (markLag x).natAbs ≤ Margin.size x := by
  have h := Margin.right x
  rw [markLag]
  omega

/-- Error of a product whose factors are known to first order. -/
lemma product_error {A X Z : ℂ} {t v V B f g q C D W : ℝ} (ht : 1 ≤ t) (hv : 0 < v) (hW : v ≤ W)
    (hz : 0 ≤ u) (hu : u ≤ 1) (hB : 0 ≤ B) (hf : 0 ≤ f) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hA : ‖A-Z‖ ≤ B*(f*u^4/t+g/t^2)) (hX : ‖X-((v⁻¹:ℝ):ℂ)‖ ≤ V/t) (hZ : ‖Z‖ ≤ q/t)
    (hC : B*f ≤ C) (hD : B*g + W*(q+B*(f+g))*V ≤ u*D) :
    ‖(v:ℂ)*A*X - Z‖ ≤ u*(C*u^3+D/t)/t := by
  have ht₀ : 0 < t := by linarith
  have hu₄ : u^4 ≤ 1 := pow_le_one₀ hz hu
  have hAn : ‖A‖ ≤ (q+B*(f+g))/t := by
    have h₈ : B*(f*u^4/t + g/t^2) ≤ B*(f+g)/t := by
      have h₉ : f*u^4/t ≤ f/t :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hf hu₄) ht₀.le
      have h₁₀ : g/t^2 ≤ g/t := div_le_div_of_nonneg_left hg ht₀ (by nlinarith)
      calc
        _ ≤ B*(f/t+g/t) := mul_le_mul_of_nonneg_left (add_le_add h₉ h₁₀) hB
        _ = _ := by ring
    refine (norm_le_norm_sub_add A Z).trans ((add_le_add (hA.trans h₈) hZ).trans_eq ?_)
    ring
  have hdiff : (v:ℂ)*A*X - Z = A*((v:ℂ)*(X-((v⁻¹:ℝ):ℂ))) + (A-Z) := by
    have : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    push_cast
    field_simp
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le]
  have h₇ : ‖A‖*(v*‖X-((v⁻¹:ℝ):ℂ)‖) ≤ ((q+B*(f+g))/t)*(W*(V/t)) :=
    mul_le_mul hAn (mul_le_mul hW hX (norm_nonneg _) (hv.le.trans hW))
      (by positivity) (by positivity)
  calc
    _ ≤ ((q+B*(f+g))/t)*(W*(V/t)) + B*(f*u^4/t+g/t^2) := add_le_add h₇ hA
    _ = (B*f)*u^4/t + (B*g + W*(q+B*(f+g))*V)/t^2 := by field_simp; ring
    _ ≤ C*u^4/t + (u*D)/t^2 := add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) ht₀.le)
        (div_le_div_of_nonneg_right hD (by positivity))
    _ = _ := by field_simp

section Row
variable (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) (hη : Isotropic η S)
  (hu : |u| ≤ 1/2) (hR : Ready L (P.size L) τ p s) (hs : 4 ≤ s) (hp : 2 ≤ p) (hw₀ : 0 < w)
  (hr : 2*p*r ≤ w) (hL : 2*w+1 ≤ L) (hτ : |u| ≤ τ/2) (hwm : w ≤ m+1)
  (hb : Disc (budget L (P.size L)) b) (ha : 0 < a) (hab : a ≤ b/2) (hz : 0 ≤ u) (hua : u < a)
  (R : Cluster.Rates (law η β Θ) m) (he : 16*growthRate (budget L (P.size L))*a ≤ R.c/2)
  (hj : 2*Family.joinCost L p w (P.size L)/R.q ≤ s)

/-- Bound for one marked group of a pattern. -/
def groupCost (P : Pattern S γ) (M : Obs d 2) (L p w : ℕ) (a q : ℝ) : ℝ :=
  Margin.markCost L p w (P.size L) a q ‖M‖ ‖S 2‖ P.chargeCost

include hη hs hp hw₀ hr hL hτ hwm hb ha hab hz hua he hj

theorem mean_bounded (x : Margin m) :
    ‖meanMark η β (h.steps hw hR hu w) w M x‖ ≤
      Margin.envelope R x * groupCost P M L p w a R.q := by
  have h₁ := Margin.marked_bound (β:=β) (F:=fun n => P.family (n+1)) (A:=fun n => P.inside (n+1))
    hη (fun n => P.realSpins n) (fun n => h.tested hw (n+1)) (fun n => P.windows (n+1) L)
    (fun n => h.units hw hR (n+1)) hu hR hs hp hw₀ hr hL hτ hwm hb ha hab hz hua R he hj
    M (norm_nonneg (S 2)) (B:=P.chargeCost) (fun n => by
      change ‖Q (Pattern.spinAt S (n+1)) 0 (n+1) 2‖ ≤ _
      rw [Pattern.sum_spin]
      exact spin_size S (n+1) 2) (fun n => charge_size P (n+1) (Nat.le_add_left 1 n)) x
  rw [meanMark,marked_mean]
  exact h₁

theorem mean_total (hP : ∀ c, P.width c ≤ m+1) {l : ℝ}
    (hl : MarkLimits P η β M l) :
    Summable (fun x : Margin m => (Margin.mass (law η β Θ) x:ℂ) *
      meanMark η β (h.steps hw hR hu w) w M x) ∧
    ‖(∑' x : Margin m, (Margin.mass (law η β Θ) x:ℂ) *
      meanMark η β (h.steps hw hR hu w) w M x) -
      (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*((l/Cell.intensity (law η β Θ) m : ℝ) : ℂ)‖ ≤
      Margin.bound R 0 *
        (Margin.fewCost L (P.size L) a R.q ‖M‖*u^4/s +
          Margin.manyCost (2*Family.joinCost L p w (P.size L)) R.q ‖M‖/s^2) := by
  obtain ⟨h₁,h₂⟩ := core_terms (r:=m+1) P hη.conserves hP le_rfl R hl
  have h₃ := Margin.mark_total (β:=β) (F:=fun n => P.family (n+1)) (A:=fun n => P.inside (n+1))
    hη (fun n => P.realSpins n) (fun n => h.tested hw (n+1)) (fun n => P.windows (n+1) L)
    (fun n => h.units hw hR (n+1)) hu hR hs hp hw₀ hr hL hτ hwm hb ha hab hz hua R he hj
    M h₁ h₂
  have e (x : Margin m) : meanMark η β (h.steps hw hR hu w) w M x =
      Margin.markAt η β M (F:=fun n => P.family (n+1)) (A:=fun n => P.inside (n+1))
        (fun n => h.units hw hR (n+1)) hu w x := marked_mean h hw hR hu x
  simp only [e]
  exact h₃

/-- Bound for the sum of the marks, times the spin of the register. -/
def meanCost (R : Cluster.Rates (law η β Θ) m) (P : Pattern S γ) (M : Obs d 2) (L p w : ℕ) (a l : ℝ) : ℝ :=
  |l/Cell.intensity (law η β Θ) m| + Margin.bound R 0 *
    (Margin.fewCost L (P.size L) a R.q ‖M‖ +
      Margin.manyCost (2*Family.joinCost L p w (P.size L)) R.q ‖M‖)

/-- Bound for the first moment of the source. -/
def sourceCost (R : Cluster.Rates (law η β Θ) m) (P : Pattern S γ) (L p w : ℕ) : ℝ :=
  R.driveMass w (probeCost (Family.joinCost L p w (P.size L)) ‖S 2‖ w) ‖S 2‖

omit [DecidableEq γ] hη hs hp hw₀ hr hL hτ hwm hb ha hab hz hua he hj in
lemma sourceCost_nonneg (R : Cluster.Rates (law η β Θ) m) (P : Pattern S γ) (L p w : ℕ) :
    0 ≤ sourceCost R P L p w :=
  driveMass_nonneg R w (probeCost_nonneg (Family.joinCost_nonneg ..) (norm_nonneg _)) (norm_nonneg _)

/-- The total amplitude of the current. -/
theorem amplitude_total (hP : ∀ c, P.width c ≤ m+1) {l C D : ℝ}
    (hl : MarkLimits P η β M l)
    (hχ : 0 < Kpz.ThermalState.susceptibility η (S 2) β)
    (hws : w ≤ s) (hδ : (R.cutRate^2)^s ≤ 1/s)
    (hC : Margin.bound R 0 * Margin.fewCost L (P.size L) a R.q ‖M‖ ≤ C)
    (hD : Margin.bound R 0 *
        Margin.manyCost (2*Family.joinCost L p w (P.size L)) R.q ‖M‖ +
      ((law η β Θ).c+(law η β Θ).K)*meanCost R P M L p w a l*sourceCost R P L p w ≤ u*D) :
    ‖(∑' z, amplitudes (markAmplitude (m:=m) Θ (h.steps hw hR hu w) w M)
        (driveLag Θ (h.steps hw hR hu w) S w m s) z) -
      ((2*(Cluster.pressure (law η β Θ) η (S 2) β m*u^2/s^2):ℝ):ℂ) *
        principal s u (l/(6*Kpz.ThermalState.susceptibility η (S 2) β))‖ ≤
      u*(C*u^3+D/s)/s := by
  have hs₁ : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < s := by linarith
  have hu₁ : u ≤ 1 := by rw [abs_of_nonneg hz] at hu; linarith
  have hI := Cell.intensity_pos (law η β Θ) m
  have hv := (law η β Θ).survival_nonneg m
  have hv' := survival_le (law η β Θ) m
  have hc := (law η β Θ).cpos
  have hv₀ : 0 < (law η β Θ).survival m := by
    rcases hv.lt_or_eq with h' | h'
    · exact h'
    · rw [Cell.intensity,← h',mul_zero] at hI
      exact absurd hI (lt_irrefl _)
  have hJ := Family.joinCost_nonneg L p w (P.size L)
  have H := h.sweeps hw hR w hu hτ hs (by omega) hw₀ hr hL
  obtain ⟨h₁,h₂⟩ := mean_total h hw hη hu hR hs hp hw₀ hr hL hτ hwm hb ha hab hz hua R he hj hP hl
  have hb₀ := Margin.bound_nonneg R 0
  have hf₀ : 0 ≤ Margin.fewCost L (P.size L) a R.q ‖M‖ := by
    unfold Margin.fewCost; positivity
  have hq := R.pos
  have hm₀ : 0 ≤ Margin.manyCost (2*Family.joinCost L p w (P.size L)) R.q ‖M‖ := by
    unfold Margin.manyCost; positivity
  have hd₀ := sourceCost_nonneg R P L p w
  have hqs : 2*(Family.joinCost L p w (P.size L)/s) ≤ R.q := by
    rw [div_le_iff₀ hq] at hj
    rw [← mul_div_assoc,div_le_iff₀ hs₀]
    linarith
  obtain ⟨h₃,h₄⟩ := H.drive_total (Θ:=Θ) (by omega) R hqs hwm hws
    (fun D hD => measured_small (H.strip _) (by omega) hJ hD (by omega))
    (fun D hD => measured_axis' (H.strip _) (by omega) hJ hD (by omega)) hδ
  have h₅ := (H.drive_moment (Θ:=Θ) (by omega) R hqs hwm hws
    (fun D hD => measured_small (H.strip _) (by omega) hJ hD (by omega))
    (fun D hD => measured_axis' (H.strip _) (by omega) hJ hD (by omega))).1
  have h₆ : Summable fun k => ‖driveLag Θ (h.steps hw hR hu w) S w m s k‖ :=
    h₅.of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
      le_mul_of_one_le_right (norm_nonneg _) (by
        have h₁ : (0:ℝ) ≤ w := Nat.cast_nonneg _
        have h₂ : (0:ℝ) ≤ k := Nat.cast_nonneg _
        linarith)
  obtain ⟨A,hA⟩ : ∃ A, A = ∑' x : Margin m, (Margin.mass (law η β Θ) x:ℂ) *
      meanMark η β (h.steps hw hR hu w) w M x := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X, X = ∑' k, drive Θ (h.steps hw hR hu w) S w m s (w+k) := ⟨_,rfl⟩
  obtain ⟨v,hve⟩ : ∃ v, v = (law η β Θ).survival m := ⟨_,rfl⟩
  have hp (x : Margin m) : markAmplitude Θ (h.steps hw hR hu w) w M x =
      (v:ℂ) * ((Margin.mass (law η β Θ) x:ℂ) *
        meanMark η β (h.steps hw hR hu w) w M x) := by
    rw [markAmplitude,hve]
    push_cast
    ring
  have ht : ∑' z, amplitudes (markAmplitude (m:=m) Θ (h.steps hw hR hu w) w M)
      (driveLag Θ (h.steps hw hR hu w) S w m s) z = (v:ℂ)*A*X := by
    have h₇ : Summable fun x : Margin m =>
        ‖markAmplitude Θ (h.steps hw hR hu w) w M x‖ :=
      ((h₁.mul_left (v:ℂ)).congr fun x => (hp x).symm).norm
    have h₈ : ∑' x : Margin m, markAmplitude Θ (h.steps hw hR hu w) w M x =
        (v:ℂ)*A := by
      rw [tsum_congr hp,tsum_mul_left,hA]
    refine (tsum_mul_tsum_of_summable_norm h₇ h₆).symm.trans ?_
    rw [h₈,hX]
    rfl
  obtain ⟨I,hIe⟩ : ∃ I, I = Cell.intensity (law η β Θ) m := ⟨_,rfl⟩
  obtain ⟨χ,hχe⟩ : ∃ χ, χ = Kpz.ThermalState.susceptibility η (S 2) β := ⟨_,rfl⟩
  have hm : ((2*(Cluster.pressure (law η β Θ) η (S 2) β m*u^2/s^2):ℝ):ℂ) *
        principal s u (l/(6*Kpz.ThermalState.susceptibility η (S 2) β)) =
      (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*((l/Cell.intensity (law η β Θ) m : ℝ) : ℂ) := by
    have e₁ : (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*((l/I : ℝ) : ℂ) =
        ((u^3*(8*((s:ℝ)*(s+2)/12)/(s:ℝ)^3)*(l/I) : ℝ) : ℂ) := by push_cast; ring
    rw [Renewal.principal,Cluster.pressure,Cell.theta,← hIe,← hχe,e₁,← Complex.ofReal_mul]
    rw [← hχe] at hχ
    rw [← hIe] at hI
    congr 1
    field_simp
    ring
  rw [ht,hm]
  rw [← hA] at h₂
  rw [← hX,← hve] at h₄
  rw [← hve] at hv₀ hv'
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*
    ((l/Cell.intensity (law η β Θ) m : ℝ) : ℂ) := ⟨_,rfl⟩
  rw [← hZ] at h₂ ⊢
  have hZn : ‖Z‖ ≤ |l/Cell.intensity (law η β Θ) m|/s := by
    have e₁ : Z = ((u^3*(2*(s+2)/(3*(s:ℝ)^2))*(l/Cell.intensity (law η β Θ) m) : ℝ) : ℂ) := by
      rw [hZ]
      push_cast
      field_simp
      ring
    rw [e₁,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
    have h₇ : u^3 ≤ 1 := pow_le_one₀ hz hu₁
    have h₈ : 2*(s+2)/(3*(s:ℝ)^2) ≤ 1/s := by
      rw [div_le_div_iff₀ (by positivity) hs₀]
      nlinarith
    calc
      _ ≤ (1*(1/(s:ℝ)))*|l/Cell.intensity (law η β Θ) m| :=
        mul_le_mul_of_nonneg_right (mul_le_mul h₇ h₈ (by positivity) zero_le_one) (abs_nonneg _)
      _ = _ := by ring
  exact product_error (W:=(law η β Θ).c+(law η β Θ).K) (by linarith) hv₀
    (hv'.trans (by have := (law η β Θ).upper 0; rwa [(law η β Θ).start] at this)) hz hu₁ hb₀ hf₀ hm₀ (abs_nonneg _) h₂ h₄ hZn hC hD

omit he hj hη hr hL hab hb ha hua hz hp hw₀ hs in
lemma mark_delayed {G : ℝ} (hG : ∀ x : Margin m,
      ‖meanMark η β (h.steps hw hR hu w) w M x‖ ≤ Margin.envelope R x * G) :
    Delayed (markAmplitude (m:=m) Θ (h.steps hw hR hu w) w M) markLag
      (Margin.bound R 0*G) (Margin.bound R 1*G) := by
  have hv := (law η β Θ).survival_nonneg m
  have hv' := survival_le (law η β Θ) m
  obtain ⟨h₁,h₂⟩ := Margin.controlled R hG 0
  obtain ⟨h₃,h₄⟩ := Margin.controlled R hG 1
  have k₁ (x : Margin m) : ‖markAmplitude Θ (h.steps hw hR hu w) w M x‖ ≤
      Margin.mass (law η β Θ) x*‖meanMark η β (h.steps hw hR hu w) w M x‖ := by
    have hM := Margin.positive (law η β Θ) x
    rw [markAmplitude,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hv hM)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hM hv') (norm_nonneg _)
  have k₂ (x : Margin m) : ‖markAmplitude Θ (h.steps hw hR hu w) w M x‖ ≤
      Margin.mass (law η β Θ) x*‖meanMark η β (h.steps hw hR hu w) w M x‖*
        (Margin.size x:ℝ)^0 := (k₁ x).trans_eq (by rw [pow_zero,mul_one])
  have k₃ (x : Margin m) : ‖markAmplitude Θ (h.steps hw hR hu w) w M x‖*
      ((markLag x).natAbs:ℝ) ≤
      Margin.mass (law η β Θ) x*‖meanMark η β (h.steps hw hR hu w) w M x‖*
        (Margin.size x:ℝ)^1 := by
    rw [pow_one]
    exact mul_le_mul (k₁ x) (by exact_mod_cast lag_size x) (Nat.cast_nonneg _)
      (mul_nonneg (Margin.positive _ x) (norm_nonneg _))
  have k₄ := h₁.of_nonneg_of_le (fun _ => norm_nonneg _) k₂
  have k₅ := h₃.of_nonneg_of_le (fun _ => by positivity) k₃
  exact ⟨k₄,k₅,(k₄.tsum_le_tsum k₂ h₁).trans h₂,(k₅.tsum_le_tsum k₃ h₃).trans h₄⟩

omit he hj hη hab hb ha hua hz in
lemma source_delayed (hws : w ≤ s) (hq : 2*(Family.joinCost L p w (P.size L)/s) ≤ R.q) :
    Delayed (driveLag Θ (h.steps hw hR hu w) S w m s) (FiniteRow.Renewal.lag w)
      (sourceCost R P L p w) (sourceCost R P L p w) := by
  have hJ := Family.joinCost_nonneg L p w (P.size L)
  have H := h.sweeps hw hR w hu hτ hs (by omega) hw₀ hr hL
  obtain ⟨h₁,h₂⟩ := H.drive_moment (Θ:=Θ) (by omega) R hq hwm hws
    (fun D hD => measured_small (H.strip _) (by omega) hJ hD (by omega))
    (fun D hD => measured_axis' (H.strip _) (by omega) hJ hD (by omega))
  have k₁ (k : ℕ) : ‖driveLag Θ (h.steps hw hR hu w) S w m s k‖ ≤
      ‖drive Θ (h.steps hw hR hu w) S w m s (w+k)‖*(1+(w:ℝ)+k) :=
    le_mul_of_one_le_right (norm_nonneg _) (by
      have h₁ : (0:ℝ) ≤ w := Nat.cast_nonneg _
      have h₂ : (0:ℝ) ≤ k := Nat.cast_nonneg _
      linarith)
  have k₂ (k : ℕ) : ‖driveLag Θ (h.steps hw hR hu w) S w m s k‖*
      ((FiniteRow.Renewal.lag w k).natAbs:ℝ) ≤
      ‖drive Θ (h.steps hw hR hu w) S w m s (w+k)‖*(1+(w:ℝ)+k) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have he : (FiniteRow.Renewal.lag w k).natAbs = w+k := by
      rw [FiniteRow.Renewal.lag]
      omega
    rw [he]
    push_cast
    linarith
  have k₃ := h₁.of_nonneg_of_le (fun _ => norm_nonneg _) k₁
  have k₄ := h₁.of_nonneg_of_le (fun _ => by positivity) k₂
  exact ⟨k₃,k₄,(k₃.tsum_le_tsum k₁ h₁).trans h₂,(k₄.tsum_le_tsum k₂ h₁).trans h₂⟩

end Row

end Kpz.ThermalTransport.FiniteRow.SpinMoment
