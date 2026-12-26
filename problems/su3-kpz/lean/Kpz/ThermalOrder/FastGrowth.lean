import Kpz.ThermalOrder.TimeResponse
import Kpz.ThermalOrder.TimePowers
import Kpz.ThermalOrder.SpinDirections

/-!
# Explicit powers for the superdiffusive growth

When all conserved charges are transported at comparable rates, a nonzero response at the left end of the conservation law of the ordered pairs gives explicit powers. The current response grows at least as
the fifth root of the time, and the second moment reaches the power `3-√3` along a sequence of times. The charges are always comparable for the spins of a simple Lie algebra, because the interaction is
invariant.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Topology

variable {d v m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z L R : Obs d v} {q : One d}

/-- A bound for the responses of all charges by the response of `q` leads to an inequality for the response of `q` alone. -/
theorem EndConserved.growing (he : EndConserved η D c Z L R m) (hC : Charges η β ψ D) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hqψ : Commute q ψ) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) (hs : ∀ i, 0 < G.susceptibility (D i))
    (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hend : ∀ᶠ n in atTop, ℓ ≤ ‖gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1))‖)
    {C₀ : ℝ} (hcomp : ∀ i, ∀ T : ℝ, 1 ≤ T → (G.charge (D i) (hC.conserved i) (hs i)).spectrum.symm.diffusivity T ≤ C₀*(1+(G.charge q hc hp).spectrum.symm.diffusivity T)) :
    (G.charge q hc hp).spectrum.symm.Growing := by
  obtain ⟨C,hC₁,h⟩ := he.time_growth hC G hc hqψ hp hq hs hz hℓ hend
  let X := (G.charge q hc hp).spectrum.symm
  let M := 1+Fintype.card ι*|C₀|
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hC₀ : 0 < C := by linarith
  refine ⟨C*M,one_le_mul_of_one_le_of_one_le hC₁ hM,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with T hT hT₁ w hw hwT
  have hT₀ : 0 < T := by linarith
  have hw₁ : (1:ℝ) ≤ w := by
    have h₁ : (1:ℝ) ≤ (w:ℝ)^2 := by linarith
    by_contra hcon
    have : (w:ℝ) < 1 := not_le.mp hcon
    nlinarith [Nat.cast_nonneg (α:=ℝ) w]
  have hw₀ : (0:ℝ) < w := by linarith
  have hD : 0 ≤ X.diffusivity w := X.diffusivity_nonneg hw₀
  have h₁ : ∑ i, (G.charge (D i) (hC.conserved i) (hs i)).spectrum.symm.diffusivity w+1 ≤ M*(X.diffusivity w+1) := by
    have h₂ : ∑ i, (G.charge (D i) (hC.conserved i) (hs i)).spectrum.symm.diffusivity w ≤ ∑ _i : ι, |C₀| *(1+X.diffusivity w) :=
      sum_le_sum fun i _ => (hcomp i w hw₁).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    rw [sum_const,card_univ,nsmul_eq_mul] at h₂
    simp only [M]
    nlinarith
  have hV : 0 ≤ (∫ s in (0:ℝ)..2*T, X.variance 0 s)+T := add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun s _ => X.variance_nonneg 0 s) hT₀.le
  refine (hT w hw (le_trans (by gcongr; exact le_mul_of_one_le_right hC₀.le hM) hwT)).trans ?_
  calc _ ≤ C*((M*w+T^2*(M*(X.diffusivity w+1))/(w:ℝ)^2)*((∫ s in (0:ℝ)..2*T, X.variance 0 s)+T)) := by
        gcongr
        exact le_mul_of_one_le_left hw₀.le hM
    _ = _ := by ring

/-- The conclusion that a conserved charge spreads faster than diffusively with explicit powers. The spin function in the first line is the limit of the open chains. For long times the response of the
current is at least a multiple of `T^(1/5)` and the time average of the second moment is at least a multiple of `T^(6/5)`. Up to every long time
`T` the response also reaches a multiple of `T^(1/4)`. The second moment itself exceeds a multiple of `t^(3-√3)` at arbitrarily long times. -/
def FastGrowth (η : Bond d) (β : ℝ) (ψ q : One d) : Prop :=
  ∃ (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0), let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (A.correlation.C t x))) ∧ ∃ a : ℝ, 0 < a ∧
      (∀ᶠ T : ℝ in atTop, a*T^(1/5:ℝ) ≤ A.spectrum.symm.diffusivity T ∧ a*T^(6/5:ℝ) ≤ T⁻¹*∫ t in (0:ℝ)..T, polarMoment η β ψ q 2 t) ∧
      (∀ᶠ T : ℝ in atTop, ∃ t : ℝ, 1 ≤ t ∧ t ≤ T ∧ a*T^(1/4:ℝ) ≤ A.spectrum.symm.diffusivity t) ∧
      ∃ᶠ t : ℝ in atTop, a*t^(3-√3) ≤ polarMoment η β ψ q 2 t

/-- All charges have current responses bounded by the one of `q`. -/
def Comparable (η : Bond d) (β : ℝ) (ψ : One d) (D : ι → One d) (q : One d) : Prop :=
  ∃ C₀ : ℝ, ∀ (hψ : Admissible η ψ), ∀ i, ∀ (hc : η.Conserves (D i)) (ht : trace (D i) = 0) (hn : D i ≠ 0) (hc' : η.Conserves q) (ht' : trace q = 0) (hn' : q ≠ 0), ∀ T : ℝ, 1 ≤ T →
    (polarCharge η β hψ.conserved hψ.herm (D i) hc ht hn).spectrum.symm.diffusivity T ≤ C₀*(1+(polarCharge η β hψ.conserved hψ.herm q hc' ht' hn').spectrum.symm.diffusivity T)

/-- **Superdiffusion with explicit powers from one conserved sum of ordered pairs** with a nonzero end response, for charges of comparable transport. -/
theorem EndConserved.fast (he : EndConserved η D c Z L R m) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) {v : ι → ℝ} (hv : v ≠ 0) (hqψ : Commute (chargeOf D v) ψ) (hℓ : Responds η β ψ L (chargeOf D v))
    (hcomp : Comparable η β ψ D (chargeOf D v)) : FastGrowth η β ψ (chargeOf D v) := by
  classical
  obtain ⟨hc,ht,hn,hlim⟩ := h.correlation hD hv
  obtain ⟨C₀,hcomp⟩ := hcomp
  obtain ⟨ℓ,hℓ,hend⟩ := hℓ
  have hψ := h.field
  let q := chargeOf D v
  let G := hψ.limit β
  let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
  have hg : A.spectrum.symm.Growing := he.growing h G hc hqψ (G.susceptibility_positive _ ht hn) (chargeOf_herm h v) (fun i => G.susceptibility_positive _ (h.traceless i) (hD.ne_zero i)) (zero_spinAt (chargeOf_zero h v))
    hℓ hend fun i T hT => hcomp hψ i (h.conserved i) (h.traceless i) (hD.ne_zero i) hc ht hn T hT
  have hvar (t : ℝ) : polarMoment η β ψ (chargeOf D v) 2 t = A.spectrum.symm.variance 0 t := moment_variance hψ hc ht hn hlim t
  obtain ⟨a,ha,h₁⟩ := hg.fifth
  obtain ⟨b,hb,h₂⟩ := hg.frequent
  obtain ⟨e,he₀,h₅⟩ := hg.window
  obtain ⟨c',hc',h₃⟩ := variance_lower
  let a' := min (min a b) (min (c'*a) e)
  have k₁ : a' ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have k₂ : a' ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have k₃ : a' ≤ c'*a := (min_le_right _ _).trans (min_le_left _ _)
  have k₄ : a' ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hψ,hc,ht,hn,hlim,a',lt_min (lt_min ha hb) (lt_min (by positivity) he₀),?_,?_,?_⟩
  · filter_upwards [h₁,eventually_gt_atTop 0] with T hT hT₀
    refine ⟨(mul_le_mul_of_nonneg_right k₁ (Real.rpow_nonneg hT₀.le _)).trans hT,?_⟩
    simp_rw [hvar]
    rw [← div_eq_inv_mul,le_div_iff₀ hT₀]
    have e : T^(6/5:ℝ)*T = T^2*T^(1/5:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hT₀]
      nth_rewrite 2 [← Real.rpow_one T]
      rw [← Real.rpow_add hT₀]
      norm_num
    calc _ = a'*(T^2*T^(1/5:ℝ)) := by rw [mul_assoc,e]
      _ ≤ c'*a*(T^2*T^(1/5:ℝ)) := by gcongr
      _ = c'*T^2*(a*T^(1/5:ℝ)) := by ring
      _ ≤ c'*T^2*A.spectrum.symm.diffusivity T := by gcongr
      _ ≤ _ := h₃ _ T hT₀
  · filter_upwards [h₅,eventually_gt_atTop 0] with T ⟨t,ht₁,ht₂,ht₃⟩ hT₀
    exact ⟨t,ht₁,ht₂,(mul_le_mul_of_nonneg_right k₄ (Real.rpow_nonneg hT₀.le _)).trans ht₃⟩
  · simp_rw [hvar]
    refine (h₂.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨h₄,ht⟩ => ?_
    exact (mul_le_mul_of_nonneg_right k₂ (Real.rpow_nonneg ht.le _)).trans h₄

variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

/-- The spins of a simple Lie algebra are comparable, because their moments agree. -/
theorem spin_comparable (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (β : ℝ) {v : Fin N → ℝ} (hv : V.act v ≠ 0) : Comparable η β 0 V.T (V.act v) := by
  obtain ⟨C,hC,h⟩ := diffusivity_compare
  refine ⟨C,fun hψ i => ?_⟩
  rw [← act_single V i]
  intro hc ht hn hc' ht' hn' T hT
  have h₁ := h (polarCharge η β hψ.conserved hψ.herm _ hc ht hn).spectrum.symm (polarCharge η β hψ.conserved hψ.herm _ hc' ht' hn').spectrum.symm (fun t => by
    rw [← moment_variance hψ hc ht hn (fun t x => polarSpin_zero (η:=η) (β:=β) _ t x ▸ invariant_spin_limit he hi _ hn β t x),
      ← moment_variance hψ hc' ht' hn' (fun t x => polarSpin_zero (η:=η) (β:=β) _ t x ▸ invariant_spin_limit he hi _ hn' β t x),polarMoment_zero,polarMoment_zero]
    exact moment_direction he hi hn hn' β 2 t) T (by linarith)
  exact h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

/-- **Explicit superdiffusive powers for the spins of a simple Lie algebra.** One conserved sum of ordered pairs with a nonzero end response suffices. If the response is nonzero at infinite temperature, the
conclusion can fail only at isolated temperatures. -/
theorem spin_fast (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) {v : Fin N → ℝ} (hv : V.act v ≠ 0) {w : ℕ} {c : Fin N × Fin N → ℝ} {Z L R : Obs d w} (hc : EndConserved η V.T c Z L R m) :
    (∀ β, edgeResponse η β (atLeft L) (V.act v) ≠ 0 → FastGrowth η β 0 (V.act v)) ∧
      (edgeResponse η 0 (atLeft L) (V.act v) ≠ 0 → ∀ K : Set ℝ, IsCompact K → {β ∈ K | ¬FastGrowth η β 0 (V.act v)}.Finite) := by
  have hv' : v ≠ 0 := fun h₀ => hv (by rw [h₀,V.act_zero])
  have h (β : ℝ) (hℓ : edgeResponse η β (atLeft L) (V.act v) ≠ 0) : FastGrowth η β 0 (V.act v) :=
    hc.fast (spin_charges he hi β) (spin_independent hv) hv' (Commute.zero_right _) (response_eventually (charge_zeroSpin (spin_charges he hi β) v) hℓ) (spin_comparable he hi β hv)
  have ha := edgeResponse_beta η (atLeft_first L) fun β => charge_zeroSpin (spin_charges he hi β) v
  refine ⟨h,fun h₀ K hK => (finite_zeros ha h₀ hK).subset fun β hβ => ⟨hβ.1,?_⟩⟩
  by_contra hℓ
  exact hβ.2 (h β hℓ)

end Kpz.ThermalOrder
