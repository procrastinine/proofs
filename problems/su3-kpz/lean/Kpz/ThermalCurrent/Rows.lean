import Kpz.ThermalCurrent.Iteration
import Kpz.ThermalCurrent.Lower
import Kpz.ThermalCurrent.Upper
import Kpz.ThermalTransport.Laws
import Kpz.Asymp

/-!
# Thermal transport from one sequence of auxiliary spins

The inputs beyond regularity are the mixed correlation estimate for
separated auxiliary sizes and a static pairing. The first is enough
for the upper current bound and the absence of a Drude mass. The
second gives the lower bound and all three powers, without requiring
the two families of rows to agree.
-/

noncomputable section

open MeasureTheory Filter Real Topology

namespace Kpz.ThermalCurrent

/-- The static mixing input of the thermal averaging argument, uniform
in an upper size cutoff. A realization and its rows can depend on the cutoff. -/
def Rows (I : ℝ → Measure ℝ) : Prop :=
  ∃ (C M : ℝ) (d : ℕ), 0 < C ∧ 2 ≤ M ∧ ∀ᶠ U : ℕ in atTop,
    ∃ S : Set ℝ, (∀ᵐ k, k ∈ S) ∧ ∃ R : Family (fun k : S => I k),
      (∀ k, ‖(R.F k).x‖^2 ≤ M) ∧ (∀ k s, 1 ≤ s → ‖(R.cut k s).b‖ ≤ C * (s:ℝ)^2) ∧
      MixedAt R M (loss C d U) d U

private lemma loss_eventually (C : ℝ) (hC : 0 < C) (d K : ℕ) :
    ∀ᶠ r : ℕ in atTop, 0 ≤ loss C d (r^K) ∧ loss C d (r^K) ≤ r := by
  have h := ev_logpow_rpow_le (C * (K:ℝ)^d) d (zero_lt_one : (0:ℝ)<1) one_pos
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with r hr hh
  have hx := log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
  have e : loss C d (r^K) = C * (K:ℝ)^d * log r ^ d := by
    rw [loss, Nat.cast_pow, log_pow, mul_pow, mul_assoc]
  rw [e]
  exact ⟨by positivity, by simpa using hh⟩

private lemma choose_depth (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ (depthPower m d : ℝ) ≤ (1+η) * (2*((m:ℝ)*m)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((4*((d:ℝ)+1)+3)/η)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have h₁ : 1 ≤ m := by exact_mod_cast hm'
  have h₂ : (1:ℝ) ≤ m := by exact_mod_cast h₁
  refine ⟨m,h₁,?_⟩
  rw [div_lt_iff₀ hη] at hm
  unfold depthPower
  push_cast
  have h₃ := mul_le_mul_of_nonneg_right hm.le hm'.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ d+1)
  linarith

private lemma choose_base {m K : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hk : (K:ℝ) ≤ (1+η) * (2*((m:ℝ)*m))) {W : ℝ} (hW : 1 ≤ W) :
    let r := ⌈W ^ (1/(2*((m:ℝ)*m)))⌉₊
    W ≤ ((r^(m*m):ℕ):ℝ)^2 ∧ ((r^K:ℕ):ℝ) ≤ 2^K * W ^ (1+η) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let e := 1/(2*((m:ℝ)*m))
  have he : 0 < e := by unfold e; positivity
  have h₁ := Real.one_le_rpow hW he.le
  have h₀ := zero_lt_one.trans_le hW
  have hk' : e * K ≤ 1+η := by
    rw [show e * K = K/(2*((m:ℝ)*m)) by unfold e; ring]
    exact (div_le_iff₀ (by positivity)).mpr hk
  let r := ⌈W ^ e⌉₊
  have hr : W ^ e ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ) ≤ 2 * W ^ e :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ W ^ e)).le.trans (by linarith)
  dsimp only
  constructor
  · push_cast
    calc
      W = ((W ^ e) ^ (m*m))^2 := by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h₀.le]
        rw [show e * ((↑(m*m*2)):ℝ) = 1 by unfold e; push_cast; field_simp]
        exact (Real.rpow_one W).symm
      _ ≤ _ := by gcongr
  · rw [Nat.cast_pow]
    calc
      (r:ℝ)^K ≤ (2 * W ^ e)^K := by gcongr
      _ = 2^K * W ^ (e*K) := by
        rw [mul_pow, Real.rpow_mul h₀.le, Real.rpow_natCast]
      _ ≤ _ := by gcongr

/-- A product of thermal averages with cost at most \(O(W^{1+\eta})\)
and squared current norm at most \(O(W^{-1})\). -/
theorem Rows.contract {I : ℝ → Measure ℝ} (h : Rows I) {η : ℝ} (hη : 0 < η) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ W : ℝ in atTop, ∀ᵐ k,
      ∃ (F : Realization (I k)) (R : Cut F.V F.x),
        ‖R.b‖ ≤ C * W^(1+η) ∧ ‖R.T F.x‖^2 ≤ M/W := by
  obtain ⟨C,M,d,hC,hM,he⟩ := h
  obtain ⟨m,hm,hK⟩ := choose_depth d hη
  let K := depthPower m d
  have hk : K ≠ 0 := by unfold K depthPower; positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let r (W : ℝ) := ⌈W ^ (1/(2*((m:ℝ)*m)))⌉₊
  have hbase : Tendsto r atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_rpow_atTop (by positivity))
  have hcut : Tendsto (fun W => (r W)^K) atTop atTop := (tendsto_pow_atTop hk).comp hbase
  refine ⟨C*2^K,M,by positivity,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 1, hcut.eventually he,
    hbase.eventually (eventually_ge_atTop 3), hbase.eventually (loss_eventually C hC d K)]
    with W hW hev hr hl
  obtain ⟨hlo,hhi⟩ := choose_base hm hK hW
  obtain ⟨S,hS,R,hx,hb,hmix⟩ := hev
  obtain ⟨G,hg,hcost,hn⟩ := hmix.product m hM hx hr hl.1 hl.2
  filter_upwards [hS] with k hk
  let i : S := ⟨k,hk⟩
  obtain ⟨Z,hz,hz'⟩ := Cut.costed_product (R.cut i) (hb i) hg
  refine ⟨R.F i,Z,?_,?_⟩
  · refine hz'.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcost).trans hhi) hC.le
  · rw [hz]
    exact (hn i).trans (div_le_div_of_nonneg_left (by linarith) (by linarith) hlo)

theorem Rows.averaging {I : ℝ → Measure ℝ} (h : Rows I) : Averaging I := by
  intro η hη
  obtain ⟨C,M,hC,hM,he⟩ := h.contract hη
  refine ⟨max C (√M),hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with W hW hw
  have hw₀ := zero_lt_one.trans_le hw
  filter_upwards [hW] with k hk
  obtain ⟨F,R,hb,hg⟩ := hk
  refine ⟨F,R,hb.trans (by gcongr; exact le_max_left ..),?_⟩
  calc
    _ ≤ ‖R.T F.x‖ := F.spectral.norm_le measurableSet_Icc _
    _ ≤ √(M/W) := by simpa only [Real.sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt hg
    _ = √M * W ^ (-(1:ℝ)/2) := by
      rw [sqrt_div hM.le, neg_div, Real.rpow_neg hw₀.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    _ ≤ max C (√M) * (W ^ (-(1:ℝ)/2 + η) + Dk k) := by
      apply mul_le_mul (le_max_right ..) _ (by positivity) (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le hw (by linarith)).trans
        (le_add_of_nonneg_right (Dk_nonneg _))

variable {X : ThermalTransport.Spectrum} {Y : ThermalTransport.Correlation}

/-- The thermal current arcs follow from static row estimates and weak
continuity. In particular the lower arc includes exactly zero momentum. -/
theorem Rows.arcs (h : Rows X.I) (ho : Overlap X.I) (hc : Weak X.I) :
    ThermalTransport.Arcs X.currentMass :=
  ho.arcs hc (h.averaging.upper hc)

/-- The general conditional transport theorem at the level of the
two thermal row estimates. -/
theorem Rows.laws (h : Rows X.I) (ho : Overlap X.I) (hc : Weak X.I)
    (hf : Y.HasTransform X.S) : ThermalTransport.Laws X Y :=
  ThermalTransport.laws hf (h.arcs ho hc)

end Kpz.ThermalCurrent
