import Kpz.ThermalCurrent.Rows

/-!
# Optimization of the length of a thermal wave packet

In gt:eq:average take the packet length to be a square \(t^2\).
The size \(s\) of the new auxiliary spin has to dominate both \(t\)
up to logarithms and a polynomial in the number of sweeps. These are
separate restrictions. Replacing them by a product would not yield
the three-halves exponent.
-/

noncomputable section

open MeasureTheory Filter Real
open scoped InnerProductSpace

namespace Kpz.ThermalCurrent

variable {ι : Type} {I : ι → Measure ℝ}

/-- The packet estimate at length \(t^2\), after enlarging the logarithmic
factor \(D\) to absorb constants. The prior gain is \(a^2\). -/
def PacketBound (R : Family I) (M D : ℝ) (d U : ℕ) : Prop :=
  ∀ (G : List (ℕ × ℕ)) (a N s t : ℕ), Valid G → 1 ≤ a → 1 ≤ N → 1 ≤ s →
    1 ≤ t → 1 + cost G ≤ U → a^2 * N ≤ U → s ≤ U → t ≤ s →
    (∀ k, ‖R.applied G k‖ ^ 2 ≤ M / (a:ℝ)^2) →
    (1 + (cost G:ℝ)) * D^2 ≤ (t:ℝ)^2 →
    D * t ≤ s → D * (N:ℝ)^d ≤ s →
    ∀ n : ℕ, D ≤ n → n < N →
      ∀ k, ‖⟪R.applied G k, (R.T k s ^ n) (R.applied G k)⟫_ℂ‖ ≤
        D * (N:ℝ)^d / ((a:ℝ) * t) + (U:ℝ)⁻¹

private lemma packet_length {D : ℝ} {s b : ℕ} (hd : 1 ≤ D)
    (hs : (1 + (b:ℝ)) * (2*D^2)^2 ≤ (s:ℝ)^2) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧
      (1 + (b:ℝ)) * D^2 ≤ (t:ℝ)^2 ∧ D * t ≤ s ∧ (s:ℝ) ≤ 2 * D * t := by
  have hd₀ := zero_lt_one.trans_le hd
  have h₁ : 2 * D ≤ s := by
    have h₂ : 2 * D^2 ≤ s := by
      have : (2 * D^2)^2 ≤ (s:ℝ)^2 := le_trans
        (le_mul_of_one_le_left (by positivity) (by simp)) hs
      nlinarith [(Nat.cast_nonneg (α := ℝ) s)]
    nlinarith
  let t := ⌊(s:ℝ)/D⌋₊
  have ht : 1 ≤ (t:ℝ) := by
    have h := Nat.lt_floor_add_one ((s:ℝ)/D)
    change (s:ℝ)/D < (t:ℝ)+1 at h
    linarith [(le_div_iff₀ hd₀).mpr h₁]
  have ht' : D * t ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ hd₀).mp (Nat.floor_le (by positivity))
  have ht'' : (s:ℝ) ≤ 2 * D * t := by
    have h := Nat.lt_floor_add_one ((s:ℝ)/D)
    change (s:ℝ)/D < (t:ℝ)+1 at h
    nlinarith [(div_lt_iff₀ hd₀).mp h]
  refine ⟨t,by exact_mod_cast ht,?_,?_,ht',ht''⟩
  · have : (t:ℝ) ≤ s := le_trans (le_mul_of_one_le_left (by positivity) hd) ht'
    exact_mod_cast this
  · apply le_of_mul_le_mul_left _ (show 0 < (2*D)^2 by positivity)
    calc
      _ = (1 + (b:ℝ)) * (2*D^2)^2 := by ring
      _ ≤ (s:ℝ)^2 := hs
      _ ≤ (2 * D * t)^2 := by gcongr
      _ = _ := by ring

/-- Choose one packet for all momenta and all lags used at this step. -/
theorem PacketBound.mixed {R : Family I} {M D : ℝ} {d U : ℕ}
    (h : PacketBound R M D d U) (hd : 1 ≤ D) : MixedAt R M (2*D^2) (2*d) U := by
  intro G a N s hg ha hn hs hb hu hsu hprev hcost hsize
  obtain ⟨t,ht,hts,h₁,h₂,h₃⟩ := packet_length hd hcost
  have hd₀ := zero_lt_one.trans_le hd
  have hd' : D ≤ 2 * D^2 := by nlinarith
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (N:ℝ)^d ≤ (N:ℝ)^(2*d) := by gcongr; omega
  have hpn : D * (N:ℝ)^d ≤ 2 * D^2 * (N:ℝ)^(2*d) := by gcongr
  intro n hn₁ hn₂ k
  refine (h G a N s t hg ha hn hs ht hb hu hsu hts hprev h₁ h₂ (hpn.trans hsize)
    n (hd'.trans hn₁) hn₂ k).trans (add_le_add_left ?_ _)
  have ha₀ : 0 < (a:ℝ) := by exact_mod_cast ha
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast ht
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ D * (N:ℝ)^(2*d) * (a * (2 * D * t)) := by gcongr
    _ = _ := by ring

/-- The form of the row input that retains the length of the test interval. -/
def Packets (J : ℝ → Measure ℝ) : Prop :=
  ∃ (C M : ℝ) (d : ℕ), 1 ≤ C ∧ 2 ≤ M ∧ ∀ᶠ U : ℕ in atTop,
    ∃ S : Set ℝ, (∀ᵐ k, k ∈ S) ∧ ∃ R : Family (fun k : S => J k),
      (∀ k, ‖(R.F k).x‖^2 ≤ M) ∧ (∀ k s, 1 ≤ s → ‖(R.cut k s).b‖ ≤ C * (s:ℝ)^2) ∧
      PacketBound R M (loss C d U) d U

theorem Packets.rows {J : ℝ → Measure ℝ} (h : Packets J) : Rows J := by
  obtain ⟨C,M,d,hC,hM,hu⟩ := h
  have hc₀ := zero_lt_one.trans_le hC
  refine ⟨2*C^2,M,2*d,by positivity,hM,?_⟩
  filter_upwards [hu,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))] with U hU hl
  change 1 ≤ log U at hl
  obtain ⟨S,hS,R,hx,hb,hp⟩ := hU
  refine ⟨S,hS,R,hx,fun k s hs => (hb k s hs).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)),?_⟩
  have he : loss (2*C^2) (2*d) U = 2*(loss C d U)^2 := by
    rw [loss,loss,Nat.mul_comm 2 d,pow_mul,mul_pow,mul_assoc]
  rw [he]
  exact hp.mixed (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hl))

end Kpz.ThermalCurrent
