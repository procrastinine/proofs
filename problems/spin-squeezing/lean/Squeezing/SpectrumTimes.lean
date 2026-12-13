module

public import Squeezing.SpectrumPower

@[expose] public section

/-!
# Choosing a growing time below the square root of the volume
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

/-- A positive microscopic spacing, for example the inverse square root of volume. -/
structure Scale where
  step : ℕ → ℝ
  pos : ∀ n, 0 < step n
  small : Tendsto step atTop (𝓝 0)

/-- The scaled time u is the physical time multiplied by the spacing.
The last condition says the physical time diverges. -/
structure Window (d : Scale) (u : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < u n
  small : Tendsto u atTop (𝓝 0)
  long : Tendsto (fun n => d.step n / u n) atTop (𝓝 0)

/-- An upper bound on the limit superior. -/
def Upper (f : ℕ → ℝ) (a : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ a + ε

def Central (s : ℕ → Law) (a : ℝ) :=
  ∀ b : ℝ, 0 < b → Upper (fun n => (s n).band b) a

def Low (d : Scale) (s : ℕ → Law) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ᶠ n in atTop, (s n).band (b / d.step n) ≤ a + ε

def Bounded (s : ℕ → Law) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (s n).total ≤ C

theorem diagonal (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, P (f n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun k => P k n) n, tendsto_atTop.mpr ?_,?_⟩
  · intro k
    filter_upwards [h k,eventually_ge_atTop k] with n hp hk
    exact Nat.le_findGreatest hk hp
  · filter_upwards [h 0] with n hp
    exact Nat.findGreatest_spec (P:=fun k => P k n) (Nat.zero_le n) hp

variable {d : Scale} {s : ℕ → Law} {a : ℝ} {u : ℕ → ℝ}

theorem Window.central (hu : Window d u) (hc : Bounded s)
    (hp : Upper (fun n => (s n).power (u n)) a) : Central s a := by
  obtain ⟨C,_,hC⟩ := hc
  intro b _ ε he
  have hl : Tendsto (fun n => (u n*b/2)^2*C) atTop (𝓝 0) := by
    simpa using (((hu.small.mul_const b).div_const 2).pow 2).mul_const C
  filter_upwards [hp (ε/2) (half_pos he),hC,hl.eventually_lt_const (half_pos he)]
    with n hn hn' hl'
  have hb := (s n).band_power (hu.pos n).le b
  linarith only [hb,hn,hl',mul_le_mul_of_nonneg_left hn' (sq_nonneg (u n*b/2))]

/-- The cutoff can be sent to infinity slowly enough that all the unresolved
bands have asymptotically negligible effect on the readout. -/
theorem Central.some_window (h : Central s a) (hc : Bounded s) (d : Scale) :
    ∃ u : ℕ → ℝ, Window d u ∧ Upper (fun n => (s n).power (u n)) a := by
  let r (k : ℕ) : ℝ := 1/(k+1:ℝ)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hd (k : ℕ) : ∀ᶠ n in atTop, d.step n < (r k)^2 ∧
      (s n).band (2/(r k)^2) ≤ a+r k :=
    (d.small.eventually_lt_const (pow_pos (hr k) 2)).and
      (h _ (div_pos (by norm_num) (pow_pos (hr k) 2)) _ (hr k))
  obtain ⟨k,hk,hk'⟩ := diagonal _ hd
  let u (n : ℕ) := r (k n)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hk
  have hp (n : ℕ) : 0 < u n := hr _
  refine ⟨u,⟨hp,hu,?_⟩,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun n => (div_pos (d.pos n) (hp n)).le
    filter_upwards [hk'] with n hn
    exact (div_le_iff₀ (hp n)).mpr (by rw [←sq]; exact hn.1.le)
  obtain ⟨C,_,hC⟩ := hc
  intro ε he
  have hl : Tendsto (fun n => u n+(u n)^2*C) atTop (𝓝 0) := by
    simpa using hu.add ((hu.pow 2).mul_const C)
  filter_upwards [hk',hC,hl.eventually_lt_const he] with n hn hc' hl'
  have hp' := hp n
  have hh := (s n).power_band hp' (show 0 < 2/(u n)^2 by positivity)
  rw [show 2/(u n*(2/u n^2)) = u n by field_simp] at hh
  have hw : (s n).band (2/(u n)^2) ≤ a+u n := hn.2
  linarith only [hh,hw,hl',mul_le_mul_of_nonneg_left hc' (sq_nonneg (u n))]

theorem some_window_iff (hc : Bounded s) (d : Scale) :
    (∃ u : ℕ → ℝ, Window d u ∧ Upper (fun n => (s n).power (u n)) a) ↔ Central s a :=
  ⟨fun ⟨_,hw,hp⟩ => hw.central hc hp,fun hs => hs.some_window hc d⟩

theorem Low.every_window (h : Low d s a) (hc : Bounded s) (hu : Window d u) :
    Upper (fun n => (s n).power (u n)) a := by
  obtain ⟨C,_,hC⟩ := hc
  intro ε he
  obtain ⟨b,hb,hb'⟩ := h _ (half_pos he)
  have hl : Tendsto (fun n => (2/b*(d.step n/u n))^2*C) atTop (𝓝 0) := by
    simpa using ((hu.long.const_mul (2/b)).pow 2).mul_const C
  filter_upwards [hb',hC,hl.eventually_lt_const (half_pos he)] with n hn hn' hl'
  have hpos := d.pos n
  have hu' := hu.pos n
  have hh := (s n).power_band hu' (div_pos hb hpos)
  rw [show 2/(u n*(b/d.step n)) = 2/b*(d.step n/u n) by field_simp] at hh
  linarith only [hh,hn,hl',mul_le_mul_of_nonneg_left hn' (sq_nonneg (2/b*(d.step n/u n)))]


theorem every_window_iff (hc : Bounded s) (d : Scale) :
    (∀ u : ℕ → ℝ, Window d u → Upper (fun n => (s n).power (u n)) a) ↔ Low d s a := by
  refine ⟨fun h => ?_,fun h _ hw => h.every_window hc hw⟩
  obtain ⟨C,_,hC⟩ := hc
  intro ε he
  by_contra hf
  let r (k : ℕ) : ℝ := 1/(k+1:ℝ)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hz : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbad (k : ℕ) : ∃ᶠ n in atTop,
      (a+ε < (s n).band ((r k)^2/d.step n)) ∧
      (∀ m, n ≤ m → d.step m < (r k)^2) := by
    have hh : ∃ᶠ n in atTop, a+ε < (s n).band ((r k)^2 / d.step n) := by
      intro hn
      exact hf ⟨_,pow_pos (hr k) 2,hn.mono fun _ h' => le_of_not_gt h'⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 (d.small.eventually_lt_const (pow_pos (hr k) 2))
    exact hh.and_eventually ((eventually_ge_atTop N).mono fun _ hl m hm => hN m (hl.trans hm))
  obtain ⟨φ,hφ,hb⟩ := extraction_forall_of_frequently hbad
  let f (n : ℕ) := Nat.findGreatest (fun k => φ k ≤ n) n
  have hfg (k : ℕ) : f (φ k) = k := by
    have hh : φ (f (φ k)) ≤ φ k :=
      Nat.findGreatest_spec (P:=fun j => φ j ≤ φ k) (hφ.id_le k) le_rfl
    exact le_antisymm (hφ.le_iff_le.mp hh) (Nat.le_findGreatest (hφ.id_le k) le_rfl)
  have hft : Tendsto f atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (φ k)] with n hn
    exact Nat.le_findGreatest ((hφ.id_le k).trans hn) hn
  let u (n : ℕ) := d.step n / r (f n)
  have hu (n : ℕ) : 0 < u n := div_pos (d.pos n) (hr _)
  have hw : Window d u := by
    refine ⟨hu,?_,?_⟩
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz.comp hft)
      · exact Eventually.of_forall fun n => (hu n).le
      filter_upwards [eventually_ge_atTop (φ 0)] with n hn
      have hh : φ (f n) ≤ n :=
        Nat.findGreatest_spec (P:=fun k => φ k ≤ n) (Nat.zero_le n) hn
      exact (div_le_iff₀ (hr (f n))).mpr (by change d.step n ≤ r (f n) * r (f n)
                                             rw [←sq]; exact ((hb (f n)).2 n hh).le)
    · apply (hz.comp hft).congr'
      filter_upwards with n
      change r (f n) = d.step n / (d.step n / r (f n))
      have hh := hr (f n)
      have hδ := d.pos n
      field_simp
  have hlim : Tendsto (fun k => (r k/2)^2*C) atTop (𝓝 0) := by
    simpa using ((hz.div_const 2).pow 2).mul_const C
  obtain ⟨k,hp,hc',hl⟩ := ((hφ.tendsto_atTop.eventually (h u hw _ (half_pos he))).and
    ((hφ.tendsto_atTop.eventually hC).and (hlim.eventually_lt_const (half_pos he)))).exists
  have hd := (s (φ k)).band_power (hu (φ k)).le ((r k)^2/d.step (φ k))
  have ha : u (φ k) * (r k^2/d.step (φ k)) = r k := by
    unfold u
    rw [hfg]
    have hh := hr k
    have hδ := d.pos (φ k)
    field_simp
  rw [ha] at hd
  linarith only [(hb k).1, hp, hl, hd,mul_le_mul_of_nonneg_left hc' (sq_nonneg (r k/2))]

end Squeezing.RotationSpectrum
