module

public import Quench.Three.Contact.Square
public import Quench.Three.Contact.Modes
public import Quench.Three.Spin.WindowPower

/-!
# Retaining the low frequencies in a finite block

The incoming vacuum eigenvalue is eventually at least one. Thus
the time average of each outgoing mode is bounded below by its
value at the end of the block or by one, whichever is smaller.
Within a fixed joint window the spatial phase is known exactly.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {γ ζ z L d : ℝ}
variable {ι : Type*} {l : Filter ι} {N J : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)}

theorem vacuum_base_one (S : ∀ i, RowSpectrum Colour (N i))
    (hn : Tendsto N l atTop) :
    ∀ᶠ i in l, ∀ j ∈ Modular.window (S i) origin, 1 ≤ (S i).base normalization j := by
  have hr : Tendsto (fun i => (N i:ℝ)/N i) l (𝓝 1) :=
    tendsto_const_nhds.congr fun i => (div_self (by exact_mod_cast NeZero.ne (N i))).symm
  have hp : 0 < exp (2*π/15)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  filter_upwards [window_power origin S hn hr one_pos hp] with i hi
  intro j hj
  specialize hi j hj
  rw [origin_rate,one_mul,neg_neg] at hi
  by_contra! hh
  have hx := pow_lt_one₀ ((S i).base_nonneg normalization j) hh (NeZero.ne (N i))
  linarith [(abs_le.mp hi).1]

theorem low_phase {n j : ℕ} [NeZero n] (S : RowSpectrum Colour n) {a : Label}
    (hj : 0 < j) (h : (j:ℝ)/n * |a.momentum| ≤ 1/2)
    {i k : Fin n → Colour} (hi : i ∈ Modular.window S origin) (hk : k ∈ Modular.window S a) :
    1/4 ≤ blockWeight j (S.ratio i k) := by
  have h₀ := ((mem_window S origin i).mp hi).2
  have h₁ := ((mem_window S a k).mp hk).2
  rw [origin_momentum] at h₀
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : (S.line k).momentum - (S.line i).momentum = a.momentum/n := by
    rw [eq_div_iff hn,mul_comm,mul_sub,h₁,h₀,sub_zero]
  rw [S.ratio_exp,he]
  apply blockWeight_lower hj
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  convert h using 1
  ring

theorem power_floor {r x : ℝ} {t j : ℕ} (hr : 0 ≤ r) (hx : x ≤ 1) (h : x ≤ r^j)
    (ht : t ≤ j) : x ≤ r^t := by
  rcases le_total r 1 with h₁|h₁
  · exact h.trans (pow_le_pow_of_le_one hr h₁ ht)
  exact hx.trans (one_le_pow₀ h₁)

theorem marked_lower {n j : ℕ} [NeZero n] (S : RowSpectrum Colour n)
    (f : Colour → ℝ) (hj : 0 < j)
    {i k : Fin n → Colour} (hi : 1 ≤ S.base normalization i)
    (hh : 1/4 ≤ blockWeight j (S.ratio i k)) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hk : y/2 ≤ S.base normalization k ^ j) :
    (1/8:ℝ) * y * ‖S.spin f i k‖^2 ≤ S.pairBlock normalization f j n i k := by
  let : NeZero j := ⟨hj.ne'⟩
  have h (t s : ℕ) (ht : t < j) :
      (1/8:ℝ) * y * ‖S.spin f i k‖^2 ≤
      S.base normalization i^s * S.base normalization k^t * ‖S.entry (Heat.sample j f) i k‖^2 := by
    rw [S.sample_norm,← blockWeight]
    have h₁ := power_floor (S.base_nonneg normalization k) (by linarith : y/2 ≤ 1) hk ht.le
    calc
      _ = 1 * (y/2) * (1/4 * ‖S.spin f i k‖^2) := by ring
      _ ≤ _ := by
        have := S.base_nonneg normalization i
        have := S.base_nonneg normalization k
        have := one_le_pow₀ (n := s) hi
        gcongr
  rw [pairBlock,Heat.window]
  refine le_trans (Heat.intervalMean_const (j := j) _).symm.le ?_
  refine Heat.intervalMean_mono fun a => ?_
  refine le_trans (Heat.intervalMean_const (j := j) _).symm.le ?_
  exact Heat.intervalMean_mono fun b => h _ _ (Heat.distance_lt a b)

theorem window_marked (S : ∀ i, RowSpectrum Colour (N i))
    (hn : Tendsto N l atTop) (hj : Tendsto (fun i => (J i:ℝ)/N i) l (𝓝 z))
    (hz : 0 < z) (a : Label) (ha : z * |a.momentum| < 1/2) :
    ∀ᶠ i in l, ∀ b ∈ Modular.window (S i) origin, ∀ k ∈ Modular.window (S i) a,
      (1/8:ℝ)*exp (-(2*(8*π*z))*energy a)*‖(S i).spin f b k‖^2 ≤
        (S i).pairBlock normalization f (J i) (N i) b k := by
  let y := exp (-(2*(8*π*z))*energy a)
  have hy : 0 < y := exp_pos _
  have hy' : y ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp only [neg_nonpos];positivity) (energy_nonneg a))
  have hl : y ≤ exp (-(z*a.rate)) := by
    apply exp_le_exp.mpr
    have he := mul_nonneg (show 0 ≤ π*z by positivity) (energy_nonneg a)
    have hr : a.rate = 2*π*energy a - 2*π/15 := by
      rw [energy,mul_div_cancel₀ _ (by positivity)]
      ring
    rw [hr]
    linarith [show 0 < π*z by positivity]
  filter_upwards [window_power a S hn hj hz (half_pos hy), vacuum_base_one S hn,
    (hj.mul_const |a.momentum|).eventually (gt_mem_nhds ha),
    hj.eventually (lt_mem_nhds hz)] with i hi hb hφ hp
  intro b h₁ k h₂
  have hj₀ : 0 < J i := by
    by_contra! h'
    change 0 < (J i:ℝ)/N i at hp
    simp [Nat.eq_zero_of_le_zero h'] at hp
  refine marked_lower _ _ hj₀ (hb b h₁) (low_phase _ hj₀ hφ.le h₁ h₂) hy.le hy' ?_
  linarith [(abs_le.mp (hi k h₂)).1]

end Quench.Potts.Three.Magnetic
end
