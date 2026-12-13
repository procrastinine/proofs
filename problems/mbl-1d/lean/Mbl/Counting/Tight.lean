module

public import Mbl.Counting.OneCut

/-!
# A positive fraction of bounded correction costs

We pass first to the thermodynamic limit, then to long observation
windows at each fixed range, then to increasing ranges. The resulting
mass is at least the fraction of samples admitting a bounded correction
on a subsequence of volumes. If this mass can only be zero or one, any
positive fraction is enough to retain a single spin.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Retention

open Filter Topology MeasureTheory

universe u

variable {I V : Type*} {l : Filter I} [l.NeBot] {v : Filter V}
    {M : I → ℝ} {p : I → ℝ → ℝ} {g : ℝ → ℝ}
    {q : V → ℝ} {f : V → I → ℝ → ℝ} {a b d σ D m : ℝ}

/-- A fixed fraction of low-cost samples survives in the limiting law,
up to the probability of exceeding the chosen range. -/
theorem correction_in_range (hσ : 0 < σ) (hq : ∃ᶠ j in v, b ≤ q j)
    (hex : ∀ j i, Nonempty (CostLaw d σ (q j) (f j i)))
    (hvol : ∀ᶠ i in l, ∀ R, 0 < R → Tendsto (fun j => f j i R) v (𝓝 (p i R)))
    (hg : ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 (g R)))
    {R : ℝ} (hR : 0 < R) :
    b - 4*d^2/(σ^2*R^2) ≤ g R := by
  refine ge_of_tendsto (hg R hR) (hvol.mono fun i hi => ?_)
  exact ge_of_tendsto_of_frequently (hi R hR) (hq.mono fun j hj =>
    (sub_le_sub hj (le_refl _)).trans ((hex j i).some.lower hσ hR))

/-- After increasing the range, the limiting mass is at least the entire
fraction of samples. No assumption of a zero-one law is needed here. -/
theorem correction_mass (hσ : 0 < σ) (hq : ∃ᶠ j in v, b ≤ q j)
    (hex : ∀ j i, Nonempty (CostLaw d σ (q j) (f j i)))
    (hvol : ∀ᶠ i in l, ∀ R, 0 < R → Tendsto (fun j => f j i R) v (𝓝 (p i R)))
    (hg : ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 (g R)))
    (ha : Tendsto g atTop (𝓝 a)) : b ≤ a := by
  have he : Tendsto (fun R : ℝ => 4*d^2/(σ^2*R^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop (by positivity))
  have hb := (tendsto_const_nhds (x := b)).sub he
  rw [sub_zero] at hb
  exact le_of_tendsto_of_tendsto hb ha ((eventually_gt_atTop 0).mono fun R hR =>
    correction_in_range hσ hq hex hvol hg hR)

omit [l.NeBot] in
/-- Choose a single range once and for all late observation windows. -/
theorem large_fixed_range
    (hg : ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 (g R)))
    (ha : Tendsto g atTop (𝓝 a)) (hb : b < a) :
    ∃ R : ℝ, 0 < R ∧ b < g R ∧ ∀ᶠ i in l, b ≤ p i R := by
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (ha.eventually_const_lt hb)).exists
  exact ⟨R,hR,h,((hg R hR).eventually_const_lt h).mono fun _ hi => hi.le⟩

/-- When the entire probability stays at finite transfer, a fixed range
contains at least three quarters of the probability at all late windows. -/
theorem record_of_tight (hD : 0 ≤ D) (hD2 : 2 ≤ D^2)
    (hg : ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 (g R)))
    (ha : Tendsto g atTop (𝓝 1))
    (hw : ∀ᶠ i in l, Window.{u} D (p i) (M i)) (hM : Tendsto M l (𝓝 m)) :
    (∃ R : ℝ, 0 < R ∧ 3/4 < g R ∧ ∀ᶠ i in l, 3/4 ≤ p i R) ∧ 0 < m := by
  obtain ⟨R,hR,hgR,hp⟩ := large_fixed_range hg ha (by norm_num : (3:ℝ)/4 < 1)
  refine ⟨⟨R,hR,hgR,hp⟩, record hD hD2 hR.le (by norm_num : (0:ℝ) < 1/4) hw hM ?_⟩
  simpa only [show (1:ℝ)/2 + 1/4 = 3/4 by norm_num] using hp.frequently

/-- Under the dichotomy for the mass left at finite transfer, even an
arbitrarily small positive fraction of bounded-cost samples suffices.
Only the lower bound on that fraction needs to recur in volume. -/
theorem spin_of_positive_fraction (hD : 0 ≤ D) (hD2 : 2 ≤ D^2)
    (hb : 0 < b) (hσ : 0 < σ) (hq : ∃ᶠ j in v, b ≤ q j)
    (hex : ∀ j i, Nonempty (CostLaw d σ (q j) (f j i)))
    (hvol : ∀ᶠ i in l, ∀ R, 0 < R → Tendsto (fun j => f j i R) v (𝓝 (p i R)))
    (hg : ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 (g R)))
    (ha : Tendsto g atTop (𝓝 a)) (h01 : a = 0 ∨ a = 1)
    (hw : ∀ᶠ i in l, Window.{u} D (p i) (M i)) (hM : Tendsto M l (𝓝 m)) :
    a = 1 ∧ (∃ R : ℝ, 0 < R ∧ 3/4 < g R ∧ ∀ᶠ i in l, 3/4 ≤ p i R) ∧ 0 < m := by
  have hpos := hb.trans_le (correction_mass hσ hq hex hvol hg ha)
  have hone := h01.resolve_left hpos.ne'
  exact ⟨hone, record_of_tight hD hD2 hg (hone ▸ ha) hw hM⟩


/-- If a spin loses its memory, the dichotomy forces all the probability
to leave each fixed range. The limit at a fixed range is bounded by the
total limiting mass because the ranges are nested. -/
theorem spin_loss_escapes (hD : 0 ≤ D) (hD2 : 2 ≤ D^2)
    (hg : ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 (g R)))
    (ha : Tendsto g atTop (𝓝 a)) (h01 : a = 0 ∨ a = 1)
    (hw : ∀ᶠ i in l, Window.{u} D (p i) (M i)) (hM : Tendsto M l (𝓝 0)) :
    a = 0 ∧ ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 0) := by
  have hz : a = 0 := h01.resolve_right fun hone =>
    lt_irrefl (0:ℝ) (record_of_tight hD hD2 hg (hone ▸ ha) hw hM).2
  refine ⟨hz, fun R hR => ?_⟩
  have h0 : 0 ≤ g R := by
    refine ge_of_tendsto (hg R hR) (hw.mono fun i hi => ?_)
    obtain ⟨e⟩ := hi 1 1 one_pos one_pos
    let _ := e.meas
    rw [← e.stationary 0 R]
    exact measureReal_nonneg
  have hb : g R ≤ a := by
    refine ge_of_tendsto ha ((eventually_ge_atTop R).mono fun S hS => ?_)
    refine le_of_tendsto_of_tendsto (hg R hR) (hg S (hR.trans_le hS))
      (hw.mono fun i hi => ?_)
    obtain ⟨e⟩ := hi 1 1 one_pos one_pos
    let _ := e.meas
    let _ := e.prob
    change p i R ≤ p i S
    rw [← e.stationary 0 R, ← e.stationary 0 S]
    exact measureReal_mono (fun _ h => le_trans h hS)
  have he : g R = 0 := le_antisymm (hb.trans_eq hz) h0
  exact he ▸ hg R hR

/-- For any fixed finite d, the probability of a correction of cost
at most d tends to zero in volume if the single-spin memory vanishes.
Apply this with q equal to that event probability. -/
theorem cost_diverges (hD : 0 ≤ D) (hD2 : 2 ≤ D^2) (hσ : 0 < σ)
    (hq : ∀ᶠ j in v, 0 ≤ q j)
    (hex : ∀ j i, Nonempty (CostLaw d σ (q j) (f j i)))
    (hvol : ∀ᶠ i in l, ∀ R, 0 < R → Tendsto (fun j => f j i R) v (𝓝 (p i R)))
    (hg : ∀ R, 0 < R → Tendsto (fun i => p i R) l (𝓝 (g R)))
    (ha : Tendsto g atTop (𝓝 a)) (h01 : a = 0 ∨ a = 1)
    (hw : ∀ᶠ i in l, Window.{u} D (p i) (M i)) (hM : Tendsto M l (𝓝 0)) :
    Tendsto q v (𝓝 0) := by
  have hz := (spin_loss_escapes hD hD2 hg ha h01 hw hM).1
  refine tendsto_order.mpr ⟨fun y hy => hq.mono fun _ hj => hy.trans_le hj, ?_⟩
  intro y hy
  have hn : ¬ ∃ᶠ j in v, y ≤ q j := fun h =>
    hy.not_ge ((correction_mass hσ h hex hvol hg ha).trans_eq hz)
  exact (not_frequently.mp hn).mono fun _ h => lt_of_not_ge h

end Mbl.Counting.Retention
