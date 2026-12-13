module

public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Scaling dimensions from short pairs

All distances are in logarithmic coordinates. The convergence filter
allows the ratio of distances to vary with the size. An estimate of
the error in replacing two spins by a bond will be used twice with
the *same short pair*, at two different observation scales.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Scales

/-- The observation scale tends to infinity and the displacement
tends to a prescribed value. -/
def scales (t : ℝ) : Filter (ℝ × ℝ) := (atTop : Filter ℝ) ×ˢ 𝓝 t

instance (t : ℝ) : (scales t).NeBot := by unfold scales; infer_instance

/-- Logarithmic ratios at arbitrary approximating displacements. -/
def Increment (g : ℝ → ℝ) (t a : ℝ) : Prop :=
  Tendsto (fun z : ℝ × ℝ ↦ g (z.1 + z.2) - g z.1) (scales t) (𝓝 a)

theorem Increment.move {g : ℝ → ℝ} {t a : ℝ} (hg : Increment g t a)
    {ι : Type*} {l : Filter ι} {s u : ι → ℝ} (hs : Tendsto s l atTop)
    (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i ↦ g (s i + u i) - g (s i)) l (𝓝 a) :=
  Tendsto.comp hg (hs.prodMk hu)

theorem Increment.fixed {g : ℝ → ℝ} {t a : ℝ} (hg : Increment g t a) :
    Tendsto (fun x ↦ g (x + t) - g x) atTop (𝓝 a) :=
  hg.move tendsto_id tendsto_const_nhds

/-- The approximant for a given accuracy may have its own limit.
In particular we do not ask for any limiting expansion at short distances. -/
theorem limit_of_approximation {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (u : ι → ℝ) (b : ℝ), Tendsto u l (𝓝 b) ∧
                       ∀ᶠ i in l, |f i - u i| ≤ ε) :
    ∃ a, Tendsto f l (𝓝 a) := by
  change ∃ a, l.map f ≤ 𝓝 a
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨u,b,hu,hf⟩ := h (ε / 4) (by positivity)
  have hb : ∀ᶠ x in l.map f, dist x b < ε / 2 := by
    rw [eventually_map]
    filter_upwards [hf, Metric.tendsto_nhds.mp hu (ε / 4) (by positivity)] with i hi hi'
    have hf' : dist (f i) (u i) ≤ ε / 4 := by rwa [Real.dist_eq]
    exact (dist_triangle (f i) (u i) b).trans_lt (by linarith)
  refine ⟨{x | dist x b < ε / 2},hb,fun x hx y hy ↦ ?_⟩
  change dist x b < ε / 2 at hx
  change dist y b < ε / 2 at hy
  apply (dist_triangle x b y).trans_lt
  rw [dist_comm b y]
  linarith

theorem increments_continuous {g d : ℝ → ℝ} (h : ∀ t, Increment g t (d t)) :
    Continuous d := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P,hP,Q,hQ,hclose⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h t) (ε / 2) (by positivity))
  filter_upwards [hQ] with u hu
  obtain ⟨x,hx,hx'⟩ := (hP.and (Metric.tendsto_nhds.mp (h u).fixed
    (ε / 2) (by positivity))).exists
  apply (dist_triangle (d u) (g (x+u) - g x) (d t)).trans_lt
  rw [dist_comm (d u)]
  have hx'' : dist (g (x+u) - g x) (d t) < ε / 2 := hclose hx hu
  change dist (g (x+u) - g x) (d u) < ε / 2 at hx'
  linarith

/-- Multiplicativity and continuity of the limiting scale ratios
are conclusions. They do not require monotone lattice correlations. -/
theorem increments_linear {g d : ℝ → ℝ} (h : ∀ t, Increment g t (d t)) :
    ∀ t, d t = d 1 * t := by
  have hd (s t : ℝ) : d (s+t) = d s + d t := by
    have hx := (h t).move (s := fun x : ℝ ↦ x+s) (u := fun _ : ℝ ↦ t)
        (tendsto_id.atTop_add tendsto_const_nhds) tendsto_const_nhds
    apply tendsto_nhds_unique (h (s+t)).fixed
    apply ((h s).fixed.add hx).congr'
    filter_upwards with x
    rw [add_assoc x s t]
    ring
  let D : ℝ →+ ℝ := ⟨⟨d,by have := hd 0 0; simpa using this.symm⟩,hd⟩
  intro t
  have H := map_real_smul D (increments_continuous h) t (1 : ℝ)
  simpa only [smul_eq_mul, mul_one, one_mul, D, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    mul_comm t] using H

end Quench.Scales
end
