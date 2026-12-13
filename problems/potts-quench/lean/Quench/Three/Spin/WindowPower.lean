module

public import Quench.Potts.Marks.Tails
public import Quench.Three.Spin.TableLimit
public import Quench.Potts.Marks.Packing

/-!
# Transfer eigenvalues and translation phases in a fixed window

At any positive aspect ratio the rescaled energy of each window
determines the limiting bare transfer power. The angular phase is
already exact, because the window fixes the physical momentum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral RowSpectrum Modular

variable {ι : Type*} {l : Filter ι} {n k : ι → ℕ}
  {z ε θ : ℝ} {a b : Label} {S : ∀ i, RowSpectrum Colour (n i)}
  {x y : ∀ i, Fin (n i) → Colour}

theorem window_rate (hn : Tendsto n l atTop)
    (h : ∀ i, x i ∈ Modular.window (S i) a) :
    Tendsto (fun i => (S i).scaled normalization (x i)) l (𝓝 a.rate) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hn.eventually (a.matching_near (half_pos hδ))] with i hi
  rw [Real.dist_eq]
  exact (hi _ ((mem_window _ _ _).mp (h i))).trans_lt (by linarith)

theorem window_power (a : Label) (S : ∀ i, RowSpectrum Colour (n i))
    (hn : Tendsto n l atTop)
    (ht : Tendsto (fun i => (k i:ℝ)/n i) l (𝓝 z)) (hz : 0 < z) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ j ∈ Modular.window (S i) a,
      |(S i).base normalization j ^ k i - exp (-(z * a.rate))| ≤ ε := by
  let s := fun i => Modular.window (S i) a
  let S' := fun p : Fibres s => S p.1
  let x := fun p : Fibres s => p.2.val
  have hp := fibres_fst l s
  have hd := window_rate (S := S') (x := x) (a := a) (hn.comp hp) (fun i => i.2.property)
  have hs := calibrated.base_limit (hn.comp hp) (ht.comp hp) hz hd
  apply fibres_eventually (s := s)
  filter_upwards [Metric.tendsto_nhds.mp hs _ hε] with p h
  rw [Real.dist_eq] at h
  exact h.le

theorem window_phase {m : ℕ} [NeZero m] (T : RowSpectrum Colour m) (j : ℕ)
    {u v : Fin m → Colour} (hu : u ∈ Modular.window T a) (hv : v ∈ Modular.window T b) :
    star (T.ratio u v^j) =
      Complex.exp (↑((j:ℝ)/m * (a.momentum-b.momentum)) * Complex.I) := by
  rw [← ((mem_window _ _ _).mp hu).2, ← ((mem_window _ _ _).mp hv).2,
    ratio_exp,← Complex.exp_nat_mul,Complex.star_def,← Complex.exp_conj]
  simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  ring

theorem window_phase_limit [∀ i, NeZero (n i)]
    (hk : Tendsto (fun i => (k i:ℝ)/n i) l (𝓝 (θ/(2*π))))
    (hx : ∀ i, x i ∈ Modular.window (S i) a) (hy : ∀ i, y i ∈ Modular.window (S i) b) :
    Tendsto (fun i => star ((S i).ratio (x i) (y i) ^ k i)) l
      (𝓝 (Complex.exp ((θ:ℂ) * Complex.I * ((a.spin:ℂ) - b.spin)))) := by
  have ht := hk.mul_const (a.momentum-b.momentum)
  have he : (↑(θ/(2*π) * (a.momentum-b.momentum)) : ℂ) * Complex.I =
      (θ:ℂ) * Complex.I * ((a.spin:ℂ)-b.spin) := by
    rw [Label.momentum,Label.momentum]
    push_cast
    have hπ := Real.pi_pos
    field_simp
  rw [← he]
  refine (Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.tendsto _).comp ht).mul_const Complex.I)).congr ?_
  exact fun i => (window_phase (S i) _ (hx i) (hy i)).symm

end Quench.Potts.Three.Magnetic
