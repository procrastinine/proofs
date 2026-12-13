module

public import Quench.Three.Vacuum.Limit

/-!
# The physical spin correlation as a limiting trace with phases

For strictly positive propagation lengths, the finite correlation
has a limit determined by the squared spin table. Both signs of the
angle give the same value since each microscopic correlation is real.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular
open scoped ComplexConjugate

variable {ι : Type*} {l : Filter ι} [l.NeBot] {n m : ι → ℕ}
  [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {f : Colour → ℝ}
  {x r θ σ : ℝ} {w : Weights} {t : ∀ i, Fin (m i)} {k : ∀ i, Fin (n i)}

theorem signal_sum {N M : ℕ} [NeZero N] [NeZero M] {T : RowSpectrum Colour N}
    (h : T.Orthonormal) (f : Colour → ℝ) (a : ℝ) (i : Fin M) (p : Fin N) :
    ∑ q, signal T f a (M-i.val) i.val p.val q =
      (↑(correlation normalization f i p / a):ℂ) := by
  rw [Fintype.sum_prod_type,Complex.ofReal_div,h.correlation_expansion calibrated]
  simp only [signal,charge,Complex.ofReal_div,Finset.sum_div,div_mul_eq_mul_div]

theorem series_sign (w : Weights) (s t θ : ℝ) :
    series w s t (↑(-θ:ℝ)) = conj (series w s t θ) := by
  simp only [series,kernel,Complex.conj_tsum,map_mul,map_sub,map_add,map_neg,
    Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,
    map_intCast,Complex.ofReal_neg]
  refine tsum_congr fun p => ?_
  ring_nf

theorem signal_series (w : Weights) (x r θ : ℝ) :
    (∑' p, (w p:ℂ) * bareWave ((2*π*x-r)/(2*π)) (r/(2*π)) θ p) =
      ↑(exp (2*π*x/15)) * series w (↑(2*π*x-r:ℝ)) r θ := by
  rw [series,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [bareWave_eq,sub_add_cancel,mul_left_comm]

theorem HasTable.correlation_limit (h : HasTable l S f A w) (hn : Tendsto n l atTop)
    (ho : ∀ i, (S i).Orthonormal) (hA : ∀ᶠ i in l, 0 < A i)
    (ha : AxisBound l normalization f n A)
    (hm : Tendsto (fun i => (m i:ℝ)/n i) l (𝓝 x))
    (ht : Tendsto (fun i => ((t i).val:ℝ)/n i) l (𝓝 (r/(2*π))))
    (hk : Tendsto (fun i => ((k i).val:ℝ)/n i) l (𝓝 (θ/(2*π))))
    (hr : 0 < r) (hr' : r < 2*π*x) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun i => (↑(correlation normalization f (t i) (k i) / A i):ℂ)) l
      (𝓝 (↑(exp (2*π*x/15)) * series w (↑(2*π*x-r:ℝ)) r (↑(σ*θ:ℝ)))) := by
  have hy : r/(2*π) < x := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hs := arc_sub_limit hm ht hy
  have he := (h.angular_limit hn ho hA ha hs (sub_pos.mpr hy) ht
    (by positivity) hk).2
  rw [show x-r/(2*π) = (2*π*x-r)/(2*π) by field_simp,signal_series] at he
  have hv := he.congr fun i => signal_sum (ho i) f (A i) (t i) (k i)
  rcases hσ with rfl|rfl
  · simpa only [one_mul] using hv
  rw [neg_one_mul,series_sign]
  simpa only [Function.comp_def,map_mul,Complex.conj_ofReal]
    using (Complex.continuous_conj.tendsto _).comp hv

end Quench.Potts.Three.Magnetic
