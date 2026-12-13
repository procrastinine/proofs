module

public import Quench.Potts.Rectangles.TiltMarks
public import Quench.Three.Spin.PairCells
public import Quench.Three.Characters.Mass

/-!
# A pair of tilted transfer powers on fixed spectral windows

The spins have the same matrix elements for every tilt because all
transfer matrices act on the same eigenbasis. At fixed scaled
displacement the limiting phases only use the integer momenta.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {n m : ℕ} (S : RowSpectrum Colour n) [NeZero n] [NeZero m]
  (f : Colour → ℝ) (A : ℝ)

def tiltedSignal (w : ℝ) (s t k : ℕ) (q : PairIndex n) :=
  atom S f A q •
    ((↑(S.tiltBase normalization w q.1 ^ s * S.tiltBase normalization w q.2 ^ t) : ℂ) *
      star (S.ratio q.1 q.2 ^ k))

theorem tilted_norm {A : ℝ} (hA : 0 < A) (w : ℝ) (s t k : ℕ) (q : PairIndex n) :
    ‖tiltedSignal S f A w s t k q‖ =
      atom S f A q * (S.tiltBase normalization w q.1 ^ s * S.tiltBase normalization w q.2 ^ t) := by
  rw [tiltedSignal,norm_smul,norm_mul,norm_star,norm_pow,S.ratio_norm,one_pow,mul_one,
    Complex.norm_of_nonneg (mul_nonneg (pow_nonneg (S.tilt_nonneg _ _ _) _)
      (pow_nonneg (S.tilt_nonneg _ _ _) _)), Real.norm_of_nonneg (show 0 ≤ atom S f A q from
      div_nonneg (sq_nonneg _) hA.le)]

theorem tilted_sum (ho : S.Orthonormal) (w : ℝ) (t : Fin m) (p : Fin n) :
    ∑ q, tiltedSignal S f A w (m-t.val) t.val p.val q =
      twoMarks (markMatrix Colour normalization n w) (fun c => (f c : ℂ))
        (fun c => (f c : ℂ)) t p / (A:ℂ) := by
  rw [ho.marked_expansion calibrated,Fintype.sum_prod_type,Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun b _ => ?_
  simp only [tiltedSignal,atom,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul]
  ring

def tiltedWave (x y θ w : ℝ) (p : Label × Label) :=
  (↑(p.1.weight x w * p.2.weight y w) : ℂ) *
    Complex.exp ((θ:ℂ) * Complex.I * ((p.1.spin:ℂ)-p.2.spin))

section Limits

variable {ι : Type*} {l : Filter ι} {N s t k : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {A : ι → ℝ} {f : Colour → ℝ}
  {x y θ w : ℝ} {W : Weights}

omit [∀ i, NeZero (N i)] in
theorem window_tilt {a : Label} {q : ∀ i, Fin (N i) → Colour}
    (hn : Tendsto N l atTop) (hw : |sinh (π*w)| ≤ 1/4)
    (hs : Tendsto (fun i => (s i:ℝ)/N i) l (𝓝 x)) (hx : 0 < x)
    (hq : ∀ i, q i ∈ Modular.window (S i) a) :
    Tendsto (fun i => (S i).tiltBase normalization w (q i) ^ s i) l (𝓝 (a.weight x w)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  filter_upwards [hn.eventually (term_approx x w a he),calibrated.tilt_powers hn hx hs hw he]
    with i hi hm
  have h₁ := hi (S i) (q i) (hq i)
  have h₂ := hm ((S i).line (q i))
  have ht : (N i:ℝ)*((S i).line (q i)).tiltedRate normalization w =
      cosh (π*w) * (S i).scaled normalization (q i) +
        sinh (π*w) * ((N i:ℝ) * ((S i).line (q i)).momentum) := by
    unfold RowLine.tiltedRate RowSpectrum.scaled
    ring
  rw [ht] at h₂
  rw [Real.dist_eq]
  change |(S i).tiltBase normalization w (q i) ^ s i - Modular.term (S i) x w (q i)| ≤ _ at h₂
  exact (abs_sub_le _ (Modular.term (S i) x w (q i)) _).trans_lt (by linarith)

theorem HasTable.tilted_limit (h : HasTable l S f A W) (hA : ∀ᶠ i in l, 0 < A i)
    (hn : Tendsto N l atTop) (hw : |sinh (π*w)| ≤ 1/4)
    (hs : Tendsto (fun i => (s i:ℝ)/N i) l (𝓝 x)) (hx : 0 < x)
    (ht : Tendsto (fun i => (t i:ℝ)/N i) l (𝓝 y)) (hy : 0 < y)
    (hk : Tendsto (fun i => (k i:ℝ)/N i) l (𝓝 (θ/(2*π)))) (p : Label × Label) :
    Tendsto (fun i => ∑ q ∈ cell (S i) p, tiltedSignal (S i) f (A i) w (s i) (t i) (k i) q) l
      (𝓝 ((W p:ℂ) * tiltedWave x y θ w p)) := by
  let F := fun i => cell (S i) p
  have hf := fibres_fst l F
  have hd := window_tilt (S := fun a : Fibres F => S a.1)
    (q := fun a => a.2.val.1) (a := p.1) (hn.comp hf) hw (hs.comp hf) hx
    (fun a => (mem_product.mp a.2.property).1)
  have hd' := window_tilt (S := fun a : Fibres F => S a.1)
    (q := fun a => a.2.val.2) (a := p.2) (hn.comp hf) hw (ht.comp hf) hy
    (fun a => (mem_product.mp a.2.property).2)
  have he := window_phase_limit (S := fun a : Fibres F => S a.1)
    (x := fun a => a.2.val.1) (y := fun a => a.2.val.2) (a := p.1) (b := p.2)
    (hk.comp hf) (fun a => (mem_product.mp a.2.property).1)
    (fun a => (mem_product.mp a.2.property).2)
  have hb := fibres_limit (s := F) (fun i => atom (S i) f (A i))
    (fun i q => (↑((S i).tiltBase normalization w q.1 ^ s i *
      (S i).tiltBase normalization w q.2 ^ t i) : ℂ) * star ((S i).ratio q.1 q.2 ^ k i))
    (hA.mono fun _ hi _ _ => div_nonneg (sq_nonneg _) hi.le) (h.atom_limit p)
    (((Complex.continuous_ofReal.tendsto _).comp (hd.mul hd')).mul he)
  rw [Complex.real_smul] at hb
  exact hb

end Limits

end Quench.Potts.Three.Magnetic
