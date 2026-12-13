import Kpz.Profile.WaveSquareRecenter
import Kpz.Profile.WaveSquareRebase

/-!
# Limiting moments after a real affine change

At a single label the phase difference is the new argument times
the rescaled width to first order. Therefore all the mixed moments
are those at the squared dilation times the old duration.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter Kpz.Lax
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n m : ℕ} [NeZero n] {b t q : ℝ}

namespace OrbitWord

variable {ι : Type} [Fintype ι]

theorem center {L : List ι} (hl : L.Nodup) (e : Bool)
    (a : ι → Fin m → ℂ) (v : ι → ℂ) (hv : ∀ i ∈ L, conj (v i) = -v i)
    (F : (Fin m → SquareMatrix n) → ℂ) (hc : Continuous F) :
    (∫ p, F (fun k => adjust e (path L a p k) (run L v p)) ∂ArrayLaw n ι) =
      ∫ p, F (path L (shift a v) p) ∂ArrayLaw n ι := by
  cases e
  · exact left hl hv F hc
  exact right hl hv F hc

omit [NeZero n] in
lemma mixed_test (w : Fin m → Bool) (x y : Cfg n m) :
    Continuous (fun A : Fin m → SquareMatrix n =>
      ∏ k, Word.signed (w k) (A k (x k) (y k))) := by
  apply continuous_finsetProd
  intro k _
  have hh := (continuous_apply (A := fun _ : Fin m => SquareMatrix n) k).matrix_elem (x k) (y k)
  by_cases he : w k = true
  · simp only [Word.signed,he,ite_true]
    exact Complex.continuous_conj.comp hh
  simpa [Word.signed,he] using hh

end OrbitWord

namespace Rail

def offset (q : ℝ) (e : Bool) (v r : ℝ) (z : ℂ) :=
  (direction v r (affine q e z) - direction v r (base q e)) / Disk.dilation q e

lemma exact_offset (hq : 0 < q) (e : Bool) (v r : ℝ) (z : ℂ) :
    (((Disk.dilation q e * r:ℝ):ℂ) * offset q e v r z) =
      angle v r (affine q e z) - angle v r (base q e) := by
  have hp := Complex.ofReal_ne_zero.mpr (Disk.dilation_pos hq e).ne'
  rw [offset,Complex.ofReal_mul,← exact_angle,← exact_angle]
  field_simp

lemma at_zero (hq : 0 < q) (e : Bool) (z : ℂ) :
    offset q e 0 0 z = Complex.I * z := by
  have hp := Complex.ofReal_ne_zero.mpr (Disk.dilation_pos hq e).ne'
  rw [offset,direction_zero,direction_zero,affine]
  field_simp
  ring

variable {σ : ℕ → Type} {s : ∀ j, σ j → RowLabel} {L : ∀ j, List (σ j)}

lemma Shrinks.offsets (h : Shrinks s b L) (hq : 0 < q) (e : Bool) (z : Fin m → ℂ) :
    ∀ U ∈ 𝓝 ((fun k => Complex.I*z k),(0:ℂ)),
      ∀ᶠ j in atTop, ∀ i ∈ L j,
        ((fun k => offset q e ((s j i).v-b) (s j i).r (z k)),
          ((Disk.dilation q e * (s j i).r:ℝ):ℂ)) ∈ U := by
  let f := fun p : ℝ × ℝ =>
    ((fun k => offset q e p.1 p.2 (z k)),((Disk.dilation q e * p.2:ℝ):ℂ))
  have hc : ContinuousAt f (0,0) := by
    have hd (a : ℂ) : ContinuousAt (fun p : ℝ × ℝ => direction p.1 p.2 a) (0,0) :=
      (direction_continuous a).comp
        (f := fun p : ℝ × ℝ => (p,a)) (continuous_id.prodMk continuous_const).continuousAt
    refine ContinuousAt.prodMk (continuousAt_pi.mpr fun k => ?_)
      (continuousAt_const.mul continuousAt_snd).ofReal
    exact ((hd _).sub (hd _)).div_const _
  have ht : Tendsto f (𝓝 (0,0)) (𝓝 ((fun k => Complex.I*z k),(0:ℂ))) := by
    simpa [f,at_zero hq] using hc.tendsto
  exact fun _ hU => h.local _ (ht hU)

lemma scaled_time {ι : Type} (L : List ι) (s : ι → RowLabel) (r : ℝ) :
    Increments.elapsed L (fun i => (r * (s i).r)^2) =
      r^2 * Increments.elapsed L (fun i => (s i).r^2) := by
  induction L with
  | nil => simp [Increments.elapsed]
  | cons i L ih =>
    change (r*(s i).r)^2 + Increments.elapsed L (fun i => (r * (s i).r)^2) =
      r^2 * ((s i).r^2 + Increments.elapsed L (fun i => (s i).r^2))
    rw [ih,mul_pow,mul_add]

theorem Shrinks.recenter [∀ j, Fintype (σ j)] (h : Shrinks s b L) (hl : ∀ j, (L j).Nodup)
    (ht : ∀ j, duration n (s j) (L j) = t) (hq : 0 < q) (e : Bool)
    (w : Fin m → Bool) (z : Fin m → ℂ) (a c : Cfg n m) :
    Tendsto (fun j => ∫ p, ∏ k, Word.signed (w k)
        (adjust e (path (s j) b (L j) p (affine q e (z k)))
          (path (s j) b (L j) p (base q e)) (a k) (c k)) ∂ArrayLaw n (σ j))
      atTop (𝓝 (Word.limiting n w (fun k => Complex.I*z k)
        (((n:ℝ)+1)*(Disk.dilation q e ^ 2 * t)) a c)) := by
  have hT (j) : Increments.elapsed (L j) (fun i => (Disk.dilation q e * (s j i).r)^2) =
      ((n:ℝ)+1)*(Disk.dilation q e ^ 2 * t) := by
    rw [scaled_time,time n (s j) (L j),ht,mul_left_comm]
  apply Tendsto.congr' _ (Word.mixed (r := fun j i => Disk.dilation q e * (s j i).r)
    (v := fun j i k => offset q e ((s j i).v-b) (s j i).r (z k))
    hl hT (h.offsets hq e z) w a c)
  filter_upwards [h.disk ‖(base q e:ℂ)‖] with j hj
  let x := fun i k => angle ((s j i).v-b) (s j i).r (affine q e (z k))
  let y := fun i => angle ((s j i).v-b) (s j i).r (base q e)
  have hy (i) (hi : i ∈ L j) : conj (y i) = -y i := by
    simpa only [y,Complex.conj_ofReal] using
      (hj i hi).conjugate (z := (base q e:ℂ)) le_rfl
  have hh := OrbitWord.center (hl j) e x y hy _ (OrbitWord.mixed_test w a c)
  refine Eq.trans ?_ hh.symm
  simp only [Word.network,OrbitWord.path,OrbitWord.run,OrbitWord.shift,exact_offset hq,x,y]

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
