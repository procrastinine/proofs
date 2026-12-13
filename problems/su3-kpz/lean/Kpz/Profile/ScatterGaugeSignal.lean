import Kpz.Profile.ScatterGaugeDifference

/-!
# A grid test for a travelling Fourier component

A displacement of half a period reverses the sign of a pure wave.
Repeated normalised differences preserve its amplitude and do not
increase the error from a finite spectral window.
-/

noncomputable section
open Real Set Filter
open scoped Topology

namespace Kpz.Profile.Gauge

variable {a x K C R A : ℝ} {f : ℝ → ℝ} {m : ℕ}

/-- Recovery of the signed amplitude from finitely many samples. -/
theorem delta_alternate (hf : ∀ i : ℕ, i ≤ m → |f (x+i*a)-(-1)^i*A| ≤ K) :
    |delta a m f x-A| ≤ K := by
  induction m generalizing x A with
  | zero => simpa [delta] using hf 0 le_rfl
  | succ m ih =>
    have h₁ := ih (x := x) (A := A) fun i hi => hf i (by omega)
    have h₂ := ih (x := x+a) (A := -A) (by
      intro i hi
      rw [show x+a+i*a=x+((i+1:ℕ):ℝ)*a by push_cast;ring,
        show (-1:ℝ)^i*(-A)=(-1)^(i+1)*A by ring]
      exact hf _ (by omega))
    let F := delta a m f
    rw [delta,show (F x-F (x+a))/2 - A = ((F x-A) - (F (x+a)- -A))/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h₁,h₂,abs_sub (F x-A) (F (x+a)- -A)]

lemma delta_tendsto {ι : Type*} {l : Filter ι} {b : ι → ℝ → ℝ}
    (hf : ∀ i : ℕ, i ≤ m → Tendsto (fun j => b j (x+i*a)) l (𝓝 (f (x+i*a)))) :
    Tendsto (fun j => delta a m (b j) x) l (𝓝 (delta a m f x)) := by
  induction m generalizing x with
  | zero => simpa [delta] using hf 0 le_rfl
  | succ m ih =>
    have h₁ := ih (x := x) fun i hi => hf i (by omega)
    have h₂ := ih (x := x+a) (by
      intro i hi
      rw [show x+a+i*a=x+((i+1:ℕ):ℝ)*a by push_cast;ring]
      exact hf _ (by omega))
    exact (h₁.sub h₂).div_const _

/-- A pointwise limit is enough. No control of derivatives of the
limiting function is required. -/
theorem signal_bound {ι : Type*} {l : Filter ι} [NeBot l] {b : ι → ℝ → ℝ}
    (hc : 0 ≤ C) (hr : 0 < R) (ha : 0 < a) (har : a*R ≤ 1)
    (hma : m*a ≤ 1) (hb : ∀ᶠ j in l, Controlled R C (Icc 0 1) m (b j))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun j => b j t) l (𝓝 (f t)))
    (he : ∀ i : ℕ, i ≤ m → |f (i*a)-(-1)^i*A| ≤ K) :
    |A| ≤ K + C * ((a*R)^m+a/R) := by
  have h := delta_alternate (x := 0) (a := a) (m := m) (f := f) (A := A)
    (K := K) (by simpa using he)
  have ht := delta_tendsto (m := m) (x := 0) (a := a) (f := f) (l := l) (b := b) (by
    intro i hi
    apply hf
    rw [zero_add]
    exact ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ m)
      ha.le).trans hma⟩)
  have hd : |delta a m f 0| ≤ C * ((a*R)^m+a/R) := by
    apply le_of_tendsto ht.abs
    filter_upwards [hb] with j hj
    exact hj.delta_bound hc hr ha har (Icc_subset_Icc le_rfl (by simpa using hma))
  rw [abs_le] at h hd ⊢
  constructor <;> linarith

end Kpz.Profile.Gauge
