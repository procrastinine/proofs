module

public import Squeezing.PairFrequencyOneFieldSum

@[expose] public section

/-!
# Limits and derivatives of the finite-field response

The normalization retains the bare density d/N. The derivative
limits hold uniformly on the full field half-line, even on fields
that increase with the volume.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter MeasureTheory Set
open scoped Topology

variable {N t γ W r y : ℝ} {d : ℕ} {f f' : ℝ → ℝ}

theorem U_zero (N : ℝ) (d : ℕ) (γ : ℝ) (hW : 0 < W) (g : ℝ) (ht : 0 < t) :
    U N d γ W g t 0 = mu N d γ W g t := by
  rw [U,field,mu,shift,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hp := freq_pos γ hW j
  rw [add_zero,F,ite_eq_right (sq_pos_of_pos (mul_pos hp ht)).ne',Real.sqrt_sq (mul_pos hp ht).le]
  ring_nf
  field_simp

theorem field_deriv (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (N : ℝ) (d : ℕ) (γ : ℝ) (hW : 0 < W) (g : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    HasDerivAt (field f N d γ W g t) (field f' N d γ W g t y) y := by
  unfold field
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  have hp := freq_pos γ hW j
  have hv := (hasDerivAt_id' y).const_add ((freq d γ W j*t)^2)
  simpa only [Function.comp_def,mul_one] using!
    ((hf ((freq d γ W j*t)^2+y) (by positivity)).comp y hv).const_mul (freq d γ W j*t)

theorem U_deriv (N : ℝ) (d : ℕ) (γ : ℝ) (hW : 0 < W) (g : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    HasDerivAt (U N d γ W g t) (U₁ N d γ W g t y) y :=
  field_deriv (fun _ => F_deriv) N d γ hW g ht hy

theorem U₁_deriv (N : ℝ) (d : ℕ) (γ : ℝ) (hW : 0 < W) (g : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    HasDerivAt (U₁ N d γ W g t) (U₂ N d γ W g t y) y :=
  field_deriv (fun _ => F₁_deriv) N d γ hW g ht hy

theorem field_scale (f : ℝ → ℝ) (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ)
    (hW : 0 < W) (g : ℝ) (ht : 0 < t) (y : ℝ) :
    field f N d γ W g t y / t^(1-γ) =
      scale γ W (d/N) g * sum d (mesh d γ W t) (integrand f γ y) := by
  have he (j : Fin d) : integrand f γ y (right (mesh d γ W t) j.val) =
      (freq d γ W j*t)*f ((freq d γ W j*t)^2+y) := by
    rw [integrand,freq_mesh hγ hW ht]
  simp_rw [field,sum,he]
  rw [scale,mesh,Real.rpow_sub ht,Real.rpow_one,Real.mul_rpow hW.le ht.le]
  field_simp

theorem field_bound {m : ℕ} (h : Controlled f m) (hN : 0 < N) (hd : 0 < d)
    (hγ : 0 < γ) (hu : γ < 2*m+1) (hW : 0 < W) (g : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    |field f N d γ W g t y| ≤
      |scale γ W (d/N) g| * envelopeArea m γ * t^(1-γ) := by
  rw [←div_le_iff₀ (by positivity),←abs_of_pos (by positivity : 0 < t^(1-γ)),
    ←abs_div,field_scale f hN hd hγ hW g ht,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.sum_bound hγ hu hy d (mesh_pos hd γ hW ht)) (abs_nonneg _)

def limit (f : ℝ → ℝ) (γ W r g y : ℝ) := scale γ W r g * γ * fieldIntegral f γ y

variable {Ns ts : ℕ → ℝ} {ds : ℕ → ℕ}

theorem Grid.uniform {m : ℕ} (b : Grid Ns ts ds γ W r) (h : Controlled f m) (hγ : 0 < γ)
    (hu : γ < 2*m+1) (hW : 0 < W) (g : ℝ) :
    TendstoUniformlyOn
      (fun n y => field f (Ns n) (ds n) γ W g (ts n) y / (ts n)^(1-γ))
      (limit f γ W r g) atTop (Ici 0) := by
  let p : Filter (ℕ × ℝ) := atTop ×ˢ 𝓟 (Ici 0)
  have h₁ : Tendsto (fun i : ℕ × ℝ => i.1) p atTop := tendsto_fst
  have h₂ : ∀ᶠ i in p, 0 ≤ i.2 :=
    tendsto_principal.mp (show Tendsto Prod.snd p (𝓟 (Ici 0)) from tendsto_snd)
  have hs := h.scaled_error (d := fun i : ℕ × ℝ => ds i.1) (Y := Prod.snd)
    hγ hu h₂ (h₁.eventually b.mesh_positive) (b.fine.comp h₁)
    (b.wide.comp h₁) ((b.scale_limit g).comp h₁)
  rw [tendstoUniformlyOn_iff_tendsto,tendsto_uniformity_iff_dist_tendsto_zero]
  rw [tendsto_zero_iff_abs_tendsto_zero] at hs
  apply hs.congr'
  filter_upwards [h₁.eventually b.positive] with i hi
  dsimp only [Function.comp_def,limit]
  rw [dist_comm,Real.dist_eq,field_scale f hi.1 hi.2.1 hγ hW g hi.2.2]

theorem response_uniform (hγ : 0 < γ) (hu : γ < 1) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto Ns atTop atTop) (ht : Tendsto ts atTop atTop)
    (hd : Tendsto (fun n => (ds n:ℝ)/Ns n) atTop (𝓝 r))
    (hm : Tendsto (fun n => (ts n)^γ/Ns n) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n y => U (Ns n) (ds n) γ W g (ts n) y / (ts n)^(1-γ))
      (limit F γ W r g) atTop (Ici 0) :=
  (grid hγ hW hr hN ht hd hm).uniform F_control hγ (by norm_num; exact hu) hW g

theorem derivatives_uniform (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto Ns atTop atTop) (ht : Tendsto ts atTop atTop)
    (hd : Tendsto (fun n => (ds n:ℝ)/Ns n) atTop (𝓝 r))
    (hm : Tendsto (fun n => (ts n)^γ/Ns n) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n y => U₁ (Ns n) (ds n) γ W g (ts n) y / (ts n)^(1-γ))
      (limit F₁ γ W r g) atTop (Ici 0) ∧
    TendstoUniformlyOn
      (fun n y => U₂ (Ns n) (ds n) γ W g (ts n) y / (ts n)^(1-γ))
      (limit F₂ γ W r g) atTop (Ici 0) := by
  have b := grid hγ hW hr hN ht hd hm
  exact ⟨b.uniform F₁_control hγ (by norm_num; linarith) hW g,
    b.uniform F₂_control hγ (by norm_num; linarith) hW g⟩

end Squeezing.PairNoise.Frequency.One
