module

public import Quench.Three.Spin.Stretch

/-!
# Rotating a finite torus and then taking the table limits

With circumference one and time period j+1, the two physical
separations become the angular and time coordinates in the
transposed torus. The bare bulk factors are equal before the turn.
Recentring the two spectral tables produces the ratio of their
vacuum factors.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → ℕ} [∀ i, NeZero (n i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {f : Colour → ℝ}
  {r θ σ : ℝ} {w v : Weights}

theorem HasTable.exchange (h : HasTable l S f A w)
    (j : ℕ) {T : ∀ i, RowSpectrum Colour (stretch j (n i))}
    (h' : HasTable l T f A v) (hn : Tendsto n l atTop)
    (ho : ∀ i, (S i).Orthonormal) (ho' : ∀ i, (T i).Orthonormal)
    (hA : ∀ᶠ i in l, 0 < A i) (ha : AxisBound l normalization f n A)
    (ha' : AxisBound l normalization f (fun i => stretch j (n i)) A)
    (hr : 0 < r) (hr' : r < 2*π*(j+1)) (hθ : 0 < θ) (hθ' : θ < 2*π)
    (hσ : σ = 1 ∨ σ = -1) :
    series w (↑(2*π*(j+1)-r:ℝ)) r θ =
      ↑(exp ((2*π/15) * (1/(j+1) - (j+1)))) *
        series v (↑((2*π-θ)/(j+1):ℝ)) (↑(θ/(j+1):ℝ)) (↑(σ*r/(j+1):ℝ)) := by
  obtain ⟨t,ht⟩ := mark j hn hr hr'
  obtain ⟨k,hk⟩ := mark 0 hn hθ (by simpa using hθ')
  have h₁ : Tendsto (fun i => (stretch j (n i):ℝ)/n i) l (𝓝 (j+1)) :=
    tendsto_const_nhds.congr fun i => (stretch_ratio j (n i)).symm
  have h₂ : Tendsto (fun i => (n i:ℝ)/stretch j (n i)) l (𝓝 (1/(j+1))) :=
    tendsto_const_nhds.congr fun i => (stretch_inverse j (n i)).symm
  have h₃ := h.correlation_limit (m := fun i => stretch j (n i)) (t := t) (k := k)
    (σ := 1) hn ho hA ha h₁ ht hk hr hr' (.inl rfl)
  have h₄ := h'.correlation_limit (m := n) (t := k) (k := t) (stretch_large j hn)
    ho' hA ha' h₂ (divided j hk) (divided j ht) (by positivity)
    (by rw [← mul_div_assoc,mul_one];exact div_lt_div_of_pos_right hθ' (by positivity)) hσ
  have he := tendsto_nhds_unique (h₃.congr (f₂ := fun i =>
      (↑(correlation normalization f (k i) (t i) / A i) : ℂ))
    (fun i => by simp only [correlation];rw [point_swap])) h₄
  rw [one_mul, ← mul_div_assoc σ,show (2*π*(1/(j+1))-θ/(j+1)) =
    (2*π-θ)/(j+1) by ring] at he
  apply mul_left_cancel₀ (show (↑(exp (2*π*(j+1)/15)):ℂ) ≠ 0 by
    exact_mod_cast (exp_pos _).ne')
  rw [he,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  congr 3
  ring

end Quench.Potts.Three.Magnetic
