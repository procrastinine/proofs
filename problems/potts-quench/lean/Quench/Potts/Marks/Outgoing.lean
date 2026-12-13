module

public import Quench.Potts.Marks.Incoming

/-!
# A uniform two-cutoff estimate

For a calibrated colour set the only scale-dependent input is a
point bound over comparable rectangles. The positive spin trace
and the rank estimate then control the squared matrix elements in
every incoming and outgoing window.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n N : ℕ} [NeZero n] {l u H K δ r B U A V : ℝ} {P : Bulk l}
  {S : RowSpectrum C n} {f : C → ℝ} (D : Calibrated C P) (h : S.Orthonormal)

include D h

theorem Orthonormal.short_window
    (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r) (hN : 0 < N)
    (hl : r*N ≤ n) (hb : (n:ℝ) ≤ B*N)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hk : K ≤ slope*n) (hs : 1 ≤ δ*(slope*n))
    (hu : 1 < u) (hu' : u ≤ 2) (hU : 0 < U) (hA : 0 ≤ A)
    (hp : ∀ (m : ℕ) [NeZero m] (c : ℝ), 0 < c →
      c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ (2*B)*N →
      ∀ (i : Fin m) (p : Fin n), |correlation P f i p| ≤
        U * exp (V/c) * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u * A) :
    S.MatrixBound f l K H u
      (modeCost u r * U * exp 1 * exp ((2 + 2*V/(slope*r))/δ + δ*K) * A) := by
  let t := interior δ H n
  let s := exterior δ n
  have hts : t ≤ s := interior_le n hd hH
  have hsp : 0 < s := exterior_pos hs
  let : NeZero (t+s) := ⟨by omega⟩
  let i : Fin (t+s) := ⟨t,by omega⟩
  have his : t+s-i.val = s := Nat.add_sub_cancel_left _ _
  have hiv : i.val = t := rfl
  have hi : span i = t := by rw [span,his,hiv,min_eq_left hts]
  have h₁ := time_aspect hd hd' hs hH hl hb
  have hsl := slope_pos
  have hp' (p : Fin n) : |correlation P f i p| ≤
      (U * exp (V/(δ*slope*r/2)) * A) * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u :=
    (hp _ _ (by positivity) h₁.1 h₁.2 i p).trans_eq (mul_right_comm _ _ _)
  have h₂ := h.space_bounds D f i (by positivity) hu hu' hN hp'
  rw [his,hiv,hi] at h₂
  have h₃ := h.compressed D hd hd' hr hN hl hH hK hk hu hu' (by positivity) h₂
  refine h₃.mono hH (le_of_eq ?_)
  rw [show (2 + 2*V/(slope*r))/δ + δ*K =
    (δ*K+1+2/δ) + V/(δ*slope*r/2) - 1 by ring,
    Real.exp_sub, Real.exp_add (δ*K+1+2/δ)]
  field_simp

omit D h in
theorem MatrixBound.enlarge {U' V' : ℝ} (h : S.MatrixBound f l K H u
    (U * exp (V/δ + δ*K) * A)) (hd : 0 < δ) (hH : 1 ≤ H) (hU : 0 < U)
    (hA : 0 ≤ A) (hu : U ≤ U') (hv : V ≤ V') :
    S.MatrixBound f l K H u (U' * exp (V'/δ + δ*K) * A) := by
  refine h.mono hH ?_
  have hU' := hU.trans_le hu
  gcongr

omit h in
theorem window_bound (hb : BoundedHeat C l) {W : ℝ}
    (hW : 0 < W) (hr : 0 < r) (hu : 1 < u) (hu' : u ≤ 2) (hU : 0 < U) (V : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (f : C → ℝ), FK.spinVariance f = 1 →
      ∀ (N n : ℕ) [NeZero n] (A : ℝ), 0 < N → r*N ≤ n → (n:ℝ) ≤ B*N →
      W/N ≤ A →
      (∀ (m : ℕ) [NeZero m] (c : ℝ), 0 < c →
        c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ (2*B)*N →
        ∀ (i : Fin m) (p : Fin n), |correlation P f i p| ≤
          U * exp (V/c) * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u * A) →
      ∀ S : RowSpectrum C n, S.Orthonormal →
      ∀ K H δ : ℝ, 1 ≤ K → 1 ≤ H → 0 < δ → δ ≤ 1 →
        S.MatrixBound f l K H u (T * exp (T/δ + δ*K) * A) := by
  obtain ⟨Z,hZ,hz⟩ := hb.count D
  let U₁ := 2*q C/(W*slope*r)
  let U₂ := modeCost u r * U * exp 1
  let V₁ := 2*Z+1
  let V₂ := 2+2*V/(slope*r)
  let T := max (max U₁ U₂) (max V₁ V₂)
  have hq := zero_lt_one.trans_le (Inversion.one_le_q (C := C))
  have hp := slope_pos
  have hc := modeCost_pos hu hr
  have hu₁ : 0 < U₁ := by unfold U₁; positivity
  have hu₂ : 0 < U₂ := by unfold U₂; positivity
  have ht₁ : U₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have ht₂ : U₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have ht₃ : V₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have ht₄ : V₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T,hu₁.trans_le ht₁,fun f hf N n _ A hN hl high hA hpt S h K H δ hK hH hd hd' => ?_⟩
  have ha := (by positivity : 0 ≤ W / N).trans hA
  by_cases hg : δ*(slope*n) < 1 ∨ slope*n < K
  · have h₁ := h.large_window hd hr hN hl hK hH hg hu hW hA hq (unit_spin_bound hf)
      (hz S K (δ/2) (half_pos hd) (by linarith))
    exact h₁.enlarge hd hH hu₁ ha ht₁ ht₃
  push Not at hg
  have h₂ := h.short_window D hd hd' hr hN hl high hH hK hg.2 hg.1 hu hu' hU ha hpt
  exact h₂.enlarge hd hH hu₂ ha ht₂ ht₄

end Quench.Potts.RowSpectrum
