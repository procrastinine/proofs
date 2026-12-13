module

public import Kpz.Profile.WaveSchurGrid
public import Kpz.Profile.WavePainleveTiltFlow

/-!
# The Schur coordinates and their real derivatives on compact sets

The incoming offset may vary with the mesh. The two differential
equations and the normalization of the product identify the limit at
every cluster point, including zero offset.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve

namespace Ray

variable {ι : Type*} {A : Zoom ι} {y s : ℝ} (B : Ray A y) (T : Tilt)

/-- Every moving offset gives the same normalized data as a fixed offset. -/
lemma identify (hy : 0 ≤ y) :
    A.Q = T.q ∧ A.D = T.v ∧ B.U = T.X y ∧ B.V = T.Y y ∧ B.primitive = T.G y := by
  have hq := A.solution.unique T.scalar
  have hv : A.D = T.v := by
    funext x
    have hd := A.first x
    rw [hq] at hd
    exact hd.unique (T.scalar.first x)
  have h := B.lax
  rw [hq] at h
  obtain ⟨hu,hw⟩ := h.unique (T.pair hy) T.scalar
  refine ⟨hq,hv,hu,hw,?_⟩
  have hc := B.cumulative
  rw [hu,hw] at hc
  exact normalized_primitive (w:=fun s => T.X y s*T.Y y s)
    hc.first (T.cumulative hy).first hc.left (T.cumulative hy).left

end Ray

theorem real_coordinates (T : Tilt) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ M : Mesh, M.h < δ → ∀ n t, 0 ≤ t → (M.s n,M.tilt t) ∈ K →
      let x := M.s n
      let y := M.tilt t
      |M.X n t - T.X y x| < ε ∧ |M.Y n t - T.Y y x| < ε ∧
      |M.cdf t n - T.P y x| < ε ∧ |M.first t n - T.G y x| < ε := by
  let f := fun (M : Mesh) n t => (M.X n t, M.Y n t, M.cdf t n, M.first t n)
  let g := fun x y => (T.X y x, T.Y y x, T.P y x, T.G y x)
  have hl (A : Zoom ℕ) (x y : ℝ) (n : ℕ → ℕ) (R : Ray A y) (hy : 0 ≤ y)
      (hn : A.Track x n) :
      Tendsto (fun j => f (A.grid j) (n j) (R.t j)) A.U (𝓝 (g x y)) := by
    obtain ⟨_,_,hu,hv,hg⟩ := R.identify T hy
    unfold g Tilt.P
    rw [← hu,← hv,← hg]
    exact (R.left_limit _ _ hn).prodMk_nhds ((R.right_limit _ _ hn).prodMk_nhds
      ((R.cdf_limit _ _ hn).prodMk_nhds (R.primitive_limit _ _ hn)))
  obtain ⟨δ,hδ,h⟩ := compact_limit f g hl hK hε
  refine ⟨δ,hδ,fun M hm n t ht hn => ?_⟩
  simpa only [f,g,Prod.dist_eq,max_lt_iff,Real.dist_eq] using h M hm n t ht hn

/-- First spectral derivatives on compact sets. At zero the formulas
give the limits without dividing by the offset. -/
theorem real_derivatives (T : Tilt) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ M : Mesh, M.h < δ → ∀ n t, 0 ≤ t → (M.s n,M.tilt t) ∈ K →
      let x := M.s n
      let y := M.tilt t
      |M.dX n t - ((x-y^2+2*T.q x^2)*T.X y x-2*(y*T.q x+T.v x)*T.Y y x)/2| < ε ∧
      |M.dY n t - (2*(T.v x-y*T.q x)*T.X y x-(x-y^2+2*T.q x^2)*T.Y y x)/2| < ε := by
  let f := fun (M : Mesh) n t => (M.dX n t, M.dY n t)
  let g := fun x y => (((x-y^2+2*T.q x^2)*T.X y x-2*(y*T.q x+T.v x)*T.Y y x)/2,
    (2*(T.v x-y*T.q x)*T.X y x-(x-y^2+2*T.q x^2)*T.Y y x)/2)
  have hl (A : Zoom ℕ) (x y : ℝ) (n : ℕ → ℕ) (R : Ray A y) (hy : 0 ≤ y)
      (hn : A.Track x n) :
      Tendsto (fun j => f (A.grid j) (n j) (R.t j)) A.U (𝓝 (g x y)) := by
    obtain ⟨hq,hd,hu,hv,_⟩ := R.identify T hy
    unfold g
    rw [← hq,← hd,← hu,← hv]
    exact (R.forward_limit hn).prodMk_nhds (R.backward_limit hn)
  obtain ⟨δ,hδ,h⟩ := compact_limit f g hl hK hε
  refine ⟨δ,hδ,fun M hm n t ht hn => ?_⟩
  simpa only [f,g,Prod.dist_eq,max_lt_iff,Real.dist_eq] using h M hm n t ht hn

end Kpz.Profile.Schur
