module

public import Kpz.Profile.WaveSphereCircle
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The product stopped on long individual edges

For every sample, the modified product is holomorphic on the fixed
disk. On finite dyadic meshes it is jointly measurable in the sample
and the angular parameter. Once the path has only short increments,
the product agrees with the one used on the spherical grid.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

variable {n i m : ℕ}

namespace Steps

variable (C : Clifford n)

theorem small_measurable :
    Measurable (fun p : (Vec n × Vec n) × ℝ => small C p.1.1 p.1.2 (point p.2)) := by
  let K := {p : (Vec n × Vec n) × ℝ | dist p.1.1 p.1.2 ≤ 1/100}
  have hk : MeasurableSet K :=
    measurableSet_le (measurable_fst.fst.dist measurable_fst.snd) measurable_const
  have hp : Continuous point := continuous_circleMap _ _
  have hc : Continuous C.G := C.G.continuous_of_finiteDimensional
  let f := fun p : (Vec n × Vec n) × ℝ => radicand p.1.1 p.1.2 (point p.2)
  have hf : Continuous f := by unfold f radicand; fun_prop
  have hs : MapsTo f K Complex.slitPlane := by
    intro p h
    have hh : dist p.1.1 p.1.2 ≤ 1/100 := h
    exact radicand_slit (show short 15 p.1.1 p.1.2 by
      unfold short; nlinarith [show 0 ≤ dist p.1.1 p.1.2 from dist_nonneg]) (point_mem _)
  have hg : ContinuousOn (fun p => (Complex.sqrt (f p))⁻¹) K :=
    (Complex.continuousOn_sqrt.comp hf.continuousOn hs).inv₀
      (fun _ h => sqrt_ne (Complex.slitPlane_ne_zero (hs h)))
  have ha : Continuous (fun p : (Vec n × Vec n) × ℝ =>
      affine (C.edge p.1.1 p.1.2) (point p.2)) := by
    unfold affine Clifford.edge
    fun_prop
  exact (hg.smul ha.continuousOn).measurable_piecewise
    (continuousOn_const (c := (1:Mat C.I))) hk

def run (a : Track n) : ℕ → ℂ → Mat C.I
  | 0, _ => 1
  | i+1, q => small C (a.x i) (a.x (i+1)) q * run a i q

lemma run_hol (a : Track n) (i : ℕ) : Hol 15 (run C a i) := by
  induction i with
  | zero => exact fun _ _ => differentiableAt_const _
  | succ i ih => exact fun q hq => (small_hol C _ _ q hq).mul (ih q hq)

lemma run_norm (a : Track n) (i : ℕ) {q : ℂ} (hq : ‖q-1‖ ≤ 14) :
    ‖run C a i q‖ ≤ 3000000^i := by
  induction i with
  | zero => rw [run,norm_one,pow_zero]
  | succ i ih =>
    rw [run,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (small_norm C (a.unit _) (a.unit _) hq) ih
      (norm_nonneg _) (by norm_num))

lemma run_exact (a : Track n) (hs : ∀ j < i, dist (a.x j) (a.x (j+1)) ≤ 1/100) :
    ∃ ha : a.ShortTo 15 i, run C a i = (a.walk C i ha).val := by
  induction i with
  | zero => exact ⟨fun j hj => (Nat.not_lt_zero _ hj).elim,rfl⟩
  | succ i ih =>
    obtain ⟨ha,hA⟩ := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    have hb : a.ShortTo 15 (i+1) := by
      intro j hj
      unfold short
      nlinarith [hs _ hj,show 0 ≤ dist (a.x j) (a.x (j+1)) from dist_nonneg]
    refine ⟨hb,funext fun q => ?_⟩
    rw [run,small,ite_eq_left (hs _ (Nat.lt_succ_self i)),Track.walk_succ,hA]

end Steps

namespace Path

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {n : ℕ} {X : Path Ω n} {H s t h : ℝ} {A : Set Ω}

def product (X : Path Ω n) (C : Clifford n) (m i : ℕ) (ω : Ω) :=
  run C (X.mesh m ω) i

omit mΩ in
lemma product_succ (X : Path Ω n) (C : Clifford n) (m i : ℕ) (ω : Ω) (q : ℂ) :
    X.product C m (i+1) ω q =
      small C (X.x (node m i) ω) (X.x (node m (i+1)) ω) q * X.product C m i ω q := rfl

omit mΩ in
lemma product_double (X : Path Ω n) (C : Clifford n) (m i : ℕ) (ω : Ω) (q : ℂ) :
    X.product C (m+1) (2*(i+1)) ω q =
      small C (X.x (node (m+1) (2*i+1)) ω) (X.x (node m (i+1)) ω) q *
        (small C (X.x (node m i) ω) (X.x (node (m+1) (2*i+1)) ω) q *
          X.product C (m+1) (2*i) ω q) := by
  rw [show 2*(i+1) = 2*i+1+1 by omega,product_succ,product_succ,node_twice,
    show 2*i+1+1 = 2*(i+1) by omega,node_twice]

set_option maxHeartbeats 700000 in
omit [IsProbabilityMeasure μ] in
lemma Radial.product_obs (hX : X.Radial μ ℱ H) (C : Clifford n) (m i : ℕ) :
    CompactObservable ((ℱ (node m i)).prod inferInstance)
      (fun p : Ω × ℝ => X.product C m i p.1 (point p.2)) := by
  refine CompactObservable.of_bound (B := (3000000:ℝ)^i) ?_
    (fun p => run_norm C (X.mesh m p.1) _ (point_bound p.2))
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have ht := ℱ.mono (node_mono m (Nat.le_succ i))
    have h₁ : Measurable[ℱ (node m (i+1))] (X.x (node m i)) := (hX.adapted _ (node_nonneg m i)).mono ht le_rfl
    have h₂ := hX.adapted _ (node_nonneg m (i+1))
    have hf := @measurable_fst Ω ℝ (ℱ (node m (i+1))) inferInstance
    have hg := @measurable_snd Ω ℝ (ℱ (node m (i+1))) inferInstance
    have hm := ((h₁.comp hf).prodMk (h₂.comp hf)).prodMk hg
    exact ((small_measurable C).comp hm).mul
      (ih.mono (MeasurableSpace.prod_mono ht le_rfl) le_rfl)

end Path
end Kpz.Profile.Sphere
