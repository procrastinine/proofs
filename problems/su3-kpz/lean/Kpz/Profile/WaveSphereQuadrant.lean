module

public import Kpz.Profile.WaveSphereAxis

/-!
# A single limit on the full quadrant

Countably many spectral estimates suffice to give simultaneous
convergence on every compact rectangle for every exponent below
one half. The field itself is the pointwise limit of the vertices,
independent of the exponent, rectangle or Clifford representation.
-/

@[expose] public section

noncomputable section

open scoped NNReal
open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

abbrev Quadrant := ℝ≥0 × ℝ≥0

variable {Ω : Type*} {n : ℕ} {X Y : Path Ω n} {ω : Ω}

/-- The two boundary samples on one common dyadic mesh. -/
def Path.rectangle (X Y : Path Ω n) (h : ∀ ω, X.x 0 ω = Y.x 0 ω) (ω : Ω) (m : ℕ) :
    Boundary n :=
  ⟨X.mesh m ω,Y.mesh m ω,by simp [Path.mesh,node,h]⟩

namespace Dyadic

variable {D : ℕ → Boundary n} {C : Clifford n} {S γ : ℝ}

/-- The field has unit norm, is continuous and satisfies both the
Hölder and approximation estimates on every bounded square. -/
structure Converges (D : ℕ → Boundary n) : Prop where
  value : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Tendsto (fun m => vertex D m s t) atTop (𝓝 (limit D s t))
  unit : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ‖limit D s t‖ = 1
  continuous : Continuous (fun p : Quadrant => limit D p.1 p.2)
  estimate : ∀ S γ : ℝ, 0 < γ → γ < 1/2 → ∃ L : ℝ, 0 < L ∧
    (∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, ∀ s' ∈ Icc 0 S, ∀ t' ∈ Icc 0 S,
      dist (limit D s t) (limit D s' t') ≤ L * displacement γ s t s' t') ∧
    ∀ᶠ m in atTop, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      dist (interpolate D m s t) (limit D s t) ≤ L * step m^γ

private lemma bound_change {p x : ℝ} (hp : γ ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ γ)
    (hx : 0 ≤ x) (hs : x ≤ S) : x^p ≤ (S+1)*x^γ := by
  rw [show p=p-γ+γ by ring,Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp) hg]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx _)
  rcases le_total x 1 with hl|hl
  · exact (Real.rpow_le_one hx hl (sub_nonneg.mpr hp)).trans (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le hl (show p-γ ≤ 1 by linarith)).trans
    (by rw [Real.rpow_one]; linarith)

lemma bound_displacement {p s t s' t' : ℝ} (hp : γ ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ γ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (hs' : s' ∈ Icc 0 S) (ht' : t' ∈ Icc 0 S) :
    displacement p s t s' t' ≤ (S+1)*displacement γ s t s' t' := by
  rw [displacement,displacement,mul_add]
  exact add_le_add
    (bound_change hp hp' hg (abs_nonneg _)
      (abs_sub_le_iff.mpr ⟨by linarith [hs.2,hs'.1],by linarith [hs.1,hs'.2]⟩))
    (bound_change hp hp' hg (abs_nonneg _)
      (abs_sub_le_iff.mpr ⟨by linarith [ht.2,ht'.1],by linarith [ht.1,ht'.2]⟩))

private lemma quadrant_continuous {E : Type*} [TopologicalSpace E] {U : ℝ × ℝ → E}
    (hU : ∀ N : ℕ, ContinuousOn U (Icc (0:ℝ) N ×ˢ Icc (0:ℝ) N)) :
    Continuous (fun p : Quadrant => U (p.1,p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨N,hN⟩ := exists_nat_gt (max (p.1:ℝ) (p.2:ℝ))
  let f := fun x : Quadrant => ((x.1:ℝ),(x.2:ℝ))
  have hf : Continuous f := (NNReal.continuous_coe.comp continuous_fst).prodMk
    (NNReal.continuous_coe.comp continuous_snd)
  have h : Tendsto f (𝓝 p) (𝓝[Icc (0:ℝ) N ×ˢ Icc (0:ℝ) N] f p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt,?_⟩
    filter_upwards [hf.fst.continuousAt.eventually (gt_mem_nhds
      (show (f p).1 < N from (le_max_left _ _).trans_lt hN)),
      hf.snd.continuousAt.eventually (gt_mem_nhds
      (show (f p).2 < N from (le_max_right _ _).trans_lt hN))] with x hx hy
    exact ⟨⟨x.1.2,hx.le⟩,⟨x.2.2,hy.le⟩⟩
  have hmem : f p ∈ Icc (0:ℝ) N ×ˢ Icc (0:ℝ) N :=
    ⟨⟨p.1.2,(le_max_left _ _).trans hN.le⟩,⟨p.2.2,(le_max_right _ _).trans hN.le⟩⟩
  have hv : ContinuousWithinAt U
      (Icc (0:ℝ) N ×ˢ Icc (0:ℝ) N) (f p) :=
    hU N (f p) hmem
  rw [ContinuousAt]
  exact hv.tendsto.comp h

/-- Only a countable set of exponents and endpoints needs to be tested. -/
theorem converges (hstart : ∀ x y, (D x).a.x 0 = (D y).a.x 0)
    (fit : ∀ N : ℕ, ∀ p : ℚ, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
      ∃ (P Q : ℝ → ℂ → Mat C.I) (L : ℝ), 1 ≤ L ∧
        Regular P p L N ∧ Regular Q p L N ∧
        ∀ᶠ m in atTop, Good C D P Q 15 p L N N m) : Converges D := by
  have h₀ := fun N => fit N (1/4) (by norm_num) (by norm_num)
  have hr : (10:ℝ) < 15 := by norm_num
  have hg : 0 < ((1/4:ℚ):ℝ) := by norm_num
  constructor
  · intro s t hs ht
    obtain ⟨N,hN⟩ := exists_nat_gt (max s t)
    obtain ⟨P,Q,L,hL,hp,hq,hm⟩ := h₀ N
    exact vertex_tendsto hr hg hL hp hq hstart hm
      ⟨hs,(le_max_left _ _).trans hN.le⟩ ⟨ht,(le_max_right _ _).trans hN.le⟩
  · intro s t hs ht
    obtain ⟨N,hN⟩ := exists_nat_gt (max s t)
    obtain ⟨P,Q,L,hL,hp,hq,hm⟩ := h₀ N
    exact limit_unit hr hg hL hp hq hstart hm
      ⟨hs,(le_max_left _ _).trans hN.le⟩ ⟨ht,(le_max_right _ _).trans hN.le⟩
  · refine quadrant_continuous (U := fun y => limit D y.1 y.2) ?_
    intro N
    obtain ⟨P,Q,L,hL,hp,hq,hm⟩ := h₀ N
    exact limit_continuous hr hg hL hp hq hstart hm
  intro S γ hγ hγ'
  obtain ⟨N,hN⟩ := exists_nat_gt S
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hγ'
  have hp₀ := hγ.trans hp
  obtain ⟨P,Q,L,hL,hP,hQ,hm⟩ := fit N p hp₀ hp'
  have hc : 0 < cost L := by
    have := zero_lt_one.trans_le hL
    unfold cost
    positivity
  have hsub : Icc (0:ℝ) S ⊆ Icc 0 N := Icc_subset_Icc_right hN.le
  refine ⟨cost L * (N+1),by positivity,?_,?_⟩
  · intro s hs t ht s' hs' t' ht'
    refine (limit_holder hr hp₀ hL hP hQ hstart hm (hsub hs) (hsub ht)
      (hsub hs') (hsub ht')).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound_displacement hp.le (by linarith) hγ.le
      (hsub hs) (hsub ht) (hsub hs') (hsub ht')) hc.le
  filter_upwards [rate hr hp₀ hL hP hQ hstart hm] with m h
  intro s hs t ht
  exact (h _ (hsub hs) _ (hsub ht)).trans
    (mul_le_mul (le_mul_of_one_le_right hc.le (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      (Real.rpow_le_rpow_of_exponent_ge (step_pos _) (step_le _) hp.le)
      (Real.rpow_nonneg (step_pos _).le _) (by positivity))

lemma node_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m => node m (index m s)) atTop (𝓝[Ici 0] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun m => node_nonneg _ _)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto step atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun m => by rw [Real.dist_eq]; exact (neighboring m hs).1) ht

lemma Converges.bottom (h : ∀ ω, X.x 0 ω = Y.x 0 ω) {s : ℝ}
    (hc : Converges (X.rectangle Y h ω)) (hs : 0 ≤ s)
    (hx : ContinuousWithinAt (fun t => X.x t ω) (Ici 0) s) :
    limit (X.rectangle Y h ω) s 0 = X.x s ω := by
  have hv := hc.value s 0 hs le_rfl
  simp only [vertex,show ∀ m, index m 0 = 0 by simp [index],Boundary.grid_bottom] at hv
  exact tendsto_nhds_unique hv (hx.tendsto.comp (node_tendsto hs))

lemma Converges.left (h : ∀ ω, X.x 0 ω = Y.x 0 ω) {t : ℝ}
    (hc : Converges (X.rectangle Y h ω)) (ht : 0 ≤ t)
    (hy : ContinuousWithinAt (fun s => Y.x s ω) (Ici 0) t) :
    limit (X.rectangle Y h ω) 0 t = Y.x t ω := by
  have hv := hc.value 0 t le_rfl ht
  simp only [vertex,show ∀ m, index m 0 = 0 by simp [index],Boundary.grid_left] at hv
  exact tendsto_nhds_unique hv (hy.tendsto.comp (node_tendsto ht))

end Dyadic
end Kpz.Profile.Sphere
