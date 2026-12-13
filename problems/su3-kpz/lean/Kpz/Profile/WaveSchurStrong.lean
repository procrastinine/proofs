module

public import Kpz.Profile.WaveSchurBlock
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Strong differentiation of the two families of circle polynomials

For a change of orthonormal basis we may differentiate on each vector.
Boundedness of the moving unitary then suffices to differentiate the
conjugation and its inverse. This argument also differentiates the
weighted shift in the moving basis.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def StrongDeriv (X : ℝ → Op H) (X' : Op H) (x : ℝ) : Prop :=
  ∀ v : H, HasDerivWithinAt (fun t => X t v) (X' v) (Ici 0) x

variable {X Y : ℝ → Op H} {X' Y' : Op H} {x M : ℝ}

private lemma tendsto_apply {l : Filter ℝ} {f : ℝ → H} {v : H}
    (hb : ∀ᶠ t in l, ‖X t‖ ≤ M) (hc : ∀ w : H, Tendsto (fun t => X t w) l (𝓝 (X x w)))
    (hf : Tendsto f l (𝓝 v)) : Tendsto (fun t => X t (f t)) l (𝓝 (X x v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  have h := (hf.const_mul M).add (tendsto_iff_norm_sub_tendsto_zero.mp (hc v))
  rw [mul_zero, zero_add] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [hb] with t ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X t v) _).trans (add_le_add_left ?_ _)
  rw [← map_sub]
  exact ((X t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem StrongDeriv.mul (h : StrongDeriv X X' x) (g : StrongDeriv Y Y' x)
    (hb : ∀ t, 0 ≤ t → ‖X t‖ ≤ M) :
    StrongDeriv (fun t => X t * Y t) (X' * Y x + X x * Y') x := by
  intro v
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hc : ∀ w : H, Tendsto (fun t => X t w) (𝓝[Ici 0 \ {x}] x) (𝓝 (X x w)) :=
    fun w => ((h w).continuousWithinAt.mono sdiff_subset).tendsto
  have hb' : ∀ᶠ t in 𝓝[Ici 0 \ {x}] x, ‖X t‖ ≤ M :=
    eventually_mem_nhdsWithin.mono fun t ht => hb t ht.1
  have hy := tendsto_apply hb' hc (hasDerivWithinAt_iff_tendsto_slope.mp (g v))
  refine ((hasDerivWithinAt_iff_tendsto_slope.mp (h (Y x v))).add hy).congr'
    (Eventually.of_forall fun t => ?_)
  simp only [slope_def_module, mul_apply_eq_comp,
    ContinuousLinearMap.map_smul_of_tower, map_sub, smul_sub]
  abel

lemma StrongDeriv.const_mul (g : StrongDeriv Y Y' x) (A : Op H) :
    StrongDeriv (fun t => A * Y t) (A * Y') x := by
  intro v
  exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt x (g v)

lemma StrongDeriv.mul_const (h : StrongDeriv X X' x) (A : Op H) :
    StrongDeriv (fun t => X t * A) (X' * A) x :=
  fun v => h (A v)

variable [CompleteSpace H] [Nontrivial H] {W : ℝ → Op H} {S Z : Op H}

private lemma adjoint_continuous (h : StrongDeriv W X' x)
    (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H)) (hx : 0 ≤ x) (v : H) :
    Tendsto (fun t => star (W t) v) (𝓝[Ici 0] x) (𝓝 (star (W x) v)) := by
  have hc := (h (star (W x) v)).continuousWithinAt.tendsto
  change Tendsto _ _ (𝓝 (W x (star (W x) v))) at hc
  rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem (hw x hx),
    one_apply_eq_self] at hc
  rw [tendsto_iff_norm_sub_tendsto_zero] at hc ⊢
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hc
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hu := hw t ht
  have he := (star (W t)).le_opNorm (W t (star (W x) v) - v)
  rw [map_sub, ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem hu,
    one_apply_eq_self, CStarRing.norm_of_mem_unitary (Unitary.star_mem hu), one_mul,
    norm_sub_rev] at he
  exact he

theorem StrongDeriv.adjoint (h : StrongDeriv W (W x * S) x)
    (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H)) (hx : 0 ≤ x) :
    StrongDeriv (fun t => star (W t)) (-S * star (W x)) x := by
  intro v
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hc := fun w => (adjoint_continuous h hw hx w).mono_left
    (nhdsWithin_mono x (show Ici 0 \ {x} ⊆ Ici (0 : ℝ) from sdiff_subset))
  have hb : ∀ᶠ t in 𝓝[Ici 0 \ {x}] x, ‖star (W t)‖ ≤ 1 := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [CStarRing.norm_of_mem_unitary (Unitary.star_mem (hw t ht.1))]
  have hs := (tendsto_apply (X := fun t => star (W t)) hb hc
    (hasDerivWithinAt_iff_tendsto_slope.mp (h (star (W x) v)))).neg
  have he : -(star (W x) ((W x * S) (star (W x) v))) = (-S * star (W x)) v := by
    rw [← mul_apply_eq_comp, ← mul_assoc, Unitary.star_mul_self_of_mem (hw x hx),
      one_mul, mul_apply_eq_comp, _root_.neg_apply]
  rw [he] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  simp only [slope_def_module, ContinuousLinearMap.map_smul_of_tower, map_sub]
  rw [← mul_apply_eq_comp (W x) (star (W x)),
    Unitary.mul_star_self_of_mem (hw x hx), one_apply_eq_self,
    ← mul_apply_eq_comp (star (W t)) (W t), Unitary.star_mul_self_of_mem (hw t ht.1),
    one_apply_eq_self, ← smul_neg, neg_sub]

lemma StrongDeriv.conjugate (h : StrongDeriv W (W x * S) x)
    (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H)) (hx : 0 ≤ x) (A : Op H) :
    StrongDeriv (fun t => W t * A * star (W t)) (W x * bracket S A * star (W x)) x := by
  have hb : ∀ t, 0 ≤ t → ‖W t‖ ≤ 1 :=
    fun t ht => (CStarRing.norm_of_mem_unitary (hw t ht)).le
  have hd := h.mul ((h.adjoint hw hx).const_mul A) hb
  simp only [bracket,mul_add,add_mul,mul_assoc,mul_neg,neg_mul,sub_eq_add_neg] at hd ⊢
  exact hd

lemma StrongDeriv.moving (h : StrongDeriv W (W x * S) x)
    (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H)) (hx : 0 ≤ x) (Z : Op H) :
    StrongDeriv (fun t => star (W t) * Z * W t) (bracket (star (W x) * Z * W x) S) x := by
  have hb : ∀ t, 0 ≤ t → ‖star (W t)‖ ≤ 1 :=
    fun t ht => (CStarRing.norm_of_mem_unitary (Unitary.star_mem (hw t ht))).le
  have hd := (h.adjoint hw hx).mul (h.const_mul Z) hb
  rw [add_comm] at hd
  simp only [bracket,mul_assoc,neg_mul,sub_eq_add_neg] at hd ⊢
  exact hd

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]
  {U B C : A} (φ : Blocks A →⋆ₐ[ℝ] Op H)

theorem transported_deriv (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H)) (hx : 0 ≤ x)
    (hz : star (W x) * Z * W x = φ (shift U B C))
    (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C)
    (h : StrongDeriv W (W x * φ (rotation U B C)) x) :
    StrongDeriv (fun t => W t * φ (sign A) * star (W t))
      (flow Z (W x * φ (sign A) * star (W x))) x := by
  rw [← transport_identity φ (hw x hx) hz hb hc]
  exact h.conjugate hw hx _

theorem shift_deriv (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H)) (hx : 0 ≤ x)
    (hz : star (W x) * Z * W x = φ (shift U B C))
    (h : StrongDeriv W (W x * φ (rotation U B C)) x) :
    StrongDeriv (fun t => star (W t) * Z * W t)
      (φ (bracket (shift U B C) (rotation U B C))) x := by
  have hd := h.moving hw hx Z
  rwa [hz, ← show φ (bracket (shift U B C) (rotation U B C)) =
    bracket (φ (shift U B C)) (φ (rotation U B C)) by simp [bracket]] at hd

end Kpz.Profile.Schur
