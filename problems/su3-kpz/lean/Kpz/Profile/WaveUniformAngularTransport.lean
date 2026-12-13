import Kpz.Profile.WaveUniformFlags

/-!
# The angular factorization of a finite rectangle

We use the same independent auxiliary bases for both orders of
a line array. The two factorizations of the product give the same
output matrix. Passing to successive quotients therefore leaves
two centred transports and a diagonal drift whose time is the
difference of their clocks.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

lemma Transport.congr {Y Z : Ω → SquareMatrix n} {m a : ℝ} (h : Transport μ Y m a)
    (he : Y =ᵐ[μ] Z) : Transport μ Z m a := by
  obtain ⟨L,M,X,hL,hM,hX,h⟩ := h
  refine ⟨L,M,X,hL,hM,hX,?_⟩
  filter_upwards [he,h] with x hx hh
  rwa [← hx]

namespace RankOne

open Square.Rotation Groups

variable [NeZero n] {m : ℕ} {ι : Type} [Fintype ι] {p : Ω → ι → Plane (Fin n)}
  {U V : Ω → RotationGroup n} {L M : List ι} {R : ℝ} {s : ι → RowLabel}

namespace Rectangle

variable (D : Rectangle n s L M) (hs : ∀ i, Small R (s i)) (w : ℂ)

include D in
lemma intermediate (h : Draw μ p U V) : Draw μ (D.map ∘ p) U V :=
  (D.uniform.prod (MeasurePreserving.id _)).comp h

lemma full_product (h : Draw μ p U V) (hr : 0 < R) (hw : ‖w‖ ≤ 1) :
    ∀ᵐ x ∂μ,
      (h.first (side n hs L w)).value x * (h.second (side n hs M w)).value x =
      ((D.intermediate h).first (side n hs M w)).value x *
        ((D.intermediate h).second (side n hs L w)).value x := by
  refine ae_of_all _ fun x => ?_
  change rail hs L (p x) w * (rail hs M (p x) w * (U x).val) =
    rail hs M (D.map (p x)) w * (rail hs L (D.map (p x)) w * (U x).val)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← rail_append,← rail_append,
    rail_reorder hs _ (p x) w D.order hr hw]

lemma relative_ae (h : Draw μ p U V) :
    (fun x => (((D.intermediate h).first (side n hs M w)).value x)⁻¹ *
      (h.first (side n hs L w)).value x) =ᵐ[μ]
      (fun x => relative hs L M D.map (p x) w) := by
  filter_upwards [(D.intermediate h).array.quasiMeasurePreserving.ae array_lines] with x hx
  change (rail hs M (D.map (p x)) w)⁻¹ * rail hs L (p x) w = _
  rw [Matrix.inv_eq_left_inv (rail_inverse hs M (D.map (p x)) w hx)]
  rfl

/-- Only the one-step smallness and the clock budgets remain
as scalar conditions on a deterministic list of labels. -/
theorem transport [IsProbabilityMeasure μ] (h : Draw μ p U V)
    (hr : 0 < R) (hw : ‖w‖ ≤ 1) (hm : 0 < m) (hn : m ≤ n)
    (hf : ∀ i (r : ℕ), r < n →
      Fine n r (params hs w i).re ∧ Fine n r (-(params hs w i).re))
    (hl : 10*(n*elapsed (params hs w) n L) ≤ m)
    (ht : 10*(n*elapsed (params hs w) n M) ≤ m) :
    Transport μ (fun x => relative hs L M D.map (p x) w) m
      (n*(elapsed (params hs w) n L - elapsed (params hs w) n M)) := by
  let P := Partition.balanced hm hn
  have hu := D.order.perm.nodup D.distinct
  let g := D.intermediate h
  obtain ⟨X,hx,hX⟩ := h.corner (side n hs L w) (side n hs M w) P D.distinct
  obtain ⟨Y,hy,hY⟩ := g.corner (side n hs M w) (side n hs L w) P hu
  obtain ⟨ha,ha'⟩ := h.tracks hs w D.distinct hf
  obtain ⟨hc,hc'⟩ := g.tracks hs w hu hf
  have hv : ∀ᵐ x ∂μ, (V x).valᴴ * (V x).val = 1 := ae_of_all _ fun _ => unit _
  exact (P.transport (NeZero.pos n)
    (h.first (side n hs L w)) (h.second (side n hs M w))
    (g.first (side n hs M w)) (g.second (side n hs L w))
    X Y (fun x => (V x).val) (elapsed_pos _ _ _) (elapsed_pos _ _ _) hl ht
    ha ha' hc hc' hx hy hX hY hv (D.full_product hs w h hr hw)).congr
      (D.relative_ae hs w h)

end Rectangle

end RankOne

end Kpz.Profile.UniformColour.Certificate.Angular
