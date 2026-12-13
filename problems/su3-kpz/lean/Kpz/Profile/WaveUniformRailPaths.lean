import Kpz.Profile.WaveUniformRoute

/-!
# Forward and inverse adjoint paths on one side of the rectangle

At fixed spectral parameter, the inverse adjoint follows the same
order of sites as the forward product. The logarithmic increments
have opposite real parts, so both accumulated clocks agree.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Plane (Fin n)} {U V : Ω → RotationGroup n}
  {L M : List ι} {R : ℝ} {s : ι → RowLabel}

omit [NeZero n] [Fintype ι] in
def params (hs : ∀ i, Small R (s i)) (w : ℂ) (i : ι) :=
  (Argument.rational R (s i) (hs i)).value w

omit [NeZero n] [Fintype ι] in
lemma elapsed_pos (n : ℕ) (z : ι → ℂ) (L : List ι) : 0 ≤ elapsed z n L := by
  apply List.sum_nonneg
  simp only [List.mem_map,forall_exists_index,and_imp]
  rintro _ i _ rfl
  unfold clock
  positivity

omit [NeZero n] [Fintype ι] in
lemma elapsed_dual (n : ℕ) (z : ι → ℂ) (L : List ι) :
    elapsed (fun i => -conj (z i)) n L = elapsed z n L := by
  simp [elapsed,clock]

lemma Draw.walk_dual (h : Draw μ p U V) (z : ι → ℂ) (L : List ι) :
    ∀ᵐ x ∂μ, walk (fun i => -conj (z i)) L (p x) = (walk z L (p x))⁻¹ᴴ := by
  induction L with
  | nil => exact ae_of_all _ fun _ => by simp [walk]
  | cons i L ih =>
    filter_upwards [ih,h.read i] with x hx he
    let u := rayOf (representative (p x i))
    have hi : (site u (z i))⁻¹ = site u (-(z i)) := by
      apply Matrix.inv_eq_left_inv
      rw [site_add (rayOf_unit he.1),neg_add_cancel,site_zero]
    rw [walk_cons,walk_cons,Matrix.mul_inv_rev,hi,conjTranspose_mul,site_adjoint,map_neg,hx]

lemma Draw.walk_rail (h : Draw μ p U V) (hs : ∀ i, Small R (s i)) (w : ℂ) (L : List ι) :
    ∀ᵐ x ∂μ, walk (params hs w) L (p x) = rail hs L (p x) w := by
  have hp := ae_all_iff.mpr fun i => h.read i
  filter_upwards [hp] with x hx
  rw [walk,rail]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  simp only [(hx i).2]
  rfl

lemma Draw.paths [IsProbabilityMeasure μ] (h : Draw μ p U V)
    (W : Trial n ι → SquareMatrix n) (hw : Coefficients W) (hs : Supported M W)
    (hu : ∀ᵐ x ∂μ, (W (p x,U x))ᴴ * W (p x,U x) = 1)
    {z : ι → ℂ} (hf : ∀ i (r : ℕ), r < n → Fine n r (z i).re)
    {G : Ω → SquareMatrix n} (he : ∀ᵐ x ∂μ, walk z L (p x) = G x)
    (hl : (L++M).Nodup) :
    Paths μ (fun x => W (p x,U x)) G (elapsed z n L) := by
  intro r a f hi
  have hr : r+1 ≤ n := by simpa using Fintype.card_le_of_injective f hi
  let B := fun q => (W q).submatrix id f
  have hb : Coefficients B := Measurable.of_eval fun _ => Measurable.of_eval fun _ => hw.entry _ _
  have hm : Supported M B := fun s t F hh =>
    congrArg (fun A : SquareMatrix n => A.submatrix id f) (hs s t F hh)
  have hi' : ∀ᵐ x ∂μ, (B (p x,U x))ᴴ * B (p x,U x) = 1 := by
    filter_upwards [hu] with x hx
    rw [show B (p x,U x) = (W (p x,U x)).submatrix id f from rfl,conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hx,Matrix.submatrix_one f hi]
  refine ⟨_,h.track z a B hb hm hi' (fun i => hf i r hr) L hl,he⟩

theorem Draw.paths_pair [IsProbabilityMeasure μ] (h : Draw μ p U V)
    (W : Trial n ι → SquareMatrix n) (hw : Coefficients W) (hs : Supported M W)
    (hu : ∀ᵐ x ∂μ, (W (p x,U x))ᴴ * W (p x,U x) = 1)
    {z : ι → ℂ} (hf : ∀ i (r : ℕ), r < n → Fine n r (z i).re ∧ Fine n r (-(z i).re))
    {G : Ω → SquareMatrix n} (he : ∀ᵐ x ∂μ, walk z L (p x) = G x)
    (hl : (L++M).Nodup) :
    Paths μ (fun x => W (p x,U x)) G (elapsed z n L) ∧
    Paths μ (fun x => W (p x,U x)) (fun x => (G x)⁻¹ᴴ) (elapsed z n L) := by
  refine ⟨h.paths W hw hs hu (fun i r hr => (hf i r hr).1) he hl,?_⟩
  rw [← elapsed_dual]
  refine h.paths W hw hs hu ?_ ?_ hl
  · intro i r hr
    simpa only [Complex.neg_re,Complex.conj_re] using (hf i r hr).2
  filter_upwards [h.walk_dual z L,he] with x hi hj
  rw [hi,hj]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
