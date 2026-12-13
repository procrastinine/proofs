import Kpz.Profile.WaveSquareLattice
import Kpz.Profile.WaveSquareLayer

/-!
# Full-rank overlaps in a pair of flags

The relative rotation of independent Haar flags is Haar. All prefix
overlaps of the appropriate rectangular shape therefore have full
column rank, including the overlaps needed for the inverse lifts.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n m a b j l r : ℕ} {w : ℝ}

variable {U V : Group n}

lemma columns_nested (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r) :
    plane (columns U.val hr) * columns U.val hl = columns U.val hl := by
  have hu := congrArg (· * columns U.val hl) (nested_screen U hl hr h)
  simp only [screen,Matrix.mul_assoc,columns_iso (unit U),Matrix.mul_one] at hu
  simpa only [plane,Matrix.mul_assoc] using hu

lemma nested_screen' (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r) :
    screen U.val hl * screen U.val hr = screen U.val hl :=
  nested_plane' (columns_nested U hl hr h)

lemma layer_frame (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r) :
    ∃ W : Matrix (Fin n) (Fin (r-l)) ℂ,
      Wᴴ * W = 1 ∧ plane W = layer U hl hr ∧ screen U.val hr * W = W := by
  have he := columns_nested U hl hr h
  have hs := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,plane_star] at hs
  have hi := columns_iso (unit U) hl
  have hg : ((columns U.val hr)ᴴ * columns U.val hl)ᴴ *
      ((columns U.val hr)ᴴ * columns U.val hl) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (columns U.val hr) _ _,show columns U.val hr *
        (columns U.val hr)ᴴ * columns U.val hl = _ from he,hi]
  obtain ⟨W,hW⟩ := inside (columns_iso (unit U) hr) (hg.symm ▸ Matrix.PosDef.one) h
  refine ⟨W,hW.unit,?_,hW.past⟩
  rw [← hW.image,window_eq,he,hi,inv_one,Matrix.mul_one,Matrix.mul_assoc _ _ (plane _),hs]
  rfl

lemma overlap_prefix (U V : Group n) (hr : r ≤ n) (hj : j ≤ n) :
    (columns U.val hr)ᴴ * columns V.val hj =
      overlap (frame hr) (frame hj) (U⁻¹ * V) := by
  rw [columns_eq,columns_eq,conjTranspose_mul,overlap,
    show (U⁻¹*V).val = U.valᴴ * V.val from rfl]
  simp only [Matrix.mul_assoc]

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Ω → Group n}

def HaarPair (μ : Measure Ω) (U V : Ω → Group n) : Prop :=
  MeasurePreserving (fun x => (U x,V x)) μ ((haar n).prod (haar n))

lemma HaarPair.flip (h : HaarPair μ U V) : HaarPair μ V U :=
  (show MeasurePreserving Prod.swap ((haar n).prod (haar n)) ((haar n).prod (haar n)) from
    ⟨measurable_swap,Measure.prod_swap⟩).comp (show MeasurePreserving _ _ _ from h)

lemma HaarPair.relative [IsProbabilityMeasure μ] (h : HaarPair μ U V) :
    MeasurePreserving (fun x => (U x)⁻¹ * V x) μ (haar n) := by
  unfold HaarPair at h
  have hu : MeasurePreserving U μ (haar n) := measurePreserving_fst.comp h
  have hv : MeasurePreserving V μ (haar n) := measurePreserving_snd.comp h
  have hi : IndepFun U V μ :=
    (indepFun_iff_map_prod_eq_prod_map_map hu.measurable.aemeasurable
      hv.measurable.aemeasurable).mpr (by rw [hu.map_eq,hv.map_eq,h.map_eq])
  exact ⟨hu.measurable.inv.mul hv.measurable,
    Groups.relative_haar hu.measurable hv.measurable hi hu.map_eq hv.map_eq⟩

lemma HaarPair.transverse [IsProbabilityMeasure μ] (h : HaarPair μ U V) :
    ∀ᵐ x ∂μ, Transverse (U x) (V x) := by
  unfold Transverse
  simp only [ae_all_iff]
  intro r j hr hj hjr
  have hh := positive_overlap (frame hr) (frame hj) (frame_iso hr) (frame_iso hj) hjr hr
  filter_upwards [h.relative.quasiMeasurePreserving.ae hh] with x hx
  simp only [overlap_prefix]
  exact hx

lemma regular_ae [IsProbabilityMeasure μ]
    (h : MeasurePreserving (fun x => (U x,V x)) μ ((haar n).prod (haar n))) :
    ∀ᵐ x ∂μ, Regular (U x) (V x) := by
  have hp : HaarPair μ U V := h
  filter_upwards [hp.transverse,hp.flip.transverse] with x hx hy
  exact ⟨hx,hy⟩

end

lemma Regular.flip (h : Regular U V) : Regular V U := ⟨h.reverse,h.direct⟩

lemma Transverse.inside (h : Transverse U V) (hr : r ≤ n) (hj : j ≤ n) (hjr : j ≤ r) :
    ∃ Y : Matrix (Fin n) (Fin (r-j)) ℂ,
      Inside (columns U.val hr) (columns V.val hj) Y :=
  Rotation.inside (columns_iso (unit U) hr) (h hr hj hjr) hjr

lemma Transverse.fixed (h : Transverse U V) (hr : r ≤ n) (hj : j ≤ n) (hjr : j ≤ r)
    (W : Operator n) :
    window (columns U.val hr) (columns V.val hj) * W = W ↔
      screen U.val hr * W = W ∧ screen V.val hj * W = 0 := by
  constructor
  · intro hw
    obtain ⟨X,hX⟩ := h.inside hr hj hjr
    rw [hX.image] at hw
    change plane _ * W = W ∧ plane _ * W = 0
    constructor
    · calc
        _ = plane (columns U.val hr) * (plane X * W) := by rw [hw]
        _ = W := by rw [← Matrix.mul_assoc,nested_plane hX.past,hw]
    · calc
        _ = plane (columns V.val hj) * (plane X * W) := by rw [hw]
        _ = 0 := by rw [← Matrix.mul_assoc,annihilates hX.future,Matrix.zero_mul]
  rintro ⟨ha,hb⟩
  apply window_fixed ha
  have he := congrArg ((columns V.val hj)ᴴ * ·) hb
  rw [screen,← Matrix.mul_assoc,← Matrix.mul_assoc,columns_iso (unit V),Matrix.one_mul,
    Matrix.mul_zero] at he
  exact he

lemma Lattice.E_range (P : Lattice n m w) (h : Regular U V) (i : Fin m) (W : Operator n) :
    P.E U V i * W = W ↔
      screen U.val (P.upper i) * W = W ∧ screen V.val (P.exclude i) * W = 0 :=
  Transverse.fixed h.direct (P.upper i) (P.exclude i) (P.grid_mono (by omega)) W


end Kpz.Profile.UniformColour.Certificate.Square.Rotation
