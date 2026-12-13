import Kpz.Profile.WaveUniformConditional
import Kpz.Profile.WaveUniformQuotientLog
import Kpz.Profile.WaveUniformSuffix

/-!
# Centred logarithms at a vertex

Transport of a complete flag is triangular in the successive
orthonormal frames. Its log diagonal therefore gives a coordinate
that is additive along a path. The same coordinate can be read
from any order leading to the vertex.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {R : ℝ} {s : ι → RowLabel}
  {L : List ι} {i : ι}

omit [NeZero n] in
lemma transport_mul {A B C : SquareMatrix n} (h : (B*C).det ≠ 0) :
    QR.transport (A*B) C = QR.transport A (B*C) * QR.transport B C := by
  rw [QR.transport,QR.transport,QR.transport]
  simp only [Matrix.mul_assoc,sandwich (QR.iso (QR.square h))]

variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n)

def logMean (L : List ι) := (L.map fun i => siteMean (params hs w i).re j).sum

def logVariance (L : List ι) := (L.map fun i => siteVariance (params hs w i).re j).sum

def logCut (L : List ι) (q : Trial n ι) :=
  diagonalLog (QR.transport (rail hs L q.1 w) q.2.val) j - logMean hs w j L

omit [Fintype ι] in
lemma logCut_local (L : List ι) : Supported L (logCut hs w j L) := by
  intro a b W he
  have h : rail hs L a w = rail hs L b w := (side n hs L w).local_eq _ _ he
  simp only [logCut,h]

lemma logCut_measurable (L : List ι) : Measurable (logCut hs w j L) := by
  have ha : Coefficients (fun q : Trial n ι => rail hs L q.1 w) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k =>
      ((side n hs L w).continuous.matrix_elem i k).measurable.comp measurable_fst
  have hb : Coefficients (fun q : Trial n ι => q.2.val) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (Square.Rotation.measurable_entry i k).comp measurable_snd
  exact (((QR.transport_entries ha hb).entry j j).norm.log).sub measurable_const

omit [Fintype ι] in
lemma logCut_nil (q : Trial n ι) : logCut hs w j [] q = 0 := by
  have hz := QR.iso (QR.square (unit_det (unit q.2)))
  simp [logCut,rail,QR.transport,hz,diagonalLog,logMean]

omit [Fintype ι] in
lemma basis_upper (q : Trial n ι) (i : ι) (L : List ι) :
    ((side n hs (i::L) w).basis q).valᴴ * patch (q.1 i).val (params hs w i) *
      ((side n hs L w).basis q).val =
      QR.transport (patch (q.1 i).val (params hs w i)) ((side n hs L w).product q) := by
  change (QR.orth (patch _ _ * rail hs L q.1 w * q.2.val))ᴴ * _ * _ = _
  rw [QR.transport,Matrix.mul_assoc (patch _ _) (rail hs L q.1 w)]
  rfl

omit [Fintype ι] in
theorem logCut_cons (q : Trial n ι) (i : ι) (L : List ι) (hp : IsLine (q.1 i)) :
    logCut hs w j (i::L) q =
      logCut hs w j L q + freshLog (params hs w i).re ((side n hs L w).basis q).val j (q.1 i) := by
  let A := patch (q.1 i).val (params hs w i)
  let B := rail hs L q.1 w
  let C := q.2.val
  have ha := patch_det (q.1 i) (params hs w i)
  have hb : B.det ≠ 0 := (side n hs L w).det q.1
  have hc : C.det ≠ 0 := unit_det (unit q.2)
  have hd := det_mul_ne hb hc
  have ht := QR.transport_upper (det_mul_ne ha hd)
  have he : diagonalLog (QR.transport A (B*C)) j =
      increment (params hs w i).re ((side n hs L w).basis q).val j (q.1 i) := by
    change diagonalLog (QR.transport _ ((side n hs L w).product q)) _ = _
    unfold A
    rw [← basis_upper]
    have hg : (((side n hs (i::L) w).basis q).valᴴ * patch (q.1 i).val (params hs w i) *
        ((side n hs L w).basis q).val).BlockTriangular id := by
      rw [basis_upper]
      exact ht
    obtain ⟨v,hv,he⟩ := hp
    rw [he] at hg ⊢
    exact diagonalLog_increment (unit _) (unit _) hv hg j he
  change diagonalLog (QR.transport (A*B) C) j -
    (siteMean (params hs w i).re j + logMean hs w j L) = _
  rw [transport_mul hd,diagonalLog_mul ht (QR.transport_det ha hd)
    (QR.transport_upper hd) (QR.transport_det hb hc),he,logCut,freshLog]
  dsimp only [B,C]
  ring

omit [Fintype ι] in
theorem logCut_vertex {A B M I : List ι} (h : Separated s I)
    {T V : (ι → Line n) → ι → Line n}
    (ht : Reorders s I (A ++ L) T) (hv : Reorders s I (B ++ M) V)
    (hp : L.Perm M) (hr : 0 < R) (hw : ‖w‖ ≤ 1) (q : Trial n ι) :
    logCut hs w j L (T q.1,q.2) = logCut hs w j M (V q.1,q.2) := by
  have he : logMean hs w j L = logMean hs w j M := (hp.map _).sum_eq
  simp only [logCut,he,rail_vertex hs h ht hv hp hr q.1 w hw]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
