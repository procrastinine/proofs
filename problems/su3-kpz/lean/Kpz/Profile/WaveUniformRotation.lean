import Kpz.Profile.WaveUniformProbe
import Kpz.Profile.WaveUniformJointLaw

/-!
# Joint rotations of a rectangular array

Conjugating every plane in a list conjugates its ordered matrix
product. Uniqueness of the reordering at separated rapidities gives
the same equivariance for each outgoing plane and therefore for the
difference of the currents at the two corners.
-/

noncomputable section

open MeasureTheory Matrix Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n] {ι : Type} {s : ι → RowLabel} {L M : List ι}

def jointly (u : unitaryGroup (Fin n) ℂ) (p : ι → Plane (Fin n)) (i : ι) :=
  rotatePlane u (p i)

lemma rotate_product (s : ι → RowLabel) (u : unitaryGroup (Fin n) ℂ)
    (p : ι → Plane (Fin n)) (L : List ι) (z : ℂ) :
    product s L (jointly u p) z = u.val * product s L p z * u.valᴴ := by
  have hu : u.valᴴ * u.val = 1 := UnitaryGroup.star_mul_self u
  have hv := mul_eq_one_comm.mp hu
  induction L with
  | nil => simp [product_nil,hv]
  | cons i L ih =>
    have hi : (s i).factor (jointly u p i).val z * u.val =
        u.val * (s i).factor (p i).val z := by
      change (s i).factor (u.val * (p i).val * u.valᴴ) z * u.val = _
      rw [RowLabel.factor,RowLabel.factor,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,
        Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
        Matrix.mul_assoc _ u.valᴴ,hu,Matrix.mul_one]
    rw [product_cons,product_cons,ih,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,
      ← Matrix.mul_assoc]

lemma rotate_current (s : ι → RowLabel) (u : unitaryGroup (Fin n) ℂ)
    (p : ι → Plane (Fin n)) (L : List ι) :
    current s L (jointly u p) = u.val * current s L p * u.valᴴ := by
  have hu : u.valᴴ * u.val = 1 := UnitaryGroup.star_mul_self u
  have hv := mul_eq_one_comm.mp hu
  induction L with
  | nil => simp [current]
  | cons i L ih =>
    change spin s (jointly u p) i + current s L (jointly u p) =
        u.val * (spin s p i + current s L p) * u.valᴴ
    rw [ih,Matrix.mul_add,Matrix.add_mul,spin,spin,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hv]
    rfl

lemma commute {T : (ι → Plane (Fin n)) → ι → Plane (Fin n)}
    (ht : Reorders s L M T) (hs : Separated s L)
    (u : unitaryGroup (Fin n) ℂ) (p : ι → Plane (Fin n)) :
    T (jointly u p) = jointly u (T p) := by
  funext i
  by_cases hi : i ∈ L
  · refine product_unique s (hs.perm ht.perm) ?_ i (ht.perm.mem_iff.mp hi)
    intro j _
    rw [ht.factors,rotate_product,rotate_product,ht.factors]
  rw [ht.fixed _ _ hi,jointly,jointly,ht.fixed _ _ hi]

lemma current_traceless (s : ι → RowLabel) (L : List ι) (p : ι → Plane (Fin n))
    (hp : ∀ i, IsLine (p i)) : trace (current s L p) = 0 := by
  induction L with
  | nil => simp [current]
  | cons i L ih =>
    obtain ⟨v,hv,he⟩ := hp i
    change trace (spin s p i + current s L p) = 0
    rw [trace_add,ih,spin,trace_smul,trace_sub,trace_smul,he,trace_mul_comm,hv]
    simp [NeZero.ne n]

variable [Fintype ι] (D : Rectangle n s L M)

theorem Rectangle.invariant (hs : Separated s (L ++ M)) :
    Probe.Invariant (ArrayLaw n ι) (difference s L M D.map) := by
  intro U hu
  let u : unitaryGroup (Fin n) ℂ := ⟨U,mem_unitaryGroup_iff.mpr (mul_eq_one_comm.mp hu)⟩
  refine ⟨jointly u,measurePreserving_pi _ _ (f := fun _ => rotatePlane u)
    (fun _ => orbitLaw_invariant (basePlane n) u),fun p => ?_⟩
  rw [difference,commute D.order hs,rotate_current,rotate_current,difference,Matrix.mul_sub,
    Matrix.sub_mul]

theorem Rectangle.one_probe (hn : 1 < n) (hs : Separated s (L ++ M))
    {Q : SquareMatrix n} (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n) :
    (∫ p, scalar Q (difference s L M D.map p)^2 ∂ArrayLaw n ι) =
      duration n s L + duration n s M - 2 * D.covariance := by
  have hc := difference_continuous L M s D.continuous
  have hi := Probe.norm hn hc (D.invariant hs) (Filter.Eventually.of_forall (fun p => by
      rw [IsHermitian,difference,conjTranspose_sub,current_adjoint,current_adjoint]))
    (by
      filter_upwards [array_lines (n := n) (ι := ι),
        D.uniform.quasiMeasurePreserving.ae array_lines] with p hp hq
      rw [difference,trace_sub,current_traceless s L p hp,current_traceless s M _ hq,sub_self])
    hq hz hm
  have hd := D.variance hn
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  apply mul_left_cancel₀ (show (n:ℝ)^2-1 ≠ 0 by nlinarith)
  rw [hi]
  have he : (n:ℝ)^2 * (1 - ((n:ℝ)^2)⁻¹) = n^2-1 := by field_simp
  rw [← he,mul_assoc,← hd]
  field_simp

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
