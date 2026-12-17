import Kpz.ThermalTransport.MarkBounds
import Kpz.ThermalCurrent.MarkedInterval

/-!
# Support and the two cuts at a marked bond

For a test supported inside a prescribed interval, each enlargement
can be used as an exact tensor factor, even after subtracting the
full-chain mean.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n m i j : ℕ} [NeZero d]

/-- The support lies between i (inclusive) and j (exclusive). -/
def Within (X : Obs d n) (i j : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ i → j ≤ a+b → a+b ≤ n → ∃ Z : Obs d b, X = padL d 0 n a b Z

theorem within_pad {o : ℕ} (Y : Obs d m) :
    Within (padL d 0 n o m Y) o (o+m) := by
  intro a b ha hb he
  refine ⟨padL d 0 b (o-a) m Y,?_⟩
  rw [pad_nested he (by omega),Nat.add_sub_of_le ha]

theorem Within.center {X : Obs d n} (hx : Within X i j) (H : Obs d n) (β : ℝ) :
    Within (centered H β X) i j := by
  intro a b ha hb he
  obtain ⟨Z,hz⟩ := hx a b ha hb he
  refine ⟨Z - gibbs H β X • 1,?_⟩
  rw [map_sub,map_smul,Experiment.pad_identity he,centered,hz]

theorem within_box {r : ℕ} {v : Loc d} (hv : Supported v r) (hj : r ≤ j+1) :
    Within (inBox j 0 v) (j+1-r) (j+1+r+1) := by
  have he : inBox j 0 v = padL d 0 (edges j+1) (j+1-r) (2*r+1) (boxMatrix r v) := by
    rw [← Bond.padL_shift 0 (-(j+1:ℤ)),padL_apply,
      show 0 + -(j+1:ℤ) + ((j+1-r:ℕ):ℤ) = -(r:ℤ) by omega]
    change _ = toMat _ _ (emb _ _ (toMat (-(r:ℤ)) (2*r+1) (v:Hs d)))
    rw [emb_eq_of_mem hv]
    simp only [inBox,zero_add,zero_sub]
  rw [he,show j+1+r+1 = (j+1-r)+(2*r+1) by omega]
  exact within_pad _

theorem covariance_center (η : Bond d) (β : ℝ) (X Y : Obs d n) :
    covariance (η.HZ 0 n) X Y β = gibbs (η.HZ 0 n) β ((centered (η.HZ 0 n) β X)ᴴ * Y) := by
  rw [covariance,connected,centered,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,gibbs_sub,
    gibbs_smul,Complex.star_def,gibbs_star _ _ _ (η.HZ_conjTranspose _ _)]

theorem freeNorm_center (η : Bond d) (β : ℝ) (X : Obs d n) :
    freeNorm η β (centered (η.HZ 0 n) β X) = deviation (η.HZ 0 n) β X := by
  rw [deviation,centered_pair _ _ _ _ (η.HZ_conjTranspose _ _)]
  rfl

namespace Renewal

variable (η : Bond d) (β : ℝ) (l r : ℕ) (u : Mark)

omit [NeZero d] in
private theorem self_length (P : Segment d) : P.atLength P.len = P.mat := by
  simp [Segment.atLength]

theorem density_first :
    density η β l r ((l-Mark.left u)+(Mark.width u+(r-Mark.right u))) u =
      tensor (freeState η β (l-Mark.left u))
        (tensor (Mark.matrix η β u) (freeState η β (r-Mark.right u))) := by
  rw [density,Mark.ambient,Insertion.segment_eq]
  exact self_length _

theorem density_last :
    density η β l r (((l-Mark.left u)+Mark.width u)+(r-Mark.right u)) u =
      tensor (tensor (freeState η β (l-Mark.left u)) (Mark.matrix η β u))
        (freeState η β (r-Mark.right u)) := by
  rw [density,Mark.ambient,← Segment.join_assoc,Insertion.segment_eq]
  exact self_length _

end Renewal
end Kpz.ThermalTransport
