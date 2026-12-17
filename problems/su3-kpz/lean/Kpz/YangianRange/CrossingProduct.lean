import Kpz.YangianRange.CrossingTwist

/-!
# Product rule for the intertwining equation

When two invariant rows are joined, each of the two mixed twists
couples a spectator to the sum of the spins on the other row. It
therefore commutes past that row, leaving only its own defect.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

lemma defect_product {ι : Type} [Fintype ι] [DecidableEq ι] (D J K H L U X Y : Mat ι)
    (hK : Commute X K) (hJ : Commute Y J) (hU : Commute X (H+U))
    (hL : Commute Y (U-L)) (z : ℂ) :
    defect z D (J+K+U) (L+H) (Y*X) =
      defect z D K H Y * X + Y * defect z D J L X := by
  have h : adM (J+K+U) (Y*X) - ((L+H)*(Y*X)+(Y*X)*(L+H)) =
      (adM K Y - (H*Y + Y*H)) * X + Y * (adM J X - (L*X + X*L)) := by
    have h₁ := congrArg (· * X) hJ.eq
    have h₂ := congrArg (Y * ·) hK.eq
    have h₃ := congrArg (Y * ·) hU.eq
    have h₄ := congrArg (· * X) hL.eq
    simp only [ad_apply,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_assoc] at h₁ h₂ h₃ h₄ ⊢
    exact by linear_combination (norm := abel) -h₁ - h₂ - h₃ - h₄
  rw [defect,defect,defect,h,ad_mul,smul_add,Matrix.add_mul,Matrix.mul_add,
    smul_mul_assoc,mul_smul_comm]
  abel

lemma commute_front (X : register d n) (Y : Obs d m) :
    Commute (pad (n+m) 0 X) (phys (back n m Y)) := by
  apply ext_blocks
  intro a b
  rw [block_right,block_left,block_pad]
  exact (commute_parts (block a b X) Y).eq

lemma commute_back (X : Obs d n) (Y : register d m) :
    Commute (pad (n+m) n Y) (phys (front n m X)) := by
  apply ext_blocks
  intro a b
  rw [block_right,block_left,block_pad]
  exact (commute_parts X (block a b Y)).symm.eq

lemma padded_sym {X : register d m} (hx : Symmetric V X) (h : o+m ≤ n) (a : Fin N) :
    Commute (pad n o X) (source V n a + pad n o (target V m a)) := by
  rw [← source_pad (m:=m) (o:=o),← map_add,commute_iff_eq,← pad_mul _ _ h,← pad_mul _ _ h]
  exact congrArg (pad n o) (hx a).symm.eq

lemma variation_join {X : register d n} {Y : register d m}
    (hx : Symmetric V X) (hy : Symmetric V Y) (z : ℂ) (a : Fin N) :
    variation V z a (pad (n+m) n Y * pad (n+m) 0 X) =
      pad (n+m) n (variation V z a Y) * pad (n+m) 0 X +
        pad (n+m) n Y * pad (n+m) 0 (variation V z a X) := by
  let Dl := fun b => pad (n+m) 0 (target V n b)
  let Dr := fun b => pad (n+m) n (target V m b)
  have hxr (b : Fin N) : Commute (pad (n+m) 0 X) (Dr b) := by
    unfold Dr target phys
    rw [pad_site]
    exact commute_front X _
  have hyl (b : Fin N) : Commute (pad (n+m) n Y) (Dl b) := by
    unfold Dl target phys
    rw [pad_site]
    exact commute_back _ Y
  have hd (b c : Fin N) : Dl c * Dr b = Dr b * Dl c := by
    unfold Dl Dr target phys
    rw [pad_site,pad_site,← map_mul,← map_mul]
    exact congrArg (siteHom (Fin d) (Cfg d (n+m))) (commute_parts _ _).eq
  rw [var_pad V (by omega),var_pad V (by omega),variation,current_split,edge_split]
  apply defect_product
  · rw [current,map_smul,phys,pad_site]
    exact (commute_front _ _).smul_right _
  · rw [current,map_smul,phys,pad_site]
    exact (commute_back _ _).smul_right _
  · rw [edge_pad _ _ (by omega)]
    exact commute_twist_sum (L:=source V (n+m)) (R:=Dl) (T:=Dr)
      (padded_sym hx (by omega)) hxr a
  rw [edge_pad _ _ (by omega)]
  have ht := commute_twist_sum (G:=G) (L:=source V (n+m)) (R:=Dr) (T:=Dl)
    (padded_sym hy (by omega)) hyl a
  rw [← neg_neg (twist G Dr Dl a),← twist_flip hd] at ht
  exact (by rw [← neg_sub,sub_eq_add_neg]; exact ht.neg_right)

end Kpz.Yangian.Range.Crossing
