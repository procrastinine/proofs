import Kpz.YangianRange.CrossingError
import Kpz.ThermalCurrent.VertexLocal

/-!
# Adding a site to an auxiliary trace

At one end a new site acts on the test matrix in the trace. At the
other end, crossing allows the site to be removed altogether. These
two composition rules keep track of an arbitrary insertion on the
shorter interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

abbrev Tests (d m : ℕ) := One d →ₗ[ℂ] Obs d m

def route (R W : Two d) (U : One d) : Tests d m →ₗ[ℂ] Obs d (m+1) where
  toFun C := ∑ a, ∑ b, loc 0 (block a b (sandwich R W U)) *
    suffixPad (C (Matrix.single a b 1))
  map_add' C D := by
    simp only [LinearMap.add_apply,suffixPad,map_add,Matrix.mul_add,Finset.sum_add_distrib]
  map_smul' z C := by
    simp only [LinearMap.smul_apply,suffixPad,map_smul,Matrix.mul_smul,Finset.smul_sum,
      RingHom.id_apply]

lemma route_apply (R W : Two d) (U : One d) (C : Tests d m) :
    route R W U C = ∑ a, ∑ b, loc 0 (block a b (sandwich R W U)) *
      suffixPad (C (Matrix.single a b 1)) := rfl

lemma route_one (U : One d) (C : Tests d m) :
    route 1 1 U C = suffixPad (C U) := by
  simp only [route_apply,sandwich,Matrix.one_mul,Matrix.mul_one,block_aux,loc_smul,loc_one,
    Matrix.smul_mul]
  conv_rhs => rw [Matrix.matrix_eq_sum_single U]
  simp only [suffixPad,map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← map_smul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

lemma first_commutes (Y : One d) (M : register d m) :
    Commute (phys (loc (0:Fin (m+1)) Y)) (pad (m+1) 1 M) := by
  refine ext_blocks fun a b => ?_
  rw [block_left,block_right,block_pad]
  exact (commute_separate ((loc_before (0:Fin (m+1)) Y).weaken
    (show (0:Fin (m+1)).val+1 ≤ 1 by simp)) (pad_after (block a b M))).eq

lemma channel_first (R W : Two d) (M N : register d m) (U : One d) :
    channel (pad (m+1) 1 M * thA 0 R) (thA 0 W * pad (m+1) 1 N) U =
      route R W U (channel M N) := by
  have h (Y : One d) (T : One d) :
      ptrAL (pad (m+1) 1 M * thA 0
        (siteHom (Fin d) _ Y * auxHom (Fin d) _ T) * pad (m+1) 1 N) =
      loc 0 Y * suffixPad (channel M N T) := by
    have hc := (first_commutes Y M).eq
    unfold phys at hc
    rw [map_mul (thA _),thA_site,thA_aux,← mul_assoc,← hc,
      mul_assoc (siteHom _ _ _),mul_assoc (siteHom _ _ _),ptrAL_apply,ptrA_siteHom_mul,
      suffixPad,channel_apply,ptrAL_apply,← ptrA_pad,sandwich,pad_mul _ _ (by omega),
      pad_mul _ _ (by omega),pad_aux]
  have he : sandwich (pad (m+1) 1 M * thA 0 R) (thA 0 W * pad (m+1) 1 N) U =
      pad (m+1) 1 M * thA 0 (sandwich R W U) * pad (m+1) 1 N := by
    simp only [sandwich,map_mul,thA_aux,mul_assoc]
  rw [channel_apply,he]
  conv_lhs => rw [decompose (sandwich R W U)]
  simp only [map_sum,Matrix.mul_sum,Matrix.sum_mul,h,route_apply]

omit [NeZero d] in
lemma unit_trace (U : One d) : ptrA (aux m U) = ntr U • (1 : Obs d m) := by
  change trL (U ⊗ₖ (1 : Obs d m)) = _
  rw [trL_kron]

omit [NeZero d] in
lemma unit_channel (U : One d) :
    channel (1 : register d m) 1 U = ntr U • (1 : Obs d m) := by
  rw [channel_apply,sandwich,Matrix.one_mul,Matrix.mul_one,ptrAL_apply]
  exact unit_trace U

variable {R W : Two d} {c : ℂ}

lemma last_trace (h : ∀ U, channel R W U = (ntr U * c) • 1)
    (M : register d m) :
    ptrAL (thA (Fin.last m) R * pad (m+1) 0 M * thA (Fin.last m) W) =
      c • prefixPad (ptrAL M) := by
  have he (Y : Obs d m) (U : One d) :
      ptrAL (thA (Fin.last m) R * pad (m+1) 0
        (siteHom (Fin d) _ Y * auxHom (Fin d) _ U) * thA (Fin.last m) W) =
      c • prefixPad (ptrAL (siteHom (Fin d) _ Y * auxHom (Fin d) _ U)) := by
    have hc : Commute (siteHom (Fin d) _ (padL d 0 (m+1) 0 m Y)) (thA (Fin.last m) R) :=
      commute_siteHom_thA ((pad_before Y) _ (by simp)) _
    have hs := h U
    rw [channel_apply,ptrAL_apply] at hs
    have hh : thA (Fin.last m) R * auxHom (Fin d) (Cfg d (m+1)) U * thA (Fin.last m) W =
        thA (Fin.last m) (sandwich R W U) := by rw [sandwich,map_mul,map_mul,thA_aux]
    rw [pad_mul _ _ (by omega),pad_site,pad_aux,← mul_assoc,← hc.eq,
      mul_assoc (siteHom _ _ _),mul_assoc (siteHom _ _ _),hh,ptrAL_apply,
      ptrA_siteHom_mul,ThermalCurrent.ptrA_vertex,hs,loc_smul,loc_one,
      ptrAL_apply,ptrA_siteHom_mul,unit_trace,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.mul_one,prefixPad,map_smul,smul_smul,mul_comm]
  rw [decompose M]
  simp only [map_sum,Matrix.mul_sum,Matrix.sum_mul,he,prefixPad,Finset.smul_sum]

lemma channel_last (h : ∀ U, channel R W U = (ntr U * c) • 1)
    (M N : register d m) (U : One d) :
    channel (thA (Fin.last m) R * pad (m+1) 0 M) (pad (m+1) 0 N * thA (Fin.last m) W) U =
      c • prefixPad (channel M N U) := by
  have he : sandwich (thA (Fin.last m) R * pad (m+1) 0 M)
        (pad (m+1) 0 N * thA (Fin.last m) W) U =
      thA (Fin.last m) R * pad (m+1) 0 (sandwich M N U) * thA (Fin.last m) W := by
    rw [sandwich,sandwich,pad_mul _ _ (by omega),pad_mul _ _ (by omega),pad_aux]
    simp only [mul_assoc]
  rw [channel_apply,he,last_trace h,channel_apply]

lemma route_scalar (h : ∀ U, channel R W U = (ntr U * c) • 1) (U : One d) :
    route R W U (channel (1 : register d m) 1) =
      c • prefixPad (channel (1 : register d m) 1 U) := by
  have hs := h U
  rw [channel_apply,ptrAL_apply] at hs
  rw [← channel_first,pad_one,Matrix.one_mul,Matrix.mul_one,
    channel_apply,sandwich,← thA_aux (α:=Fin d) (d:=d) (0:Fin (m+1)),
    ← map_mul (thA _),← map_mul (thA _),ptrAL_apply,ThermalCurrent.ptrA_vertex,
    ← sandwich,hs,loc_smul,loc_one,unit_channel,prefixPad,map_smul,padL_one,smul_smul,mul_comm]

end Kpz.Yangian.Range.Crossing
