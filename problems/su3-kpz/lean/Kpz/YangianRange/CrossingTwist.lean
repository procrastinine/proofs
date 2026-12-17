import Kpz.YangianRange.CrossingLift
import Kpz.YangianRange.CartanFormula

/-!
# The coproduct for the level-one intertwining equation

Use half the ordered spin so its cross term is exactly the twist
of the two total spins. This also agrees with the one-site gate
equation in the auxiliary variable.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Coproduct

def source (V : Rep G (Fin d)) (m : ℕ) (a : Fin N) := aux m (V.T a)

def target (V : Rep G (Fin d)) (m : ℕ) (a : Fin N) := phys (sumSpin (V.T a) m)

def current (V : Rep G (Fin d)) (m : ℕ) (a : Fin N) : register d m :=
  (1/2 : ℂ) • phys (ordered V (V.T a) m)

def edge (V : Rep G (Fin d)) (m : ℕ) (a : Fin N) : register d m :=
  twist G (source V m) (target V m) a

def defect (z : ℂ) {ι : Type} [Fintype ι] [DecidableEq ι] (D J H X : Mat ι) : Mat ι :=
  adM D X + z • (adM J X - (H * X + X * H))

def variation (V : Rep G (Fin d)) (z : ℂ) (a : Fin N) (X : register d m) :=
  defect z (source V m a) (current V m a) (edge V m a) X

lemma source_pad (V : Rep G (Fin d)) (a : Fin N) :
    pad n o (source V m a) = source V n a := by rw [source,aux,pad_aux]; rfl

lemma target_split (V : Rep G (Fin d)) (a : Fin N) :
    target V (n+m) a = pad (n+m) 0 (target V n a) + pad (n+m) n (target V m a) := by
  rw [target,target,target,phys,phys,phys,split_spin,map_add,pad_site,pad_site]

lemma edge_pad (V : Rep G (Fin d)) (a : Fin N) (h : o+m ≤ n) :
    pad n o (edge V m a) = twist G (source V n) (fun b => pad n o (target V m b)) a := by
  simp only [edge,twist,map_sum,map_smul,pad_mul _ _ h,source_pad]

lemma edge_split (V : Rep G (Fin d)) (a : Fin N) :
    edge V (n+m) a = pad (n+m) 0 (edge V n a) + pad (n+m) n (edge V m a) := by
  rw [edge_pad _ _ (by omega),edge_pad _ _ (by omega)]
  simp only [edge,twist,target_split V (n:=n) (m:=m),Matrix.mul_add,smul_add,sum_add_distrib]

lemma current_split (V : Rep G (Fin d)) (a : Fin N) :
    current V (n+m) a = pad (n+m) 0 (current V n a) + pad (n+m) n (current V m a) +
      twist G (fun c => pad (n+m) 0 (target V n c))
        (fun b => pad (n+m) n (target V m b)) a := by
  simp only [current,phys,split_ordered V _ n m,map_add,map_smul,pad_site,smul_add]
  congr 1
  have ht (b : Fin N) :
      sumSpin (adM (V.T b) (V.T a)) n =
      Complex.I • ∑ c, (G.f b a c : ℂ) • sumSpin (V.T c) n := by
    rw [← spin_apply,ad_apply,V.comm,map_smul,map_sum]
    simp only [map_smul,spin_apply]
  simp only [tensor_eq,ht,map_sum,map_smul,map_mul,Finset.sum_mul,smul_mul_assoc,Finset.smul_sum,
    twist,target,phys,pad_site,front,back,smul_smul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [G.f_anti a b c,Complex.ofReal_neg]
  congr 1
  linear_combination (G.f a b c:ℂ) / 2 * Complex.I_mul_I

lemma var_pad (V : Rep G (Fin d)) (h : o+m ≤ n) (a : Fin N) (z : ℂ)
    (X : register d m) :
    pad n o (variation V z a X) = defect z (source V n a)
      (pad n o (current V m a)) (pad n o (edge V m a)) (pad n o X) := by
  simp only [variation,defect,ad_apply,map_add,map_sub,map_smul,pad_mul _ _ h,source_pad]

omit [NeZero d] in
lemma variation_sub (V : Rep G (Fin d)) (a : Fin N) (z : ℂ) (X Y : register d m) :
    variation V z a (X-Y) = variation V z a X - variation V z a Y := by
  simp only [variation,defect,map_sub,Matrix.mul_sub,Matrix.sub_mul,smul_sub,smul_add]
  abel

omit [NeZero d] in
lemma singleton_equation {z : ℂ} (hz : z ≠ 0) {R : Two d} (hr : relation V V.T z⁻¹ R)
    (a : Fin N) : variation V z a (thA (0:Fin 1) R) = 0 := by
  have he : edge V 1 a = thA (0:Fin 1) (tilt V V.T a) := by
    simp only [edge,tilt,source,aux,target,phys,twist,map_sum,map_smul,map_mul,thA_aux,
      thA_site,sumSpin,Fin.sum_univ_one]
  have h := congrArg (thA (0:Fin 1)) (hr a)
  rw [map_smul,ad_apply,map_sub,map_mul,map_mul,thA_aux,map_add,map_mul,map_mul] at h
  rw [variation,defect,current,single_ordered,phys,map_zero,smul_zero,ad_apply (0:_),
    Matrix.zero_mul,Matrix.mul_zero,sub_zero,zero_sub,he,add_comm (thA 0 (tilt _ _ _)*_),
    ← h,smul_neg,smul_inv_smul₀ hz]
  exact add_neg_cancel _

end Kpz.Yangian.Range.Crossing
