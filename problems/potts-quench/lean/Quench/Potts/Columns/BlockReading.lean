module

public import Quench.Potts.Columns.BlockLocality
public import Quench.Kubo.Mirror
public import Quench.Kubo.LocalPerturbation

/-!
# Identifying a translated detector with the homogeneous release
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)

open Kubo Kubo.Locality NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero n]

def shiftBy (i : Fin n) : Equiv.Perm (Ω n) :=
  (Equiv.addLeft i).arrowCongr (Equiv.refl C)

omit [Fintype C] in
theorem translate_recolour (i j : Fin n) (x y : Ω n) :
    recolour j ((shiftBy i).symm x) ((shiftBy i).symm y) = recolour (i+j) x y := by
  unfold recolour
  exact Finset.prod_equiv (Equiv.addLeft i) (fun k => by simp) (fun _ _ => rfl)

variable (C) in
theorem translate_H (i : Fin n) :
    reindexAlgEquiv ℝ ℝ (shiftBy i) (H (C := C) (finRotate n)) = H (finRotate n) := by
  ext x y
  change H (finRotate n) ((shiftBy i).symm x) ((shiftBy i).symm y) = _
  simp only [H,translate_recolour]
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
  change (2-q C*δ (y (i+j)) (y (i + finRotate n j))) * _ - _ =
    (2-q C*δ (y (i+j)) (y (finRotate n (i+j)))) * _ - _
  simp [add_assoc,δ]

theorem translate_core (β : ℝ) (a : C → ℝ) (i : Fin n) :
    reindexAlgEquiv ℝ ℝ (shiftBy i) (core β a n) = core β a n := by
  rw [core,G,map_add,map_smul,map_sub,map_smul,map_one,translate_H]
  congr 1
  ext x y
  change (Matrix.diagonal fun u : Ω n => ∑ k, a (u k)) ((shiftBy i).symm x)
      ((shiftBy i).symm y) = _
  simp only [diagonal_apply,Equiv.apply_eq_iff_eq]
  split
  · exact Equiv.sum_comp (Equiv.addLeft i) (fun k => a (x k))
  rfl

theorem translate_site (f : C → ℝ) (i : Fin n) :
    reindexAlgEquiv ℝ ℝ (shiftBy i) (Twist.site 0 f) = Twist.site i f := by
  ext x y
  change Twist.site 0 f ((shiftBy i).symm x) ((shiftBy i).symm y) = _
  simp only [Twist.site,diagonal_apply,Equiv.apply_eq_iff_eq]
  split
  · exact congrArg (f ∘ x) (add_zero i)
  rfl

theorem translate_trace (β b t : ℝ) (f a : C → ℝ) (i : Fin n) :
    trace (detector b t f i * exp (X β a n)) =
    trace (detector b t f 0 * exp (X β a n)) := by
  let e := shiftBy (C := C) i
  have hu (t : ℝ) : reindexAlgEquiv ℂ ℂ e (unitary C n t) = unitary C n t := by
    rw [Kubo.unitary,reindex_exp,map_smul,reindex_complex,translate_H]
  have hd : reindexAlgEquiv ℂ ℂ e (detector b t f 0) = detector b t f i := by
    rw [detector,detector,moved,moved,map_mul,map_mul,hu,hu,
      RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,embed_apply,reindex_complex,
      translate_site,RCLike.real_smul_eq_coe_smul (K := ℂ),embed_apply]
  have hx : reindexAlgEquiv ℂ ℂ e (X β a n) = X β a n := by
    rw [X,embed_apply,reindex_complex,translate_core]
  rw [← reindex_trace e (detector b t f 0 * exp (X β a n)),map_mul,hd,reindex_exp,hx]

variable [Nonempty C]

def field (β h : ℝ) (g : C → ℝ) (x : C) :=
  β * (bulkEnergy C - 2) + β * h * g x

omit [NeZero n] in
theorem core_field (β h : ℝ) (g : C → ℝ) (n : ℕ) :
    core β (field β h g) n = β • ((n * bulkEnergy C) • (1 : Matrix (Ω n) (Ω n) ℝ) -
      H (finRotate n) + h • spinField (fun _ => g)) := by
  rw [core,G,Fintype.card_fin,Arcs.source_matrix]
  ext x y
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,
    smul_eq_mul,Matrix.diagonal_apply,Arcs.source,field,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  split <;> ring

omit [NeZero n] in
theorem X_field (β h : ℝ) (g : C → ℝ) (n : ℕ) :
    X β (field β h g) n =
      exponent C n β + embed (Ω n) (β • (h • spinField (fun _ => g))) := by
  rw [X,core_field,smul_add,map_add,exponent]

theorem physical (β h b t : ℝ) (f g : C → ℝ) (i : Fin n) :
    (trace (detector b t f i * exp (X β (field β h g) n)) /
      ((Z β (field β h g) n : ℝ) : ℂ)).re =
    b * spatial β t f n (fun _ => g) h := by
  rw [translate_trace,Z,massTrace,X,core_field,← embed_exp,embed_trace,Complex.ofReal_re,
    Complex.div_ofReal_re,detector,mark_reading,spatial,released_eq,prepared,mul_div_assoc]

end Quench.Potts.Spatial.Slab
end
