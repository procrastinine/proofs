import Kpz.Ballistic.ColourCenter

/-!
# Counting the central directions

Allowing one extra scalar restores the trace. Reading a scalar at
one index of each block then identifies the enlarged center with all
real functions on the distinct eigenvalues.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalOrder
open Kpz.ThermalDefect.Slots.Rectangular

namespace Colours

variable {d n : ℕ} {S : Kpz.LaxFamily.Setting n d} {p q : Fin n → ℝ}

abbrev Frame.Blocks (F : Frame d) := Set.range F.spec

def Frame.block (F : Frame d) : Fin d → F.Blocks := Set.rangeFactorization F.spec

def Frame.index (F : Frame d) : F.Blocks → Fin d :=
  Function.surjInv (Set.rangeFactorization_surjective (f:=F.spec))

lemma Frame.block_index (F : Frame d) (b : F.Blocks) : F.block (F.index b) = b :=
  Function.surjInv_eq (Set.rangeFactorization_surjective (f:=F.spec)) b

lemma Frame.block_eq (F : Frame d) {i j : Fin d} :
    F.block i = F.block j ↔ F.spec i = F.spec j := Subtype.ext_iff

def Frame.values (F : Frame d) (S : Kpz.LaxFamily.Setting n d) (p : Fin n → ℝ) :
    (Drude.center (algebra S) p × ℝ) →ₗ[ℝ] (F.Blocks → ℝ) where
  toFun x b := entries (F.read S x.1.val) (F.index b) + x.2
  map_add' x y := by
    funext b
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,read,Rep.act_add,map_add,
      Pi.add_apply,entries,Matrix.add_apply,Complex.add_re]
    ring
  map_smul' r x := by
    funext b
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,read,Rep.act_smul,
      map_smul,Pi.smul_apply,entries,Matrix.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,
      RingHom.id_apply]
    ring

variable {F : Frame d} [NeZero d]

lemma values_read (hS : IsDefiningSU S) (hp : F.Adapted S p)
    (x : Drude.center (algebra S) p × ℝ) (i : Fin d) :
    F.values S p x (F.block i) = entries (F.read S x.1) i + x.2 := by
  change entries _ _ + _ = _
  rw [(central_form hS hp x.1.property).2 _ i ((F.block_eq).mp (F.block_index _))]

lemma values_injective (hS : IsDefiningSU S) (hp : F.Adapted S p) :
    Function.Injective (F.values S p) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have he (i : Fin d) : entries (F.read S x.1) i = -x.2 := by
    exact eq_neg_iff_add_eq_zero.mpr (by rw [← values_read hS hp x,hx,Pi.zero_apply])
  have ht := sum_entries (F.read S x.1)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    F.traceless,Complex.zero_re] at ht
  have hz : x.2 = 0 := neg_eq_zero.mp
    ((mul_eq_zero.mp ht).resolve_left (by exact_mod_cast NeZero.ne d))
  refine Prod.ext (Subtype.ext (F.injective S ?_)) hz
  change F.read S x.1 = F.read S 0
  rw [(central_form hS hp x.1.property).1]
  simp only [diagR,he,hz,neg_zero,Complex.ofReal_zero]
  simp [Frame.read,Rep.act_zero]

lemma realize_blocks (hS : IsDefiningSU S) (hp : F.Adapted S p) (l : F.Blocks → ℝ) :
    ∃ q ∈ Drude.center (algebra S) p, ∃ r : ℝ,
      F.read S q = diagR (fun i => l (F.block i) - r) := by
  obtain ⟨q,r,h⟩ := F.realize_shift hS (herm_diagR (fun i => l (F.block i)))
  have he : F.read S q = diagR (fun i => l (F.block i) - r) := by
    rw [eq_sub_iff_add_eq.mpr h.symm,diagR,smul_one_eq_diagonal,diagonal_sub,diagR]
    simp
  exact ⟨q,central_of_form hp he (fun i j hij => by rw [F.block_eq.mpr hij]),r,he⟩

lemma values_surjective (hS : IsDefiningSU S) (hp : F.Adapted S p) :
    Function.Surjective (F.values S p) := by
  intro l
  obtain ⟨q,hq,r,he⟩ := realize_blocks hS hp l
  refine ⟨(⟨q,hq⟩,r),?_⟩
  funext b
  change entries (F.read S q) (F.index b) + r = _
  simp [he,entries,diagR,F.block_index]

theorem center_dimension (hS : IsDefiningSU S) (hp : F.Adapted S p) :
    Module.finrank ℝ (Drude.center (algebra S) p) + 1 = Fintype.card F.Blocks := by
  have h := (LinearEquiv.ofBijective (F.values S p)
    ⟨values_injective hS hp,values_surjective hS hp⟩).finrank_eq
  rwa [Module.finrank_prod,Module.finrank_self,Module.finrank_pi] at h

end Colours

end Kpz.Ballistic
