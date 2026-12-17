import Kpz.ThermalFlow.SmoothPath
import Kpz.ThermalCurrent.VertexLaurentSlots
import Kpz.ThermalCells.CellSweep

/-!
# Averaging in a larger register

An observable can depend on the spin of an incoming register.
Its first commutators suffice to control the change of its physical
expectation. Requiring this estimate for any embedding of the register
allows the estimates of consecutive sweeps to be added.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


def Slow (S : Set (Mat α)) (E : ℝ) (U : Joint α d n) : Prop :=
  ∀ Z ∈ S, ‖adM (auxHom α _ Z) U‖ ≤ E

def Mean (P : Obs d n) (S : Set (Mat α)) (U : Joint α d n) (M L : ℝ) : Prop :=
  ∀ {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] (f : Emb α γ)
    {E : ℝ}, 0 ≤ E → ∀ X : Joint γ d n, Slow (f '' S) E X →
      ‖contract P ((extendStar _ f U)ᴴ * X * extendStar _ f U) - contract P X‖ ≤
        M * ‖X‖ + L * E

def join (S : Set (Mat α)) (T : Set (Mat γ)) : Set (Mat (α × γ)) :=
  (auxHom α γ) '' S ∪ (siteHom α γ) '' T

lemma extend_left (f : Emb (α × γ) ι) (U : Joint α d n) :
    extendStar _ f (eA2 γ U) = extendStar _ (f.comp (auxStar α γ)) U := by
  rw [← extendStar_comp]
  apply congrArg
  apply blkM_ext
  intro i j
  rw [extendStar_entry]
  ext ⟨a,b⟩ ⟨c,e⟩
  exact eA2_apply U a c b e i j

lemma extend_right (f : Emb (α × γ) ι) (W : Joint γ d n) :
    extendStar _ f (eB2 α W) = extendStar _ (f.comp (siteStar α γ)) W := by
  rw [← extendStar_comp]
  apply congrArg
  apply blkM_ext
  intro i j
  rw [extendStar_entry]
  ext ⟨a,b⟩ ⟨c,e⟩
  change eB2 α W ((a,b),i) ((c,e),j) = siteHom α γ (blkM W i j) (a,b) (c,e)
  rw [eB2_apply,siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]
  rfl

lemma ad_embed (f : Emb α γ) (Z : Mat α) (Y : Joint α d n) :
    adM (auxHom γ _ (f Z)) (extendStar _ f Y) =
      extendStar _ f (adM (auxHom α _ Z) Y) := by
  rw [ad_apply,ad_apply,map_sub,map_mul,map_mul,extendStar_aux]

lemma emb_unitary (f : Emb α γ) (hu : Uᴴ * U = 1) :
    (extendStar _ f U)ᴴ * extendStar _ f U = 1 := by
  rw [← star_adj,← map_mul,hu,map_one]

lemma ad_conj {δ : Type} [Fintype δ] [DecidableEq δ] [Nonempty δ] {Z D : Mat δ}
    (hu : Dᴴ * D = 1) (hc : Commute Z D) (X : Mat δ) :
    ‖adM Z (Dᴴ * X * D)‖ ≤ ‖adM Z X‖ := by
  have hd := (comm_conjTranspose_of_unitary (mul_eq_one_comm.mp hu) hc.symm).symm
  rw [ad_mul,ad_mul,ad_eq_zero hc.eq,ad_eq_zero hd.eq,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero]
  exact sandwich_norm hu _

lemma Mean.combine [NeZero d] (h : Mean P S U M L) {M' L' : ℝ} (g : Mean P T W M' L')
    (hw : Wᴴ * W = 1) (hm : 0 ≤ M) :
    Mean P (join S T) (eB2 α W * eA2 γ U) (M+M') (L+L') := by
  intro δ _ _ _ f E hE X hx
  let B := extendStar (Cfg d n) f (eB2 α W)
  have hb : Bᴴ * B = 1 := by
    rw [show B = _ from extend_right f W]
    exact emb_unitary _ hw
  have hw' : Slow (f.comp (siteStar α γ) '' T) E X := by
    rintro _ ⟨Z,hZ,rfl⟩
    exact hx _ ⟨_,Or.inr ⟨Z,hZ,rfl⟩,rfl⟩
  have hu' : Slow (f.comp (auxStar α γ) '' S) E (Bᴴ * X * B) := by
    rintro _ ⟨Z,hZ,rfl⟩
    have hc : Commute B (auxHom _ _ ((f.comp (auxStar α γ)) Z)) := by
      have H := (commute_eB2 W Z).map (extendStar _ f)
      rw [extendStar_aux] at H
      exact H
    exact (ad_conj hb hc.symm _).trans (hx _ ⟨_,Or.inl ⟨Z,hZ,rfl⟩,rfl⟩)
  have h₁ := h _ hE _ hu'
  have h₂ := g _ hE _ hw'
  rw [← extend_left] at h₁
  rw [← extend_right] at h₂
  have e (D J : Joint δ d n) : (D*J)ᴴ * X * (D*J) = Jᴴ * (Dᴴ * X * D) * J := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [map_mul (extendStar _ f),e]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (contract P (Bᴴ * X * B)) _).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sandwich_norm hb X) hm)
    le_rfl) le_rfl).trans_eq (by ring)

end Kpz.ThermalFlow
