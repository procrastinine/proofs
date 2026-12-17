import Kpz.ThermalTransport.ExtensionTail

/-!
# Fixed local seeds for the two physical sweeps

Once the rightmost site of the input has been passed, only a left
extension is needed. For the physical sweep we take as a seed the
input swept across its support. For the cut we start by sweeping the
register generator across the site at the origin.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState Filter
open scoped Topology

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d n r k : ℕ} [NeZero d]
    (R : Gate α d)

/-- Local approximation after k fresh sites to the left of a seed on
the box of radius r. -/
def projection (r : ℕ) (A : Joint α d (2*r+1)) (k : ℕ) : Loc d :=
  ⟨emb (-(↑(k+r):ℤ)) (k+2*r+1) (ptrA (intrinsic R A k)),emb_mem_Loc _ _ _⟩

theorem projection_eq (A : Joint α d (2*r+1)) (h : k+r ≤ n+1) :
    siteBox α n (projection R r A k) =
      siteHom α _ (ptrA (stage R A (edges n) (n+1-r) k)) := by
  rw [stage,ptrA_pad,← Bond.padL_shift 0 (0-((n:ℤ)+1)),zero_add,padL_apply,
    show 0-((n:ℤ)+1)+((n+1-r-k:ℕ):ℤ) = -(↑(k+r):ℤ) by omega]
  rfl

omit [NeZero d] in
theorem clip_right {Y : Obs d n} (hY : Before k Y) (hk : k ≤ n) :
    (R.Uk k)ᴴ * siteHom α _ Y * R.Uk k = R.Ugᴴ * siteHom α _ Y * R.Ug := by
  rw [← R.Uk_eq_Ug]
  suffices h : ∀ p, k ≤ p → p ≤ n →
      (R.Uk k)ᴴ * siteHom α _ Y * R.Uk k = (R.Uk p)ᴴ * siteHom α _ Y * R.Uk p from
    h n hk le_rfl
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ p hp ih =>
    intro hn
    have hc := R.commute_siteHom_Rg (j := (⟨p,hn⟩ : Fin n)) (Y := Y)
      (fun a b => hY _ hp a b)
    rw [ih (by omega),R.Uk_succ hn,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (siteHom _ _ _) (R.Rg _),hc.1.eq,Matrix.mul_assoc (R.Rg _),
      ← Matrix.mul_assoc (R.Rg _)ᴴ,(R.Rg_unitary _).1,Matrix.one_mul]

/-- The seed has been swept only over the support of the input. -/
def physicalSeed (r : ℕ) (v : Loc d) :=
  R.Ugᴴ * siteHom α _ (toMat (-(r:ℤ)) (2*r+1) (v : Hs d)) * R.Ug

variable [Nonempty α]

theorem extend_physical {v : Loc d} (hv : Supported v r) (h : k + (2*r+1) ≤ n) :
    extendLeft R n k (physicalSeed R r v) =
      R.Ugᴴ * siteHom α _ (toMat (-(↑(k+r):ℤ)) n (v:Hs d)) * R.Ug := by
  have he : padL d 0 n k (2*r+1) (toMat (-(r:ℤ)) (2*r+1) (v:Hs d)) =
      toMat (-(↑(k+r):ℤ)) n (v:Hs d) := by
    rw [← Bond.padL_shift 0 (-(↑(k+r):ℤ)),zero_add,padL_apply,
      show -(↑(k+r):ℤ)+k = -(r:ℤ) by omega,emb_eq_of_mem hv]
  rw [physicalSeed,extendLeft_full R _ h,pad_site,← he]
  exact clip_right R (pad_before _) h

theorem full_physical {v : Loc d} (hv : Supported v r) (h : r ≤ n+1) :
    fullSweep R v n = extendLeft R (edges n+1) (n+1-r) (physicalSeed R r v) := by
  rw [extend_physical R hv (by unfold edges; omega),
    show -(↑(n+1-r+r):ℤ) = 0-((n:ℤ)+1) by omega]
  rfl

theorem projection_physical {v : Loc d} (hv : Supported v r) (k : ℕ) :
    projection R r (physicalSeed R r v) k = finiteSweep R v (k+r) := by
  have hs : (v : Hs d) ∈ HL (Set.Iic (r:ℤ)) :=
    HL_mono ((Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr (by push_cast; omega))) hv
  have he (l : ℕ) (hl : (r:ℤ) < -(↑(k+r):ℤ)+l) :
      EL (Iv (-(↑(k+r):ℤ)) l) (R.Trow (v:Hs d)) =
        emb (-(↑(k+r):ℤ)) l (R.TcU (toMat (-(↑(k+r):ℤ)) l (v:Hs d))) :=
    R.EL_Trow (HL_mono (Set.Iic_subset_Iic.mpr (by omega)) hs)
  apply Subtype.ext
  change emb _ _ (ptrA (extendLeft R (k+2*r+1) k (physicalSeed R r v))) =
    emb _ _ (R.TcU (toMat _ _ (v:Hs d)))
  rw [extend_physical R hv (by omega)]
  change emb _ _ (R.TcU (toMat _ _ (v:Hs d))) = _
  rw [← he _ (by push_cast; omega),← he _ (by push_cast; omega)]
  exact congrArg Subtype.val (truncate_left (R.Trow_mem_Iic hs)
    (a := -(↑(k+r):ℤ)) (L := k+2*r+1) (L' := 2*(k+r)+1)
    (by push_cast; omega) (by push_cast; omega))

/-- Register seed at the origin. -/
def chargeSeed (Q : Matrix α α ℂ) := registerSweep R Q 1

theorem extend_register (Q : Matrix α α ℂ) (h : k+1 ≤ n) :
    extendLeft R n k (chargeSeed R Q) = (R.Uk (k+1))ᴴ * auxHom α _ Q * R.Uk (k+1) := by
  rw [chargeSeed,registerSweep,extendLeft_full R _ h,pad_aux]

theorem full_register (Q : Matrix α α ℂ) (n : ℕ) :
    fullRegister R Q n = extendLeft R (edges n+1) (n+1-0) (chargeSeed R Q) := by
  rw [extend_register R Q (by unfold edges; omega)]
  rfl

theorem projection_register (Q : Matrix α α ℂ) (k : ℕ) :
    projection R 0 (chargeSeed R Q) k = finiteRegister R Q k := by
  apply Subtype.ext
  change emb (-(k:ℤ)) (k+1) (ptrA (extendLeft R (k+1) k (chargeSeed R Q))) =
    emb (-(k:ℤ)) (k+1) (R.Tb Q 1)
  rw [extend_register R Q le_rfl,R.Uk_eq_Ug,Gate.Tb,map_one,Matrix.mul_one]

end Kpz.ThermalTransport.Auxiliary
