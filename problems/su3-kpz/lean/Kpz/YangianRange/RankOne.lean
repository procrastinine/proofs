import Kpz.YangianRange.Division

/-!
# Uniqueness at the largest width

The two-site balance equation reduces to a commutator at the first
site. Its invariant solutions are multiples of the bond when the
adjoint occurs once. Repeated division gives the corresponding
one-dimensional space at every width.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {h : Obs d 2} {b : ℂ}

/-- The spin component of the bond is nonzero. All invariant
two-site operators act as scalars on that copy of spin. -/
structure Rigid (V : Rep G (Fin d)) (h : Obs d 2) : Prop where
  full : Full h
  spin : SpinInvariant V h
  ne : h ≠ 0
  detects : ∃ b : ℂ, Detects V h b
  scalar : ∀ X : Obs d 2, SpinInvariant V X → ∃ c : ℂ, ReadsLeft V X c

def highest (h : Obs d 2) : (n : ℕ) → Obs d (n+2)
  | 0 => h
  | n+1 => dLeft h (n+1) (highest h n)

theorem pair_cancel {X : Obs d 2} (hx : Full X)
    (ha : ∀ a, adM (loc 0 (V.T a)) X = 0) : X = 0 :=
  (MU.ptr_of_comm _ (local_central ha)).symm.trans hx.left

namespace Rigid

variable (r : Rigid V h)

include r

theorem bond {X : Obs d 2} (hf : Full X) (hs : SpinInvariant V X) (hz : Balanced h X) :
    ∃ z : ℂ, X = z • h := by
  obtain ⟨b,hb⟩ := r.detects
  obtain ⟨c,hc⟩ := r.scalar X hs
  have e : dLeft h 1 X = dLeft X 1 h := by
    rw [show dLeft h 1 X = dRight h 1 X from hz,dRight_apply,dLeft_apply,ad_apply,ad_apply,
      neg_sub]
  have hu : b • X - c • h = 0 := by
    apply pair_cancel (V:=V)
    · constructor
      · rw [MU.ptr_sub,MU.ptr_smul,MU.ptr_smul,hf.left,r.full.left,smul_zero,smul_zero,sub_zero]
      · rw [MU.ptr_sub,MU.ptr_smul,MU.ptr_smul,hf.right,r.full.right,smul_zero,smul_zero,sub_zero]
    intro a
    have he := hb.left.probe X a
    rw [e,hc.probe h a] at he
    unfold suffixPad at he
    rw [← map_smul (padL d 0 3 1 2) c,← map_smul (padL d 0 3 1 2) b] at he
    rw [map_sub,map_smul,map_smul]
    exact sub_eq_zero.mpr (pad_injective (d:=d) (m:=2) (o:=1) (L:=3) (by omega) he.symm)
  refine ⟨b⁻¹*c,?_⟩
  rw [mul_smul,← sub_eq_zero.mp hu,inv_smul_smul₀ hb.ne]

theorem generates (n : ℕ) : Full (highest h n) ∧ SpinInvariant V (highest h n) ∧
    Balanced h (highest h n) ∧ highest h n ≠ 0 := by
  induction n with
  | zero => exact ⟨r.full,r.spin,balanced_bond h,r.ne⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := r.detects
    obtain ⟨hf,hs,hz,hn⟩ := ih
    exact ⟨dLeft_full (by omega) r.full hf,dLeft_spin r.spin hs,hz.lift (by omega),
      fun he => hn (hb.cancel_zero hf.left he)⟩

theorem unique {X : Obs d (m+2)} (hf : Full X) (hs : SpinInvariant V X)
    (hz : Balanced h X) : ∃ z : ℂ, X = z • highest h m := by
  induction m with
  | zero => exact r.bond hf hs hz
  | succ m ih =>
    obtain ⟨b,hb⟩ := r.detects
    obtain ⟨Y,hf',hs',hz',he⟩ := hb.divide r.full r.spin hf hs hz
    obtain ⟨z,hz⟩ := ih hf' hs' hz'
    refine ⟨z,?_⟩
    rw [← he,hz,map_smul,highest]

theorem proportional {X Y : Obs d (m+2)} (hf : Full X) (hs : SpinInvariant V X)
    (hz : Balanced h X) (hf' : Full Y) (hs' : SpinInvariant V Y)
    (hz' : Balanced h Y) (hn : Y ≠ 0) : ∃ z : ℂ, X = z • Y := by
  obtain ⟨x,hx⟩ := r.unique hf hs hz
  obtain ⟨y,hy⟩ := r.unique hf' hs' hz'
  have hny : y ≠ 0 := fun e => hn (by rw [hy,e,zero_smul])
  exact ⟨x/y,by rw [hx,hy,smul_smul,div_mul_cancel₀ _ hny]⟩

end Rigid
end Kpz.Yangian.Range
