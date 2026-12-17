import Kpz.ThermalRegister.CutPrimitive
import Kpz.ThermalRegister.CutSourceLimit
import Kpz.ThermalTransport.Graph

/-!
# Comparing local and finite commutators

The infinite-chain derivation on a matrix supported on an interval
is the open-interval commutator plus the two exterior bonds. Applied
to the first weighted mean, those two bonds see only the difference
between successive radii.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Kpz.Singlet

variable [NeZero d] (η : Bond d) {r : ℕ}

lemma interior_open {v : Hs d} (hv : v ∈ HL (Boundary.box r)) :
    Boundary.interior η r v = η.KΛ (-(r:ℤ)) (2*r+1) v := by
  rw [Boundary.interior,sum_apply,η.KΛ_apply]
  have hi : Finset.Ico (-(r:ℤ)) (-(r:ℤ) + ((2*r+1:ℕ):ℤ)) =
      insert (r:ℤ) (Finset.Ico (-(r:ℤ)) (r:ℤ)) := by
    ext x
    simp only [mem_Ico,mem_insert]
    omega
  rw [hi,sum_insert (by simp),η.Kb_eq_zero_of_not_frame (by omega),zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Ico] at hi
  exact adB_eq_Kb η hv (by omega)

lemma box_derivation (M : Obs d (2*r+1)) :
    η.Kloc (boxVector r M) =
      boxVector r (adM (η.HZ 0 (2*r+1)) M) + Boundary.ends η r (boxVector r M) := by
  have hv : (boxVector r M : Hs d) ∈ HL (Boundary.box r) := emb_mem _ _
  apply Subtype.ext
  rw [η.Kloc_coe,Boundary.split η hv,interior_open η hv]
  change η.KΛ (-(r:ℤ)) (2*r+1) (emb (-(r:ℤ)) (2*r+1) M) + _ = emb (-(r:ℤ)) (2*r+1) (adM (η.HZ 0 (2*r+1)) M) + Boundary.boundaryOp η r (boxVector r M)
  rw [η.KΛ_emb,show η.HZ (-(r:ℤ)) (2*r+1) = η.HZ 0 (2*r+1) from
    by simpa only [zero_add] using η.HZ_shift 0 (-(r:ℤ)) (2*r+1)]
  rfl

lemma ends_inner {v : Loc d} (hv : Supported v r) :
    Boundary.ends η (r+1) v = 0 := by
  have he : Boundary.P r v = v := Subtype.ext (EL_of_mem hv)
  apply Subtype.ext
  change Boundary.boundaryOp η (r+1) v = 0
  exact he ▸ Boundary.ends_vanish η r v

def pairVector (J : Obs d 2) : Loc d := ⟨emb 0 2 J,emb_mem_Loc _ _ _⟩

lemma centralPair_box (J : Obs d 2) (hr : 1 ≤ r) :
    boxVector r (centralPair J r) = pairVector J := by
  apply Subtype.ext
  change emb (-(r:ℤ)) (2*r+1) (padL d 0 _ _ _ J) = emb 0 2 J
  rw [← Bond.padL_shift 0 (-(r:ℤ)),zero_add,emb_padL (by omega),neg_add_cancel]

def primitiveBox (β : ℝ) (J : Obs d 2) (r : ℕ) : Loc d :=
  (-(β:ℂ)) • sourceBox η β J firstWeight r

lemma primitive_derivation (β : ℝ) (J : Obs d 2) (hr : 1 ≤ r) :
    η.Kloc (primitiveBox η β J r) =
      sourceBox η β J (fun _ => 1) r - pairVector J + Boundary.ends η r (primitiveBox η β J r) := by
  rw [primitiveBox,sourceBox,map_smul,box_derivation,smul_add,map_smul,← map_smul,
    sourceMatrix,weighted_primitive,map_sub,centralPair_box J hr]
  rfl

end Auxiliary
end Kpz.ThermalTransport
