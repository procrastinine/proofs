import Kpz.ModeExclusion.FreshProjection
import Kpz.ThermalTransport.SweepBlock
import Kpz.Profile.WaveSutherland

/-!
# Local readout of a scalar increment through a prefix sweep

The transported generator in the Hilbert-space formula is the
partial trace of the finite auxiliary readout. This identifies the
increment with the insertion in the Sutherland equation.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
open Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
variable {L j : ℕ} (b : ℤ)
open scoped Kronecker


def readout (G : Gate ι d) (j : Fin L) (b : ℤ) :
    Matrix (ι × Fin d) (ι × Fin d) ℂ →ₗ[ℂ] Hs d where
  toFun A := emb b L (ptrA ((G.Uk j.val)ᴴ * thA j A * G.Uk j.val))
  map_add' A B := by
    rw [map_add,Matrix.mul_add,Matrix.add_mul,Rows.ptrA_add,emb_add]
  map_smul' c A := by
    rw [map_smul,mul_smul_comm,Matrix.smul_mul,Rows.ptrA_smul,emb_smul];rfl

lemma readout_one (G : Gate ι d) (j : Fin L) :
    readout G j b 1 = emb b L (1 : Obs d L) := by
  change emb _ _ (ptrA ((G.Uk j.val)ᴴ * thA j 1 * G.Uk j.val)) = _
  have h : ptrA (1 : Joint ι d L) = (1 : Obs d L) := by
    simpa only [map_one] using Gate.ptrA_siteHomG (α:=ι) (1 : Obs d L)
  rw [map_one,Matrix.mul_one,(G.Uk_unitary _).1,h]

lemma prefix_trace (G : Gate ι d) (Q : Matrix ι ι ℂ) (hj : j ≤ L) :
    ptrA ((G.Uk j)ᴴ * auxHom ι (Cfg d L) Q * G.Uk j) = padL d 0 L 0 j (G.Tb Q 1) := by
  have h : 0 + j ≤ L := by omega
  rw [←pad_prefix G hj,Gate.Tb,map_one,Matrix.mul_one,←ptrA_pad,pad_mul _ _ h,pad_mul _ _ h,
    pad_star,pad_aux]

lemma readout_pair {G : Gate ι d} {Q : Matrix ι ι ℂ} {z : ℂ} (hc : G.ChargeGate Q q z)
    (j : Fin L) (r : Matrix (Fin d) (Fin d) ℂ) :
    readout G j b (Q ⊗ₖ r) =
      EL (Iv b L) (fresh r (b+j) (G.bn Q (b+j-1))) := by
  have e : Q ⊗ₖ r = auxHom ι _ Q * siteHom ι _ r := by
    rw [auxHom_apply,siteHom_apply,←mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have hc' := G.commute_Uk (r:=L) (x:=siteHom ι _ (loc j r)) j.val
    (fun i hi => G.commute_siteHom_Rg fun _ _ => loc_comm (Fin.ne_of_val_ne hi.ne') _ _)
  rw [project_pair b j.isLt hc,e]
  change emb _ _ (ptrA ((G.Uk j.val)ᴴ * thA j _ * G.Uk j.val)) = _
  rw [map_mul,thA_aux,thA_site,←Matrix.mul_assoc,Matrix.mul_assoc _ (siteHom _ _ _),
    hc'.1.eq,←Matrix.mul_assoc,ptrA_mul_siteHom,prefix_trace G Q j.isLt.le]

def readScale (a s : ℕ) (u : ℝ) := (Real.sqrt (rowDenom a s u):ℂ)⁻¹

def gateScalar (d a s : ℕ) (u : ℝ) : ℂ :=
  (u:ℂ) - Complex.I * (((a:ℝ)*s/d - (s - (a:ℝ))/2:ℝ):ℂ)

lemma readout_gate (u : ℝ) (j : Fin L) :
    let G := R.realGate S hS ha.le ha₁ u
    readout G j b G.Rᴴ =
      readScale a s u • (gateScalar d a s u • emb b L (1 : Obs d L) -
        (Complex.I * 2) • EL (Iv b L) (numerator hS R ha₁ ha u (b+j))) := by
  intro G
  have e (k : Fin n) :
      readout G j b ((R.aux S hS ha.le).T k ⊗ₖ S.V.T k) =
      EL (Iv b L) (fresh (S.V.T k) (b+j) (past hS R ha₁ ha (S.V.T k) u (b+j))) := by
    rw [R.aux_T]
    exact readout_pair b (Innovation.charge R S hS ha₁ ha (S.V.herm k) (S.V.trace_T k) u) _ _
  have e' := sum_congr (s₁:=univ) rfl (fun k _ => e k)
  rw [←map_sum,←map_sum] at e'
  change readout G j b _ = readScale a s u •
    (_ • _ - (Complex.I * 2) • EL (Iv b L) (∑ k,
    fresh (S.V.T k) (b+j) (past hS R ha₁ ha (S.V.T k) u (b+j))))
  rw [←e']
  dsimp only [G]
  rw [R.realGate_R,Rof_conjTranspose,Zof,map_smul,map_sub,map_smul,
    map_smul,map_add,map_smul,map_smul,readout_one]
  unfold gateScalar readScale rowDenom
  push_cast
  module

end Kpz.ModeExclusion.Microscopic
