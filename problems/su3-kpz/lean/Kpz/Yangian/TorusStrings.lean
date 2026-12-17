import Kpz.Yangian.TorusBasis
import Kpz.ThermalCurrent.VertexRootReflection

/-!
# Endpoints of root strings

Starting at a weight killed by the lowering bracket, iterate the
raising bracket until it vanishes. The opposite endpoint has equal
length, and the number of steps gives the integral Cartan pairing.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}

open Kpz.ThermalCurrent.Branching

lemma last_step (C : Torus V r) (hV : 0 < V.cT)
    (ha : C.Eigen w X) (hm : C.Eigen v Y) (hw : w ≠ 0) (hy : Y ≠ 0) :
    ∃ k : ℕ, chain X Y k ≠ 0 ∧ chain X Y (k+1) = 0 ∧ C.Eigen (v+(k:ℝ) • w) (chain X Y k) := by
  obtain ⟨D⟩ := C.chamber hV
  obtain ⟨B,hB⟩ := Chamber.Seeds.compatible D
  by_cases hz : adM X Y = 0
  · exact ⟨0,hy,hz,by simpa only [Nat.cast_zero,zero_smul,add_zero,chain_zero] using hm⟩
  have ha' : hB.basis.AdjointWeight X w := ha.eq
  have hm' : hB.basis.AdjointWeight Y v := hm.eq
  obtain ⟨k,_,hk,hz'⟩ := chain_last hV.ne' ha.mem hm.mem ha' hm' hw hz
  exact ⟨k,hk,hz',chain_mem ha.mem hm.mem k,chain_weight ha' hm' k⟩

lemma endpoint (ha : C.UnitRoot w X) (hm : C.Eigen v Y) (hV : 0 < V.cT)
    (hw : w ≠ 0) (hy : Y ≠ 0) (hl : adM Xᴴ Y = 0) :
    ∃ k : ℕ, C.HasWeight (v+(k:ℝ) • w) ∧ w ⬝ᵥ v + (k:ℝ)/2 * (w ⬝ᵥ w) = 0 ∧
      (adM X Y ≠ 0 → 0 < k) := by
  obtain ⟨D⟩ := C.chamber hV
  obtain ⟨B,hB⟩ := Chamber.Seeds.compatible D
  have ha' : hB.basis.AdjointWeight X w := ha.eq
  have hm' : hB.basis.AdjointWeight Y v := hm.eq
  obtain ⟨k,hk,hz,hk'⟩ := C.last_step hV ha.toEigen hm hw hy
  have he := chain_lower ha' hm' (ha.coroot hV.ne') hl k
  rw [hz,map_zero] at he
  have hu := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right hk)
  refine ⟨k,⟨_,hk',hk⟩,(mul_eq_zero.mp (neg_eq_zero.mp hu)).resolve_left (by positivity),?_⟩
  intro hn
  exact Nat.pos_iff_ne_zero.mpr (fun e => hn (by subst k; exact hz))

lemma cartan_integer (ha : C.UnitRoot w X) (hm : C.Eigen v Y) (hV : 0 < V.cT)
    (hw : w ≠ 0) (hy : Y ≠ 0) :
    ∃ z : ℤ, 2 * (w ⬝ᵥ v) = (z:ℝ) * (w ⬝ᵥ w) := by
  obtain ⟨k,hk,hz,hk'⟩ := C.last_step hV ha.toEigen.adj hm (neg_ne_zero.mpr hw) hy
  rw [chain_step] at hz
  obtain ⟨l,_,he,_⟩ := endpoint ha hk' hV hw hk hz
  refine ⟨2*(k:ℤ)-l,?_⟩
  rw [dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul] at he
  push_cast
  linarith

lemma reflected_norm {w v : Fin r → ℝ} {a : ℝ}
    (h : w ⬝ᵥ v + a/2 * (w ⬝ᵥ w) = 0) :
    (v+a • w) ⬝ᵥ (v+a • w) = v ⬝ᵥ v := by
  rw [add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,dotProduct_comm v w]
  linarith [congrArg (fun x => 2*a*x) h]

lemma square_pos (hw : w ≠ 0) : 0 < w ⬝ᵥ w :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hw))

end Torus
end Kpz.Yangian.RootConstruction

