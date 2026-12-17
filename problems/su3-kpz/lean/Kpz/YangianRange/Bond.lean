import Kpz.YangianRange.Centered
import Kpz.YangianRange.RankOne
import Kpz.YangianRange.Slice
import Kpz.ThermalVertex.AutomaticSpin

/-!
# A passing bond satisfies the hypotheses of the rank-one theorem

The local test gives a nonzero spin slice in the direction of the
test. Swap symmetry gives the same slice on the other leg. The
multiplicity-one result applies to all competing invariant bonds,
without any assumption on their spectrum.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalVertex

variable {H : Two d} {b : ℂ} {σ : ℝ} {v : Fin N → ℝ}

lemma Slice.read_left (hb : Slice V H b) : ReadsLeft V (toCfg H) b := by
  intro a
  have h := hb.left (0 : Fin 1) a
  rw [place_apply,padL_apply,Fin.val_zero,Nat.cast_zero,add_zero,toMat_emb] at h
  exact h

lemma Slice.read_right (hb : Slice V H b) (hf : Yangian.flip H = H) :
    ReadsRight V (toCfg H) b := by
  intro a
  have h := hb.right hf (0 : Fin 1) a
  rw [place_apply,padL_apply,Fin.val_zero,Nat.cast_zero,add_zero,toMat_emb] at h
  exact h

theorem reads_left_of_spin (hs : SingleSpin V) {X : Obs d 2} (hi : SpinInvariant V X) :
    ∃ c : ℂ, ReadsLeft V X c := by
  obtain ⟨Y,hY⟩ := (reindexAlgEquiv ℂ ℂ (cfgEquiv d)).surjective X
  change toCfg Y = X at hY
  subst X
  obtain ⟨c,hc⟩ := slice_exists hs (spin_cfg.mp hi)
  exact ⟨c,hc.read_left⟩

lemma Detects.center {h : Obs d 2} (hd : Detects V h b) (hi : SpinInvariant V h) :
    Detects V (topPart h) b := by
  have hq (a : Fin N) : (d:ℂ)⁻¹ * trace (V.T a) = 0 := by
    simpa only [ntr,Fintype.card_fin] using V.ntr_T a
  refine ⟨hd.ne,fun a => ?_,fun a => ?_⟩
  · rw [topPart_bond hi,Matrix.sub_mul,MU.ptr_sub,Matrix.smul_mul,Matrix.one_mul,
      MU.ptr_smul,ptr_loc_self,hq,zero_smul,smul_zero,sub_zero,hd.left a]
  rw [topPart_bond hi,Matrix.sub_mul,MU.ptr_sub,Matrix.smul_mul,Matrix.one_mul,
    MU.ptr_smul,ptr_loc_self,hq,zero_smul,smul_zero,sub_zero,hd.right a]

lemma Detects.bond_ne {h : Obs d 2} (hd : Detects V h b) (a : Fin N) (ha : V.T a ≠ 0) :
    h ≠ 0 := by
  intro e
  have hz := hd.left a
  rw [e,Matrix.zero_mul,MU.ptr_zero] at hz
  exact ha (loc_inj _ ((smul_eq_zero.mp hz.symm).resolve_left hd.ne))

theorem rigid_of_test (hi : Invariant V H) (hh : Hᴴ = H) (hy : v ≠ 0)
    (hσ : σ ≠ 0) (ht : Test V H σ (V.act v)) (hv : V.act v ≠ 0) :
    Rigid V (topPart (toCfg H)) := by
  obtain ⟨a,ha⟩ : ∃ a, V.T a ≠ 0 := by
    by_contra! he
    exact hv (by simp [Rep.act,he])
  have hs := singleSpin_of_local ht hi hh hy hσ
  obtain ⟨b,hb⟩ := slice_exists hs hi
  have ht' : Test V H σ (V.T a) := by
    simpa only [V.act_single] using ht.all hi hy (Pi.single a 1)
  have hf : Yangian.flip H = H := (flip_swap _).trans (ht.swap hi hy hσ)
  have hd : Detects V (toCfg H) b := ⟨hb.nonzero hσ a ha ht',hb.read_left,hb.read_right hf⟩
  have hc := hd.center (spin_cfg.mpr hi)
  exact ⟨topPart_full _,spin_top (spin_cfg.mpr hi),hc.bond_ne a ha,⟨b,hc⟩,
    fun _ => reads_left_of_spin hs⟩

theorem rigid_rational (Q : RationalSquare V) (hv : V.act v ≠ 0) :
    Rigid V (topPart (toCfg Q.h8)) :=
  rigid_of_test Q.invariant Q.herm (fun h => hv (by rw [h,V.act_zero]))
    (by norm_num) (Q.test v) hv

end Kpz.Yangian.Range
