import Kpz.YangianRange.TraceTest
import Kpz.YangianRange.SpinPad

/-!
# From one Lie direction to every direction

The ordered spin transforms as the Lie algebra. For an invariant
density, the directions for which its commutator is a difference
of translates therefore form an ideal. A single nonzero direction
suffices by simplicity.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

omit [NeZero d] in
lemma total_sites {i j : Fin L} (hij : i ≠ j) (a : Fin N) :
    Commute (sumSpin (V.T a) L) (sites V i j) := by
  have h : adM (sumSpin (V.T a) L) (sites V i j) =
      adM (loc i (V.T a)+loc j (V.T a)) (sites V i j) := by
    unfold sites sumSpin
    simp only [map_sum,ad_mul,total_ad,ad_simul_loc i j hij]
    rw [add_comm (loc i (V.T a))]
    simp only [ad_simul_loc j i hij.symm]
  exact sub_eq_zero.mp (h.trans (ad_eq_zero (sites_comm_T V hij a)))

omit [NeZero d] in
lemma total_ordered (a : Fin N) (q : One d) (L : ℕ) :
    adM (sumSpin (V.T a) L) (ordered V q L) = ordered V (adM (V.T a) q) L := by
  rw [ordered_eq_sites,ordered_eq_sites,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ad_comm (total_sites (mem_Iio.mp hi).ne a).eq,sumSpin,total_ad]

lemma total_coboundary (p : One d) (B : Obs d m) :
    adM (sumSpin p (m+1)) (coboundary d m B) =
      coboundary d m (adM (sumSpin p m) B) := by
  rw [coboundary_apply,coboundary_apply,map_sub,prefixPad,suffixPad,
    sumSpin_ad (by omega),sumSpin_ad (by omega)]

omit [NeZero d] in
lemma ad_trace (A B : Obs d m) : ntr (adM A B) = 0 := by
  rw [ad_apply,ntr_sub,ntr_mul_comm,sub_self]

namespace Difference

variable {A B : Obs d (m+1)}

lemma zero : Difference (0 : Obs d (m+1)) :=
  ⟨0,ntr_zero,(map_zero _).symm⟩

lemma add (ha : Difference A) (hb : Difference B) : Difference (A+B) := by
  obtain ⟨X,hx,rfl⟩ := ha
  obtain ⟨Y,hy,rfl⟩ := hb
  exact ⟨X+Y,by rw [ntr_add,hx,hy,add_zero],(map_add ..).symm⟩

lemma smul (ha : Difference A) (z : ℂ) : Difference (z • A) := by
  obtain ⟨X,hx,rfl⟩ := ha
  exact ⟨z • X,by rw [ntr_smul,hx,mul_zero],(map_smul ..).symm⟩

lemma rotate (ha : Difference A) (p : One d) :
    Difference (adM (sumSpin p (m+1)) A) := by
  obtain ⟨X,_,rfl⟩ := ha
  exact ⟨_,ad_trace _ X,total_coboundary p X⟩

end Difference

omit [NeZero d] in
lemma ordered_add (p q : One d) (L : ℕ) :
    ordered V (p+q) L = ordered V p L + ordered V q L := by
  simp only [ordered_eq_sites,loc_add,map_add,Finset.sum_add_distrib,smul_add]

omit [NeZero d] in
lemma ordered_smul (z : ℂ) (p : One d) (L : ℕ) :
    ordered V (z • p) L = z • ordered V p L := by
  simp only [ordered_eq_sites,loc_smul,map_smul,← Finset.smul_sum,smul_comm z (-Complex.I)]

variable {A : Obs d (m+1)} {y : Fin N → ℝ}

theorem one_direction (ha : SpinInvariant V A) (hy : y ≠ 0)
    (ht : Difference (adM A (ordered V (V.act y) (m+1)))) (v : Fin N → ℝ) :
    Difference (adM A (ordered V (V.act v) (m+1))) := by
  let S : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {w | Difference (adM A (ordered V (V.act w) (m+1)))}
      add_mem' := fun {u w} hu hw => by
        change Difference (adM A (ordered V (V.act (u+w)) (m+1)))
        rw [V.act_add,ordered_add,map_add]
        exact Difference.add hu hw
      zero_mem' := by
        change Difference (adM A (ordered V (V.act 0) (m+1)))
        simp only [V.act_zero,ordered_eq_sites,loc_zero,map_zero,sum_const_zero,smul_zero]
        exact Difference.zero
      smul_mem' := fun r w hw => by
        change Difference (adM A (ordered V (V.act (r • w)) (m+1)))
        rw [V.act_smul,ordered_smul,map_smul]
        exact Difference.smul hw _ }
  have hstab : ∀ a, ∀ w ∈ S, (fun e => ∑ c, G.f a c e * w c) ∈ S := by
    intro a w hw
    change Difference (adM A (ordered V (V.act w) (m+1))) at hw
    have h := (hw.rotate (V.T a)).smul (-Complex.I)
    rw [ad_comm (ha a).symm.eq,total_ordered,ad_apply (V.T a),V.comm_act,
      ordered_smul,map_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at h
    exact h
  have htop : S = ⊤ := (G.simple S hstab).resolve_left fun hbot => hy (by
    have hmem : y ∈ S := ht
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem)
  exact (show v ∈ S by rw [htop]; exact Submodule.mem_top)

end Kpz.Yangian.Range
