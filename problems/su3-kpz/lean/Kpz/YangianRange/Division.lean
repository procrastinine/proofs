import Kpz.YangianRange.Cancel

/-!
# Dividing an interaction by the left attachment

For a density of width at least three, the left attachment is
unaffected by multiplication at the last site. Probe the last site
of the balance equation, then apply one-site reconstruction to show
that the preceding density exists. Its zero left partial trace fixes
it uniquely.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {h : Obs d 2} {b : ℂ} {A : Obs d (m+1)}

lemma dLeft_sandwich (hm : 1 ≤ m) (h : Obs d 2) (A : Obs d (m+1)) (P Q : One d) :
    dLeft h m (loc (Fin.last m) P * A * loc (Fin.last m) Q) =
      loc (Fin.last (m+1)) P * dLeft h m A * loc (Fin.last (m+1)) Q := by
  have hc : (siteMU (Fin.last (m+1))).Comm (padL d 0 (m+2) 0 2 h) :=
    pad_before _ _ (by simp; omega)
  have he (X : One d) :
      suffixPad (loc (Fin.last m) X) = loc (Fin.last (m+1)) X :=
    padL_loc (by omega) 0 _ _ (by simp [add_comm]) _
  unfold suffixPad at he
  rw [dLeft_apply,dLeft_apply,suffixPad,suffixPad,padL_mul (by omega),padL_mul (by omega),he,he,ad_mul,ad_mul,
    ad_eq_zero (comm_loc_iff _ hc P),ad_eq_zero (comm_loc_iff _ hc Q),Matrix.zero_mul,
    Matrix.mul_zero,add_zero,zero_add]

lemma probe_dLeft_last (h : Obs d 2) (A : Obs d (m+2)) (Q : One d) :
    (siteMU (Fin.last (m+2))).ptr (dLeft h (m+1) A * loc (Fin.last (m+2)) Q) =
      prefixPad (dLeft h m (dropRight (A * loc (Fin.last (m+1)) Q))) := by
  have hc : (siteMU (Fin.last (m+2))).Comm (padL d 0 (m+3) 0 2 h) :=
    pad_before _ _ (by simp)
  have he : suffixPad (loc (Fin.last (m+1)) Q) = loc (Fin.last (m+2)) Q :=
    padL_loc (by omega) 0 _ _ (by simp; omega) _
  rw [dLeft_apply,← he]
  have hq : adM (padL d 0 (m+3) 0 2 h) (suffixPad (loc (Fin.last (m+1)) Q)) = 0 := by
    rw [he,ad_eq_zero (comm_loc_iff _ hc Q)]
  rw [← add_zero (adM _ _ * _),← Matrix.mul_zero (suffixPad A),← hq,← ad_mul,
    ptr_ad_left hc,← padL_mul (by omega),ptr_pad (by omega) (Fin.last (m+1)) _ (by
      simp; omega),ptr_right]
  simp only [dLeft_apply,prefixPad,suffixPad]
  rw [← pad_ad (by omega),pad_nested (by omega) (by omega),
    pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),zero_add,zero_add]


lemma Detects.peel_right (hd : Detects V h b) {X : Obs d (m+3)} (hf : Full X)
    (hz : dRight h (m+2) X ∈ LinearMap.range (dLeft h (m+2))) : X ∈ LinearMap.range (dLeft h (m+1)) := by
  obtain ⟨Y,hY⟩ := hz
  have hmem (a : Fin N) :
      adM (loc (Fin.last (m+2)) (V.T a)) X ∈ LinearMap.range (dLeft h (m+1)) := by
    have he := hd.right.probe X a
    rw [← hY,probe_dLeft_last,
      ← map_smul,← map_neg] at he
    have hh := pad_injective (by omega : 0 + (m+3) ≤ m+4) he
    refine ⟨-(b⁻¹ • dropRight (Y * loc (Fin.last (m+2)) (V.T a))),?_⟩
    rw [map_neg,map_smul,hh,smul_neg,neg_neg,inv_smul_smul₀ hd.ne]
  have hk : occupied (Fin.last (m+2)) X ∈ LinearMap.range (dLeft h (m+1)) := by
    refine occupied_mem _ ?_ hmem
    rintro _ ⟨Y,rfl⟩ P Q
    exact ⟨_,dLeft_sandwich (by omega) _ _ P Q⟩
  rwa [occupied_apply,hf.right,sub_zero] at hk

lemma Detects.divisible (hd : Detects V h b) {X : Obs d (m+3)} (hf : Full X)
    (hz : Balanced h X) : X ∈ LinearMap.range (dLeft h (m+1)) :=
  hd.peel_right hf ⟨X,hz⟩

theorem Detects.divide (hd : Detects V h b) (hh : Full h) (hi : SpinInvariant V h)
    {X : Obs d (m+3)} (hf : Full X) (hs : SpinInvariant V X) (hz : Balanced h X) :
    ∃ Y : Obs d (m+2), Full Y ∧ SpinInvariant V Y ∧ Balanced h Y ∧ dLeft h (m+1) Y = X := by
  obtain ⟨Y,hY⟩ := hd.divisible hf hz
  let Z := occupied 0 Y
  have e : dLeft h (m+1) Z = X := (dLeft_occupied h Y).trans hY
  rw [← e] at hf hs hz
  have hl : (siteMU (0:Fin (m+2))).ptr Z = 0 := occupied_zero 0 Y
  have ht := hd.full (by omega) hl hf
  exact ⟨Z,ht,hd.invariant hi hl hs,hd.descend (by omega) hh ht hz,e⟩

end Kpz.Yangian.Range
