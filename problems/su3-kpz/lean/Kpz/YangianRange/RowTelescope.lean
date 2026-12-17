import Kpz.YangianRange.LocalVariation
import Kpz.ThermalTransport.SweepBlock

/-!
# From a local row identity to the two endpoint insertions

The telescoping calculation depends only on a unitary gate, the
range of the density and the local variation. The register can have
arbitrary dimension. In particular no invertibility of an infinite
row or of a transfer channel is used.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Row
open Periodic Cells

variable {α : Type} [Fintype α] [DecidableEq α] {d n L m k j : ℕ} [NeZero d]

lemma pad_comm {X : Obs d L} (Y : Joint α d m)
    (h : ∀ B : Obs d m, Commute (padL d 0 L k m B) X) :
    Commute (pad L k Y) (siteHom α _ X) := by
  refine ext_blocks fun a b => ?_
  simp only [block_mul,block_pad,block_site,Matrix.one_apply,ite_smul,one_smul,zero_smul,
    mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',
    mem_univ,ite_true]
  exact (h _).eq

variable (R : Gate α d) [Nonempty α]

private def rest (R : Gate α d) (L j : ℕ) : Joint α d L :=
  R.Pk j (L-j)

private lemma rest_join (hj : j ≤ L) :
    rest R L j * R.Uk j = R.Ug := by
  rw [rest, ← R.Uk_add, Nat.add_sub_of_le hj, R.Uk_eq_Ug]

private lemma rest_step (hj : j < L) :
    rest R L (j+1) * R.Rg ⟨j,hj⟩ = rest R L j := by
  have h := rest_join R (show j+1 ≤ L from hj)
  rw [R.Uk_succ hj, ← mul_assoc, ← rest_join R hj.le] at h
  have he := congrArg (fun Z => Z * (R.Uk (r:=L) j)ᴴ) h
  simpa only [mul_assoc,(R.Uk_unitary j).2, mul_one] using he

private lemma rest_middle (hj : j+m ≤ L) :
    R.Ug (r:=L) = rest R L (j+m) * pad L j (R.Ug (r:=m)) * R.Uk j := by
  rw [mul_assoc, pad_full R hj, ← R.Uk_add, rest_join R hj]

def insertion (X : Joint α d m) (L i : ℕ) : Joint α d L :=
  rest R L (i+m) * pad L i X * R.Uk i

def Variation (A : Obs d (m+1)) (X : Joint α d m) : Prop :=
  adM (siteHom α _ A) R.Ug =
    pad (m+1) 1 X * R.Rg 0 - R.Rg (Fin.last m) * pad (m+1) 0 X

variable {R} {A : Obs d (m+1)} {X : Joint α d m}

lemma Variation.at_site (h : Variation R A X) (hj : j < L-m) :
    adM (siteHom α _ (padL d 0 L j (m+1) A)) R.Ug =
    insertion R X L (j+1) - insertion R X L j := by
  have hj1 : j+(m+1) ≤ L := by omega
  have hk : j+m < L := by omega
  have hj0 : j < L := by omega
  let F := siteHom α _ (padL d 0 L j (m+1) A)
  have hu : Commute (R.Uk j) F := by
    rw [← pad_prefix R hj0.le]
    exact pad_comm _ fun P =>
      commute_separate (pad_before P) ((pad_after A).weaken (by omega))
  have hw : Commute (rest R L (j+(m+1))) F := by
    unfold rest
    rw [← pad_full R (Nat.add_sub_of_le hj1).le]
    exact pad_comm _ fun P => (commute_separate (pad_before A) (pad_after P)).symm
  have he := congrArg (pad L j) h
  rw [ad_apply,map_sub,pad_mul _ _ hj1,pad_mul _ _ hj1,pad_site,
      map_sub,pad_mul _ _ hj1,pad_mul _ _ hj1,pad_nested_joint hj1 (by omega),
      pad_nested_joint hj1 (by omega),pad_gate R hj1 (0:Fin (m+1)) ⟨j,hj0⟩
        (by simp),pad_gate R hj1 (Fin.last m) ⟨j+m,hk⟩ rfl] at he
  change F * _ - _ * F = _ at he
  change adM F R.Ug = _
  have h0 : adM F (rest R L (j+(m+1))) = 0 := sub_eq_zero.mpr hw.symm.eq
  have h1 : adM F (R.Uk j) = 0 := sub_eq_zero.mpr hu.symm.eq
  rw [rest_middle R hj1, ad_mul, ad_mul, h0, h1, zero_mul, zero_add, mul_zero, add_zero,
    ad_apply, he, insertion,insertion, R.Uk_succ hj0, show j+1+m = j+(m+1) by omega,
    ← rest_step R hk, show j+m+1 = j+(m+1) by omega]
  simp only [mul_sub,sub_mul,mul_assoc,add_zero]

lemma Variation.telescope (h : Variation R A X) (L : ℕ) :
    adM (siteHom α _ (interval A L)) R.Ug = insertion R X L (L-m) - insertion R X L 0 := by
  rw [ad_apply,interval,map_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl (fun j hj => h.at_site (mem_range.mp hj))).trans
    (Finset.sum_range_sub (fun i => insertion R X L i) (L-m))

private lemma at_right (hL : m ≤ L) :
    insertion R X L (L-m) = pad L (L-m) (X * (R.Ug)ᴴ) * R.Ug := by
  have e := Nat.sub_add_cancel hL
  have he := pad_split R (show (L-m)+m ≤ L from e.le)
  rw [e,R.Uk_eq_Ug, pad_prefix R (Nat.sub_le L m)] at he
  rw [insertion, e, rest, tsub_self, Gate.Pk, one_mul, he, ← mul_assoc,
    ← pad_mul _ _ e.le, mul_assoc X, (R.Ug_unitary).1, mul_one]

private lemma at_left (hL : m ≤ L) :
    insertion R X L 0 = R.Ug * pad L 0 ((R.Ug)ᴴ * X) := by
  have he : R.Ug (r:=L) = rest R L m * pad L 0 (R.Ug (r:=m)) := by
    rw [pad_prefix R hL, rest_join R hL]
  rw [insertion,zero_add,Gate.Uk,mul_one,he,mul_assoc,← pad_mul _ _ (by omega),
    ← mul_assoc, (R.Ug_unitary).2, one_mul]

theorem Variation.split (h : Variation R A X) (hL : m ≤ L)
    {O B : Obs d L} (ho : Interior m O) (hb : Interior m B) :
    Split R.Ug (siteHom α _ (interval A L)) (siteHom α _ O) (siteHom α _ B) := by
  refine ⟨pad L (L-m) (X * (R.Ug)ᴴ), -pad L 0 ((R.Ug)ᴴ * X), ?_, ?_, ?_⟩
  · rw [mul_neg,← sub_eq_add_neg,← at_left hL,← at_right hL]
    exact h.telescope L
  · exact pad_comm _ fun P => (commute_separate ho.2 (pad_after P)).symm
  · exact (pad_comm _ fun P =>
      commute_separate (pad_before P) (hb.1.weaken (by omega))).neg_left

end Kpz.Yangian.Range.Row
