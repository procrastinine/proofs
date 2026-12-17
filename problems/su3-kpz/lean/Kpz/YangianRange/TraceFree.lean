import Kpz.YangianRange.Bond

/-!
# Scalar energies and reality of the highest coefficient

Subtracting the normalized trace commutes with all observables and
leaves the component using both endpoints unchanged. Hermiticity
survives the reduction to a shorter window, so proportionality of
highest terms gives a real coefficient at every step.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {X Y : Obs d L} {F H S : ∀ L, Obs d L}

def traceFree (X : Obs d L) := X - ntr X • (1 : Obs d L)

lemma traceFree_trace (X : Obs d L) : ntr (traceFree X) = 0 := by
  rw [traceFree,ntr_sub,ntr_smul,ntr_one,mul_one,sub_self]

omit [NeZero d] in
lemma traceFree_spin (hi : SpinInvariant V X) : SpinInvariant V (traceFree X) :=
  fun a => (hi a).sub_left ((Commute.one_left _).smul_left _)

omit [NeZero d] in
lemma traceFree_herm (hx : Xᴴ = X) : (traceFree X)ᴴ = traceFree X := by
  rw [traceFree,conjTranspose_sub,conjTranspose_smul,← ntr_conjTranspose,hx,conjTranspose_one]

lemma traceFree_top (A : Obs d (m+1)) : topPart (traceFree A) = topPart A := by
  rw [traceFree,topPart,map_sub,map_smul,endsPart_left (MU.comm_one _),smul_zero,sub_zero]

lemma traceFree_interval (A : Obs d (m+1)) (L : ℕ) :
    interval (traceFree A) L = interval A L - (((L-m:ℕ):ℂ) * ntr A) • 1 := by
  rw [traceFree,interval_sub,interval_smul]
  have ei : interval (1:Obs d (m+1)) L = ((L-m:ℕ):ℂ) • (1:Obs d L) := by
    rw [interval,sum_congr rfl (g:=fun _ => (1:Obs d L)) (fun i h =>
      Kpz.Experiment.pad_identity (by have := mem_range.mp h; omega) 0),
      sum_const,card_range,Nat.cast_smul_eq_nsmul]
  rw [ei,smul_smul,mul_comm]

omit [NeZero d] in
lemma occupied_herm (hx : Xᴴ = X) (i : Fin L) : (occupied i X)ᴴ = occupied i X := by
  rw [occupied_apply,conjTranspose_sub,MU.ptr_conjTranspose _ (siteMU_star i),hx]

omit [NeZero d] in
lemma topPart_herm (ha : Aᴴ = A) : (topPart A)ᴴ = topPart A := by
  rw [topPart,endsPart_apply,occupied_herm (occupied_herm ha _)]

lemma dropLeft_herm (ha : Aᴴ = A) : (dropLeft A)ᴴ = dropLeft A := by
  apply pad_injective (d:=d) (o:=1) (L:=m+1) (by omega)
  rw [Kpz.Experiment.pad_adjoint,← ptr_left,MU.ptr_conjTranspose _ (siteMU_star _),ha]

lemma dropRight_herm (ha : Aᴴ = A) : (dropRight A)ᴴ = dropRight A := by
  apply pad_injective (d:=d) (o:=0) (L:=m+1) (by omega)
  rw [Kpz.Experiment.pad_adjoint,← ptr_right,MU.ptr_conjTranspose _ (siteMU_star _),ha]

lemma shorter_herm (ha : Aᴴ = A) : (shorter A)ᴴ = shorter A := by
  rw [shorter,conjTranspose_add,dropLeft_herm ha,dropRight_herm (occupied_herm ha _)]

omit [NeZero d] in
lemma hermitian_ratio (hx : Xᴴ = X) (hy : Yᴴ = Y) (hn : Y ≠ 0)
    (he : ∃ z : ℂ, X = z • Y) : ∃ t : ℝ, X = (t:ℂ) • Y := by
  obtain ⟨z,rfl⟩ := he
  have hz : star z = z := by
    rw [conjTranspose_smul,hy] at hx
    exact smul_left_injective ℂ hn hx
  have hi := congrArg Complex.im hz
  rw [Complex.star_def,Complex.conj_im] at hi
  have hr : (z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    rw [Complex.ofReal_im]
    linarith
  exact ⟨z.re,by rw [hr]⟩

lemma InteriorCommutes.traceFree (hc : InteriorCommutes (interval A) H) :
    InteriorCommutes (interval (traceFree A)) H := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,?_⟩
  filter_upwards [hk] with L hL i hl hr Q
  rw [traceFree_interval,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_right]
  exact hL i hl hr Q

omit [NeZero d] in
lemma InteriorCommutes.subtract (hf : InteriorCommutes F H) (hs : InteriorCommutes S H) (z : ℂ) :
    InteriorCommutes (fun L => F L - z • S L) H := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := hs
  refine ⟨k+j,?_⟩
  filter_upwards [hk,hj] with L hL hu i hl hr Q
  have he : adM (F L - z • S L) (H L) = adM (F L) (H L) - z • adM (S L) (H L) := by
    rw [ad_apply,ad_apply,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      smul_sub]; abel
  rw [he]
  exact (hL i (by omega) (by omega) Q).sub_left ((hu i (by omega) (by omega) Q).smul_left _)

end Kpz.Yangian.Range
