import Kpz.YangianRange.CompactCasimir

/-!
# Realizing the larger algebra on the same physical site

An algebra of traceless Hermitian symmetries containing an irreducible
simple action gives a new simple Lie algebra and an irreducible
representation on the original space. Every old Hermitian direction
is realized by real coefficients in the new generators.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range.Compact

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {K : Space d} {T : Fin n → One d}

lemma Algebra.direction (hv : ∀ a, V.T a ∈ K) (v : Fin N → ℝ) : V.act v ∈ K := by
  simp only [Rep.act,Complex.coe_smul]
  exact K.sum_mem (fun i _ => K.smul_mem _ (hv i))

lemma Frame.nonempty (h : Frame K T) {X : One d} (hx : X ∈ K) (hne : X ≠ 0) :
    Nonempty (Fin n) := by
  by_contra hn
  let : IsEmpty (Fin n) := not_nonempty_iff.mp hn
  obtain ⟨v,hv⟩ := h.span X hx
  exact hne (hv.symm.trans (Fintype.sum_empty _))

lemma Frame.rep [NeZero d] (h : Frame K T) (hk : Algebra K) (hv : ∀ a, V.T a ∈ K) (i : Fin n) :
    ∃ (H : LieAlg n) (W : Rep H (Fin d)), W.T = T := by
  obtain ⟨c,hc,he⟩ := h.positive hk hv i
  let H : LieAlg n :=
    { f := suF T
      f_anti := suF_anti
      f_cyc := suF_cyc
      Cadj := c
      Cadj_pos := hc
      casimir := he
      simple := fun S hs => h.simple hk hv S (by
        intro a v hvs
        apply hs a v hvs) }
  refine ⟨H,⟨T,fun a => hk.herm _ (h.mem a),?_,?_,metric d,h.pair⟩,rfl⟩
  · intro a b
    have hh := congrArg (fun Y => Complex.I • Y) (h.generator hk a b)
    simp only [rot_apply,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] at hh
    exact hh
  intro M hm
  apply V.irred
  intro a
  obtain ⟨w,hw⟩ := h.range_sum (hv a)
  rw [← hw,suEmb_apply]
  exact (Commute.sum_right _ _ M fun b _ => (show Commute M (T b) from hm b).smul_right _).eq

lemma Frame.include_real (h : Frame K V.T) {X : One d} (hx : X ∈ K) :
    ∃ v, V.act v = X := h.range_sum hx

lemma Frame.include_complex (h : Frame K V.T) {X : One d} (hx : X ∈ K) :
    X ∈ lieImage V := by
  obtain ⟨v,rfl⟩ := h.include_real hx
  exact act_mem _ _

lemma Frame.inclusion {H : LieAlg n} {W : Rep H (Fin d)} (h : Frame K W.T)
    (hv : ∀ a, V.T a ∈ K) : lieImage V ≤ lieImage W := by
  rintro X ⟨v,rfl⟩
  rw [Rep.lc_apply]
  exact (lieImage W).sum_mem (fun i _ => (lieImage W).smul_mem _ (h.include_complex (hv i)))

theorem Algebra.realize [NeZero d] (hk : Algebra K) (hv : ∀ a, V.T a ∈ K)
    {v : Fin N → ℝ} (hne : V.act v ≠ 0) :
    ∃ (n : ℕ) (H : LieAlg n) (W : Rep H (Fin d)) (w : Fin n → ℝ),
      Frame K W.T ∧ lieImage V ≤ lieImage W ∧ W.act w = V.act v := by
  obtain ⟨n,T,h⟩ := hk.frame
  obtain ⟨i⟩ := h.nonempty (Algebra.direction hv v) hne
  obtain ⟨H,W,rfl⟩ := h.rep hk hv i
  obtain ⟨w,hw⟩ := h.include_real (Algebra.direction hv v)
  exact ⟨n,H,W,w,h,h.inclusion hv,hw⟩

end Kpz.Yangian.Range.Compact
