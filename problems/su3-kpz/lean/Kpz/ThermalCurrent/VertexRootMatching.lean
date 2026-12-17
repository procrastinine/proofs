import Kpz.ThermalCurrent.VertexRootWeight
import Kpz.LaxFamily.Group
import Kpz.ThermalCurrent.VertexPowerFrame

/-!
# Common root coordinates

A Cartan element is determined by its real Lie algebra coefficients
in any nontrivial representation. Thus generators with matching
coordinates have precisely the same root weights, and a nontrivial
auxiliary highest column ensures that no root disappears.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

variable {n : ℕ} {W : Rep G (Fin n)} {U : RootBasis W I J}
    {ν ω ρ : I → ℝ} {X : Matrix (Fin d) Unit ℂ}

lemma nontrivial (hx : R.HighestColumn ν X) (hn : ν ≠ 0) : V.cT ≠ 0 := by
  intro h
  have ht (b : Fin N) : V.T b = 0 := by
    by_contra he
    have hp := re_ntr_conjTranspose_mul_self_pos _ he
    rw [V.herm,V.trace_orth,ite_eq_left rfl,h,Complex.ofReal_zero,Complex.zero_re] at hp
    exact hp.false
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  obtain ⟨z,hz⟩ := R.cartan a
  have hm : R.H a = 0 := by
    rw [← hz]
    simp only [Rep.lc_apply,ht,smul_zero,sum_const_zero]
  have hh := hx.cartan a
  rw [hm,Matrix.zero_mul] at hh
  exact ha (Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hh.symm).resolve_right hx.nonzero))

namespace Matching

variable (m : Matching R W U.H U.E)
include m

theorem act_linear (hc : W.cT ≠ 0) {x : Fin N → ℝ} (hx : W.act x = U.linearH ω) :
    V.act x = R.linearH ω := by
  choose z hz hw using m.cartan
  let c := ∑ a, (ω a:ℂ) • z a
  have he : (fun b => (x b:ℂ)) = c := by
    apply W.lc_injective hc
    rw [← W.act_eq_lc,hx]
    simp only [c,RootBasis.linearH,map_sum,map_smul,hw]
  rw [V.act_eq_lc,he]
  simp only [c,RootBasis.linearH,map_sum,map_smul,hz]

lemma faithful (hV : V.cT ≠ 0) (hu : ∀ j, U.E j ≠ 0) :
    ∀ j, R.E j ≠ 0 := by
  intro j hj
  obtain ⟨z,hz,hw⟩ := m.positive j
  have hn : z = 0 := V.lc_injective hV (by rw [hz,hj,map_zero])
  exact hu j (by rw [← hw,hn,map_zero])

theorem same (hc : W.cT ≠ 0) (hr : ∀ j, R.E j ≠ 0) :
    R.rootWeight = U.rootWeight := by
  ext j a
  obtain ⟨z,hz,hw⟩ := m.positive j
  obtain ⟨v,hv,hv'⟩ := m.cartan a
  let x := fun i => (v i).re
  have ha : W.act x = U.H a :=
    (W.lc_eq_act_of_herm hc (by rw [hv',U.herm])).symm.trans hv'
  have hvx : V.act x = R.H a := by
    rw [V.act_eq_lc,show (fun i => (x i:ℂ)) = v by
      apply W.lc_injective hc
      rw [← W.act_eq_lc,ha,hv'],hv]
  have he : adH G x *ᵥ z = (U.w a j:ℂ) • z := by
    apply W.lc_injective hc
    rw [← W.comm_act_lc,ha,hw,map_smul,hw,← ad_apply,U.eig]
  have hf := V.comm_act_lc x z
  rw [hvx,hz,← ad_apply,R.eig,he,map_smul,hz] at hf
  exact Complex.ofReal_injective (smul_left_injective ℂ (hr j) hf)

theorem frame [Nonempty J] (h : RootFrame U ρ) (hV : V.cT ≠ 0) :
    RootFrame R ρ := by
  have hf := m.faithful hV h.faithful
  have hs := m.same h.positive.ne' hf
  refine ⟨hf,by rw [hs]; exact h.distinct,?_,by rw [hs]; exact h.short,by rw [hs]; exact h.half⟩
  obtain ⟨u,hu⟩ := h.chamber
  refine ⟨u,fun j => ?_⟩
  change 0 < u ⬝ᵥ R.rootWeight j
  rw [hs]
  exact hu j

end Matching

end Reduction
end Kpz.ThermalCurrent
