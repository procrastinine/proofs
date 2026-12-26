import Kpz.Ballistic.Saturation
import Kpz.ThermalCurrent.VertexJoint
import Kpz.Yangian.TorusSpectrum

/-!
# Comparing simultaneous changes of two charges

The commutator with a field and the commutator with any direction
central in its symmetry algebra have a common spectral resolution
on the complexified Lie algebra. A zero field gap forces the other
gap to vanish. There are only finitely many gaps, independently of
the spin representation.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

lemma components (p : Fin N → ℝ) (v : Fin N → ℂ) (i : Fin N) :
    (adH 𝔤 p *ᵥ v) i =
      Complex.I * (((lieBracket 𝔤 p (fun j => (v j).re) i):ℝ):ℂ) -
        (((lieBracket 𝔤 p (fun j => (v j).im) i):ℝ):ℂ) := by
  simp only [mulVec,dotProduct,adH,Matrix.of_apply,lieBracket,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [show v b = (v b).re + (v b).im * Complex.I from (Complex.re_add_im _).symm]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,zero_add,add_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma kernel (hq : q ∈ Drude.center 𝔤 p) (v : Fin N → ℂ) (h : adH 𝔤 p *ᵥ v = 0) :
    adH 𝔤 q *ᵥ v = 0 := by
  have hz : ∀ i, lieBracket 𝔤 p (fun j => (v j).im) i = 0 ∧
      lieBracket 𝔤 p (fun j => (v j).re) i = 0 := by
    intro i
    have hh := congrFun h i
    rw [components] at hh
    exact ⟨by simpa using congrArg Complex.re hh,by simpa using congrArg Complex.im hh⟩
  have he {a : Fin N → ℝ} (ha : lieBracket 𝔤 p a = 0) : lieBracket 𝔤 q a = 0 := by
    rw [lieBracket_anti,Drude.mem_center.mp hq a ha,neg_zero]
  funext i
  rw [components,he (funext fun j => (hz j).1),he (funext fun j => (hz j).2)]
  simp

def two {X : Type} (a b : X) (i : Bool) := if i then b else a

lemma resolve_two {α : Type} [Fintype α] [DecidableEq α] {H K : Mat α}
    (hh : Hᴴ = H) (hk : Kᴴ = K) (hc : Commute H K) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Resolution (two H K) J) :=
  resolve _ (by intro i; cases i <;> simp [two,hh,hk])
    (by intro i j; cases i <;> cases j <;> first | exact Commute.refl _ | exact hc | exact hc.symm)

lemma commute [NeZero d] (hv : V.cT ≠ 0) (hq : q ∈ Drude.center 𝔤 p) :
    Commute (adH 𝔤 p) (adH 𝔤 q) := by
  have hc : Commute (V.act p) (V.act q) :=
    (Boundary.commute_of_bracket (Drude.center_le _ _ hq)).symm
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  apply V.lc_injective hv
  rw [← mulVec_mulVec,← mulVec_mulVec,← V.comm_act_lc,← V.comm_act_lc,
    ← V.comm_act_lc,← V.comm_act_lc]
  exact ad_comm hc.eq _

/-- A joint eigenoperator of the two commutators, with both
changes controlled by the change in field. -/
def Shift (D : Rep 𝔤 (Fin m)) (p q : Fin N → ℝ) (C : ℝ) (X : One m) (a b : ℝ) : Prop :=
  X ∈ lieImage D ∧ adM (D.act p) X = (a:ℂ) • X ∧
    adM (D.act q) X = (b:ℂ) • X ∧ |b| ≤ C * |a|

def Splits (𝔤 : LieAlg N) (p q : Fin N → ℝ) (C : ℝ) : Prop :=
  ∀ {m : ℕ} (D : Rep 𝔤 (Fin m)) (X : One m), X ∈ lieImage D →
    ∃ (J : Type) (_ : Fintype J) (Y : J → One m) (a b : J → ℝ),
      X = ∑ j, Y j ∧ ∀ j, Shift D p q C (Y j) (a j) (b j)

theorem splits [NeZero d] (hv : V.cT ≠ 0) (hq : q ∈ Drude.center 𝔤 p) :
    ∃ C, 0 < C ∧ Splits 𝔤 p q C := by
  obtain ⟨J,_,⟨R⟩⟩ := resolve_two (adH_herm _ _) (adH_herm _ _) (commute hv hq)
  let a := fun j => R.value j false
  let b := fun j => R.value j true
  have ha (j) : adH 𝔤 p * R.P j = (a j:ℂ) • R.P j := R.eigen j false
  have hb (j) : adH 𝔤 q * R.P j = (b j:ℂ) • R.P j := R.eigen j true
  have hz (j) (hj : a j = 0) : b j = 0 := by
    have ht : adH 𝔤 q * R.P j = 0 := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      rw [← mulVec_mulVec,zero_mulVec]
      exact kernel hq _ (by rw [mulVec_mulVec,ha,hj,Complex.ofReal_zero,zero_smul,zero_mulVec])
    rw [hb] at ht
    exact_mod_cast (smul_eq_zero.mp ht).resolve_right (R.block j).nonzero
  let C := (∑ j, |b j| / |a j|) + 1
  have hc (j) : |b j| ≤ C * |a j| := by
    by_cases hj : a j = 0
    · rw [hz j hj,hj,abs_zero,mul_zero]
    apply (div_le_iff₀ (abs_pos.mpr hj)).mp
    exact (single_le_sum (f:=fun j => |b j| / |a j|) (fun _ _ => by positivity)
      (mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C,by unfold C; positivity,?_⟩
  rintro n A _ ⟨v,rfl⟩
  refine ⟨J,inferInstance,fun j => A.lc (R.P j *ᵥ v),a,b,?_,fun j =>
    ⟨⟨_,rfl⟩,?_,?_,hc j⟩⟩
  · rw [← map_sum,← sum_mulVec,R.total,one_mulVec]
  · rw [ad_apply,A.comm_act_lc,mulVec_mulVec,ha,smul_mulVec,map_smul]
  · rw [ad_apply,A.comm_act_lc,mulVec_mulVec,hb,smul_mulVec,map_smul]

end Gaps


end Kpz.Ballistic
