import Kpz.Ballistic.Phase

/-!
# A regular family for a rational bond

Rescaling the parameter by half the constant in the local spin test
puts the physical gate equation in derivative form. The spectral gate
has a constant phase at infinity.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalRegister
variable {N : ℕ} {𝔤 : LieAlg N} {D : Rep 𝔤 α} {V : Rep 𝔤 (Fin d)}
    {J : Type} [Fintype J] {S : PairSpectrum D V J}
    {root : J} {z : ℝ → J → ℂ} {k : Two d} {σ : ℝ} {y : Fin N → ℝ}

namespace Spectral

variable (h : S.Labels root z)

def family (σ : ℝ) (u : ℝ) := spectralGate h (σ/2*u)

omit [NeZero d] in
lemma smooth (σ u : ℝ) : ContDiffAt ℝ 2 (gateFn (family h σ)) u := by
  apply (contDiffAt_const (c:=Complex.I)).smul
  refine ContDiffAt.sum (f:=fun j t => z (σ/2*t) j • S.P j) fun j _ => ?_
  have hs : ContDiffAt ℝ 2 (fun x => z x j) (σ/2*u) := ((h.rational j).smooth 2).contDiffAt
  exact (hs.comp u (contDiffAt_const.mul contDiffAt_id)).smul contDiffAt_const

omit [NeZero d] in
lemma derivative (σ u : ℝ) :
    deriv (gateFn (family h σ)) u =
      ((σ/2:ℝ):ℂ) • Complex.I • S.op (fun j => deriv (fun v => z v j) (σ/2*u)) := by
  have ht : HasDerivAt (fun x => σ/2*x) (σ/2) u := by
    simpa using (hasDerivAt_id' u).const_mul (σ/2)
  have hd := (h.op_hasDerivAt (σ/2*u)).scomp u ht
  rw [Complex.coe_smul,smul_comm (σ/2)]
  exact (hd.const_smul Complex.I).deriv

theorem regular (he : η.h = toCfg k) (hi : Invariant V k) (hy : y ≠ 0)
    (ht : Test V k σ (V.act y)) (u : ℝ) : Regular η (family h σ) u := by
  refine ⟨smooth h σ u,k,he,Eventually.of_forall fun t => ?_⟩
  rw [derivative]
  exact TraceTrain.physical hi hy ht h _

omit [NeZero d] in
lemma total (σ u : ℝ) (v : Fin N → ℝ) :
    Commute (family h σ u).R (localCharge (D.act v) (V.act v)) := by
  rw [localCharge,Rep.act,Rep.act,map_sum,map_sum,← sum_add_distrib]
  refine Commute.sum_right _ _ _ fun i _ => ?_
  rw [map_smul,map_smul,← smul_add]
  exact ((spectral_intertwines h _).total i).smul_right _

omit [NeZero d] in
include h in
lemma reciprocal :
    ∃ f : ℝ → Term α d, ContDiffAt ℝ 2 f 0 ∧ f 0 = 1 ∧
      HasDerivAt f (Complex.I • (pairX D V - (S.x root:ℂ) • 1)) 0 ∧
      ∀ t : ℝ, t ≠ 0 → f t = S.op (z t⁻¹) := by
  choose g hg eg dg sg using (show ∀ j : J, ∃ g : ℝ → ℂ, ContDiffAt ℝ 2 g 0 ∧
    g 0 = 1 ∧ HasDerivAt g (Complex.I * ((S.x j - S.x root:ℝ):ℂ)) 0 ∧
    ∀ t : ℝ, t ≠ 0 → g t = z t⁻¹ j from Reciprocal.along h)
  refine ⟨fun t => S.op (fun j => g j t),?_,?_,?_,fun t ht => ?_⟩
  · exact ContDiffAt.sum (f:=fun j t => g j t • S.P j)
      fun j _ => (hg j).smul contDiffAt_const
  · simp only [eg,S.op_const,one_smul]
  · have he : Complex.I • (pairX D V - (S.x root:ℂ) • 1) =
        ∑ j, (Complex.I * ((S.x j - S.x root:ℝ):ℂ)) • S.P j := by
      rw [← S.coupling_op,← S.complete]
      simp only [PairSpectrum.op,Complex.ofReal_sub,smul_sub,Finset.smul_sum,
        mul_smul,sub_smul,sum_sub_distrib]
    rw [he]
    exact HasDerivAt.fun_sum (A:=fun j t => g j t • S.P j)
      fun j _ => (dg j).smul_const _
  · simp only [sg _ t ht]

omit [NeZero d] in
include h in
/-- After rescaling the parameter, the first nonconstant coefficient
is the interaction between the two spins up to a scalar. -/
theorem expansion (hσ : σ ≠ 0) :
    Nonempty (Expansion (family h σ) (Complex.I • 1)
      (((σ/2:ℝ):ℂ)⁻¹ • pairX D V + (-((σ/2:ℝ):ℂ)⁻¹ * (S.x root:ℂ)) • 1)) := by
  obtain ⟨f,hf,e,d,t⟩ := reciprocal h
  let c := (σ/2)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (div_ne_zero hσ two_ne_zero)
  let g := fun x : ℝ => Complex.I • f (c*x)
  have hg : ContDiffAt ℝ 2 (fun x => c*x) 0 := contDiffAt_const.mul contDiffAt_id
  have hg' : HasDerivAt (fun x => c*x) c 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
  refine ⟨⟨g,?_,?_,?_,?_,?_⟩⟩
  · have hf' : ContDiffAt ℝ 2 f (c*0) := by rwa [mul_zero]
    exact (contDiffAt_const (c:=Complex.I)).smul (hf'.comp 0 hg)
  · simp [g,e]
  · rw [conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,smul_smul,Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,
      neg_neg,one_smul]
  · have hd : HasDerivAt f (Complex.I • (pairX D V - (S.x root:ℂ) • 1)) (c*0) := by
      rwa [mul_zero]
    have hh := (hd.scomp 0 hg').const_smul Complex.I
    convert hh using 1 <;> try rfl
    rw [Matrix.smul_mul,Matrix.one_mul,← Complex.coe_smul]
    unfold c
    rw [Complex.ofReal_inv,smul_comm ((↑(σ/2:ℝ):ℂ)⁻¹) Complex.I,
      smul_sub,neg_mul,neg_smul,sub_eq_add_neg,mul_smul]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    change Complex.I • S.op (z (σ/2*u)) = g u⁻¹
    unfold g
    rw [t _ (mul_ne_zero hc (inv_ne_zero hu.ne')),mul_inv,inv_inv]
    simp only [inv_inv]

end Spectral

end Kpz.Ballistic
