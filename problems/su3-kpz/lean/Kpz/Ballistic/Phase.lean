import Kpz.Yangian.HighRapidity
import Kpz.Ballistic.Leading
import Kpz.ThermalCurrent.VertexTrainPhysical

/-!
# Reciprocal expansion of the spectral phases

Each edge of the tensor graph contributes a rational phase tending
to one. Its linear coefficient is the difference of the two coupling
eigenvalues, so the sum along a path only depends on the endpoints.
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

namespace Reciprocal

def First (f : ℝ → ℂ) (x : ℝ) : Prop :=
  ∃ g : ℝ → ℂ, ContDiffAt ℝ 2 g 0 ∧ g 0 = 1 ∧
    HasDerivAt g (Complex.I * (x:ℂ)) 0 ∧ ∀ t : ℝ, t ≠ 0 → g t = f t⁻¹

lemma one : First (fun _ => 1) 0 := by
  refine ⟨fun _ => 1,contDiffAt_const,rfl,?_,fun _ _ => rfl⟩
  simpa only [Complex.ofReal_zero,mul_zero] using hasDerivAt_const (0:ℝ) (1:ℂ)

lemma First.mul {f g : ℝ → ℂ} {x y : ℝ} (h : First f x) (k : First g y) :
    First (fun t => f t * g t) (x + y) := by
  obtain ⟨a,ha,ea,da,sa⟩ := h
  obtain ⟨b,hb,eb,db,sb⟩ := k
  refine ⟨fun t => a t * b t,ha.mul hb,by simp [ea,eb],?_,fun t ht => ?_⟩
  · simpa only [ea,eb,mul_one,one_mul,Complex.ofReal_add,mul_add] using! da.mul db
  · simp only [sa t ht,sb t ht]

lemma edge (x : ℝ) : First (phase x) x := by
  let c := Complex.I / 2 * x
  let a (t : ℝ) := c * (t:ℂ)
  have ha : ContDiffAt ℝ 2 a 0 :=
    contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt
  have hd : HasDerivAt a c 0 := by
    simpa only [mul_one] using
      (show HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 from Complex.ofRealCLM.hasDerivAt).const_mul c
  have hz : a 0 = 0 := by simp [a]
  have hn : 1 - a 0 ≠ 0 := by simp [hz]
  let r (t : ℝ) := (1+a t)/(1-a t)
  have ho : ContDiffAt ℝ 2 (fun _ : ℝ => (1:ℂ)) 0 := contDiffAt_const
  have hr : ContDiffAt ℝ 2 r 0 := by
    unfold r; simp only [div_eq_mul_inv]
    exact (ho.add ha).mul ((ho.sub ha).inv hn)
  have h0 : r 0 = 1 := by simp [r,hz]
  refine ⟨r,hr,h0,?_,fun t ht => ?_⟩
  · have ht := (hr.differentiableAt (by decide)).hasDerivAt
    have hn' : ∀ᶠ t in 𝓝 (0:ℝ), (1:ℂ) - a t ≠ 0 :=
      (ho.sub ha).continuousAt.tendsto.eventually_ne hn
    have eq : r * (fun t => 1 - a t) =ᶠ[𝓝 0] (fun t => 1 + a t) :=
      hn'.mono fun t hy => div_mul_cancel₀ (1 + a t) hy
    have hh := ((ht.mul (hd.const_sub 1)).congr_of_eventuallyEq eq.symm).unique (hd.const_add 1)
    simp only [hz,h0,sub_zero,mul_one,one_mul] at hh
    have he : deriv r 0 = Complex.I * (x:ℂ) := by
      unfold c at hh
      linear_combination hh
    rwa [← he]
  · have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    unfold r phase a c
    symm
    rw [← mul_div_mul_right _ _ ht',add_mul,sub_mul,Complex.ofReal_inv,inv_mul_cancel₀ ht']

omit [NeZero d] in
lemma along (h : S.Labels root z) (j : J) :
    First (fun t => z t j) (S.x j - S.x root) := by
  apply along_graph (p:=fun l => First (fun t => z t l) (S.x l - S.x root))
    S.preconnected (root:=root) _ _ j
  · simpa only [h.root_value,sub_self] using one
  · intro l k e hk
    have ht := (edge (S.x l - S.x k)).mul hk
    rw [show S.x l - S.x k + (S.x k - S.x root) = S.x l - S.x root by ring] at ht
    rw [show (fun t => z t l) = (fun t => phase (S.x l - S.x k) t * z t k) from
      funext (h.step e)]
    exact ht

end Reciprocal

end Kpz.Ballistic
