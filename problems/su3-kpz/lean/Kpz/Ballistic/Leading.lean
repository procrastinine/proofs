import Kpz.Ballistic.TensorDetects
import Kpz.Ballistic.Detached

/-!
# A ballistic test using only the first coefficient

A scalar summand in the first coefficient drops out of the derivative.
For a tensor expansion the two remaining factors are the polarized
register average and the ordinary physical end mean.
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
variable {F : ℝ → Gate α d} {u : ℝ}
variable {ι : Type} [Fintype ι]
    {A : ι → Matrix α α ℂ} {B : ι → One d} {c z : ℂ}

lemma detached_affine (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hψ : Admissible η ψ) (hq : Admissible η q) (β : ℝ)
    (A : ι → Matrix α α ℂ) (B : ι → One d) (c z : ℂ) :
    endMean η β P ψ (0 : Term α d) (c • (∑ i, A i ⊗ₖ B i) + z • 1) Q q =
      fun v => c * independent η β P ψ Q q A B v + z := by
  funext v
  have hh : (P + (v:ℂ) • Q)ᴴ = P + (v:ℂ) • Q := by
    rw [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hP,hQ]
  have hp := Kpz.ThermalOrder.Boundary.vary_admissible hψ hq v
  have ht := tendsto_finsetSum (univ : Finset ι) fun i _ =>
    (physical_limit hp β (B i)).const_mul (gibbs (-(P + (v:ℂ) • Q)) 1 (A i))
  refine Tendsto.limUnder_eq (((ht.const_mul c).add_const z).congr fun n => ?_)
  have he : ((β:ℂ) • (0 : Term α d) - auxHom α _ (P + (v:ℂ) • Q))ᴴ =
      (β:ℂ) • 0 - auxHom α _ (P + (v:ℂ) • Q) := by
    rw [smul_zero,zero_sub,conjTranspose_neg,conjTranspose_auxHom,hh]
  rw [measured,map_add (thA _),map_smul (thA _),map_smul (thA _),map_one (thA _),gibbs_add,gibbs_smul,gibbs_smul,
    gibbs_one _ _ (weight_herm (show (ψ + (v:ℂ) • q)ᴴ = ψ + (v:ℂ) • q from hp.herm) he),mul_one,map_sum,gibbs_sum]
  exact congrArg (fun y => c*y+z) (sum_congr rfl fun i _ => (free_pair hh hp _ _ β n).symm)

theorem expansion_limit {S : Term α d}
    (a : Expansion F S (c • (∑ i, A i ⊗ₖ B i) + z • 1))
    (h : ∀ᶠ u in atTop, Regular η F u)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hp : Admissible η ψ) (hq : Admissible η q)
    (hF : ∀ᶠ t in atTop, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in atTop, Commute (F t).R (localCharge Q q))
    (β : ℝ) :
    Tendsto (fun u => rescale u * deriv (endTest η β P ψ Q q F u) 0) atTop
      (𝓝 (c * deriv (independent η β P ψ Q q A B) 0)) := by
  have ht := large h hP hQ hpq hc hp hq hF hQF a.vanishes a.scaled β
  have hd : DifferentiableAt ℝ (independent η β P ψ Q q A B) 0 := by
    rw [← detached_mean hP hQ hp hq,endMean_eq η β P hp.herm]
    exact ((detached_conserved hP hQ hpq hc hp hq β).hasDerivAt _).differentiableAt
  rw [detached_affine hP hQ hp hq,((hd.hasDerivAt.const_mul c).add_const z).deriv] at ht
  exact ht

theorem expansion_test {S : Term α d}
    (a : Expansion F S (c • (∑ i, A i ⊗ₖ B i) + z • 1))
    (h : ∀ᶠ u in atTop, Regular η F u)
    (hs : ∀ᶠ u in atTop, Simple (F u)) (hc' : c ≠ 0)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hq : Admissible η q) (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (hF : ∀ᶠ t in atTop, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in atTop, Commute (F t).R (localCharge Q q))
    (hne : deriv (independent η β P ψ Q q A B) 0 ≠ 0) :
    0 < ((G.charge q hq.conserved hχ).spectrum.symm.I 0).real {0} := by
  have hh := expansion_limit a h hP hQ hpq hc ⟨G.real,G.conserved⟩ hq hF hQF β
  obtain ⟨u,hu,hs',hf,hf',hn⟩ := (h.and (hs.and ((nearby hF).and
    ((nearby hQF).and (hh.eventually_ne (mul_ne_zero hc' hne)))))).exists
  exact hu.ballistic hs' hP hQ hpq hc hq G hχ hf hf' (right_ne_zero_of_mul hn)

theorem expansion_ballistic {S : Term α d}
    (a : Expansion F S (c • (∑ i, A i ⊗ₖ B i) + z • 1))
    (h : ∀ᶠ u in atTop, Regular η F u)
    (hS : ∀ Z, Commute S (auxHom α _ Z))
    (hx : Detects 1 (∑ i, A i ⊗ₖ B i)) (hc' : c ≠ 0)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hq : Admissible η q) (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (hF : ∀ᶠ t in atTop, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in atTop, Commute (F t).R (localCharge Q q))
    (hne : deriv (independent η β P ψ Q q A B) 0 ≠ 0) :
    0 < ((G.charge q hq.conserved hχ).spectrum.symm.I 0).real {0} := by
  have hs : ∀ᶠ u in atTop, Simple (F u) := by
    filter_upwards [a.even_simple (hx.affine hc' z) (fun Y _ => hS Y)] with u hu Y hY
    exact hu Y (Commute.one_right _) hY
  exact expansion_test a h hs hc' hP hQ hpq hc hq G hχ hF hQF hne

end Kpz.Ballistic
