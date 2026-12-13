module

public import Squeezing.SpectrumGibbs
public import Squeezing.Axial
public import Squeezing.GibbsSymmetry

@[expose] public section

/-!
# Equilibrium transitions from a Hamiltonian and a charged observable
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace

/-- The charge need not include all spins in the Hilbert space.
A is scaled so that its squared amplitude concentrates at one. -/
structure Magnet (N : ℕ) where
  H : Op N
  Q : Op N
  A : Op N
  hH : H.toLinearMap.IsSymmetric
  hQ : Q.toLinearMap.IsSymmetric
  conserved : Commute H Q
  raises : Q*A - A*Q = A

variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

/-- Simultaneous eigenvectors. The index includes degeneracy. -/
structure Frame (m : Magnet N) where
  ι : Type
  finite : Fintype ι
  B : OrthonormalBasis ι ℂ (Space N)
  E : ι → ℝ
  charge : ι → ℝ
  hE : ∀ i, m.H (B i) = (E i:ℂ) • B i
  hq : ∀ i, m.Q (B i) = (charge i:ℂ) • B i

attribute [instance] Frame.finite

theorem exists_frame : Nonempty m.Frame := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by
    simp [Space,finrank_euclideanSpace,Exchange.Config]
  obtain ⟨b,E,q,_,he,hq,_⟩ := Axial.triple_basis hd m.H m.Q m.Q m.hH m.hQ m.hQ
    m.conserved m.conserved (Commute.refl _)
  exact ⟨⟨_,inferInstance,b,E,q,he,hq⟩⟩

def frame := Classical.choice m.exists_frame

namespace Frame

variable {m} (b : m.Frame)

theorem inhabited : Nonempty b.ι := by
  by_contra! h
  have h0 : Module.finrank ℂ (Space N) = 0 := by
    rw [Module.finrank_eq_card_basis b.B.toBasis,Fintype.card_eq_zero]
  simp [Space,finrank_euclideanSpace,Exchange.Config] at h0

def partition (β : ℝ) := ∑ i, Real.exp (-β*b.E i)
def prob (β : ℝ) (i : b.ι) := Real.exp (-β*b.E i)/b.partition β

theorem partition_pos (β : ℝ) : 0 < b.partition β := by
  let _ := b.inhabited
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem prob_sum (β : ℝ) : ∑ i, b.prob β i = 1 := by
  unfold prob
  rw [←Finset.sum_div]
  exact div_self (b.partition_pos β).ne'

theorem prob_pos (β : ℝ) (i : b.ι) : 0 < b.prob β i :=
  div_pos (Real.exp_pos _) (b.partition_pos β)

def entry (A : Op N) (i j : b.ι) := ⟪b.B j,A (b.B i)⟫_ℂ
def strength (i j : b.ι) := ‖b.entry m.A i j‖^2

theorem charge_support (i j : b.ι) (h : b.strength i j ≠ 0) :
    b.charge j = b.charge i+1 := by
  have hn : b.entry m.A i j ≠ 0 := by
    intro hz
    exact h (by rw [strength,hz,norm_zero,zero_pow (by decide : 2 ≠ 0)])
  have he := congrArg (fun T : Op N => b.entry T i j) m.raises
  change ⟪b.B j,m.Q (m.A (b.B i)) - m.A (m.Q (b.B i))⟫_ℂ = b.entry m.A i j at he
  have hs : ⟪m.Q (b.B j),m.A (b.B i)⟫_ℂ = ⟪b.B j,m.Q (m.A (b.B i))⟫_ℂ :=
    m.hQ _ _
  rw [inner_sub_right,←hs,b.hq,b.hq,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal] at he
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ hn
  push_cast
  unfold entry at *
  linear_combination he

/-- Construct the weights, charge and gap directly in the joint eigenbasis. -/
def data (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε) : Gibbs r ε where
  State := b.ι
  finite := b.finite
  p := b.prob β
  prob i := (b.prob_pos β i).le
  sum := b.prob_sum β
  q i := ε*b.charge i
  z i j := β/(r*ε)*(b.E j-b.E i)
  a := b.strength
  pos i j := sq_nonneg _
  step i j hij := by rw [b.charge_support i j hij]; ring
  balance i j := by
    rw [prob,prob,div_mul_eq_mul_div,←Real.exp_add]
    congr 2
    field_simp
    ring
  scale := hr
  spacing := he

theorem weighted (β : ℝ) (T : Op N) :
    gibbs m.H T β = ∑ i, b.prob β i * expval T (b.B i) := by
  rw [gibbs_diagonal _ _ β b.B b.E b.hE,Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold prob partition
  ring

variable (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε)

theorem moment : (b.data hβ hr he).moment = ε^2*gibbs m.H (m.Q^2) β := by
  rw [b.weighted β,Finset.mul_sum]
  change (∑ i, b.prob β i*(ε*b.charge i)^2) = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hq : expval (m.Q^2) (b.B i) = (b.charge i)^2 := by
    apply level_expval _ _ _ (b.B.norm_eq_one i)
    change m.Q (m.Q (b.B i)) = _
    rw [b.hq,map_smul,b.hq,smul_smul,Complex.ofReal_pow,sq]
  rw [hq]; ring

end Frame

end Magnet

end Squeezing.RotationSpectrum
