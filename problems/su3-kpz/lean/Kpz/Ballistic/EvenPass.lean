import Kpz.Ballistic.Parity
import Kpz.Ballistic.EndWeight

/-!
# Even observables of a pass

Only the commutant on the even register subspace matters for the
variance estimate. Each partial pass and each inserted observable
preserve the product parity, as does the Gibbs state in a field.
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
variable {g : One d} {τ : Matrix α α ℂ}
namespace Parity

omit [Nonempty α] [NeZero d] in
lemma aux {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ)
    (h : Commute Q τ) : Commute (auxHom α _ Q) (τ ⊗ₖ D) := by
  rw [auxHom_apply]
  apply Commute.symm
  show _ * _ = _ * _
  rw [← mul_kronecker_mul,← mul_kronecker_mul,h.eq,Matrix.mul_one,Matrix.one_mul]

omit [Nonempty α] in
lemma site (h : Commute X (τ ⊗ₖ g)) (i : Fin n) :
    Commute (thA i X) (τ ⊗ₖ tp g) := by
  rw [kron_tp_split τ g i]
  exact (h.map (thA i)).mul_right
    (commute_siteHom_thA (fun _ _ => tpv_upd_comm_loc g i _) X).symm

omit [Nonempty α] in
lemma prefix_pass (h : Commute R.R (τ ⊗ₖ g)) (k n : ℕ) :
    Commute (R.Uk (r:=n) k) (τ ⊗ₖ tp g) := by
  induction k with
  | zero => rw [Gate.Uk]; exact Commute.one_left _
  | succ k ih =>
    rw [Gate.Uk]
    split
    · exact (site h _).mul_left ih
    · exact ih

omit [Nonempty α] [NeZero d] in
lemma adjoint (hg : gᴴ = g) (ht : τᴴ = τ) {A : Joint α d n}
    (ha : Commute A (τ ⊗ₖ tp g)) : Commute Aᴴ (τ ⊗ₖ tp g) := by
  have hh := congrArg Matrix.conjTranspose ha.eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_kron,tp_conjTranspose,hg,ht] at hh
  exact hh.symm

omit [Nonempty α] in
lemma sum (hg : gᴴ = g) (ht : τᴴ = τ) (hr : Commute R.R (τ ⊗ₖ g))
    (hx : Commute X (τ ⊗ₖ g)) (n : ℕ) :
    Commute (passSum R X n) (τ ⊗ₖ tp g) := by
  refine Commute.sum_left _ _ _ fun i _ => ?_
  have h := prefix_pass hr i.val n
  exact ((adjoint hg ht h).mul_left (site hx i)).mul_left h

lemma field (hg : gᴴ = g) (hs : g * g = 1) (he : Commute η.h (tp g))
    (hc : Commute ψ g) (hp : ψᴴ = ψ) (β : ℝ) :
    Commute (fieldAt η β hp false).h (tp g) := by
  change Commute (loc (1 : Fin 2) (-ψ) + β • η.h) (tp g)
  refine Commute.add_left ?_ (he.smul_left β)
  apply Commute.symm
  show _ * _ = _ * _
  rw [tp_loc (show gᴴ * g = 1 by rw [hg,hs]),hg,← (hc.neg_left).eq,
    Matrix.mul_assoc _ g g,hs,Matrix.mul_one]

end Parity

end Kpz.Ballistic
