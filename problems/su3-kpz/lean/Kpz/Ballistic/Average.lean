import Kpz.Ballistic.OverlapError

/-!
# The overlap of a block of currents

Summing the register term over a block produces a difference of
partial passes. Its contribution grows at most like the square root
of the chain length, even though a single visit can have order one
correlation with the end.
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
open Kpz.ThermalOrder

def strip (a m : ℕ) := Ico (a:ℤ) ((a+m:ℕ):ℤ)

lemma strip_card (a m : ℕ) : (strip a m).card = m := by
  rw [strip,Int.card_Ico]
  omega

lemma strip_sum {M : Type*} [AddCommMonoid M] (F : ℤ → M) (a m : ℕ) :
    ∑ x ∈ strip a m, F x = ∑ i ∈ range m, F ((a+i:ℕ):ℤ) := by
  symm
  refine sum_bij' (fun i _ => ((a+i:ℕ):ℤ)) (fun x _ => x.toNat-a) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals simp only [strip,mem_range,mem_Ico]; intros; omega

def window (η : Bond d) (q : One d) (n a m : ℕ) :=
  ∑ x ∈ strip a m, placeAt (η.jcur2 q) n x

lemma block_error (F G : ℕ → ℂ) (z : ℂ) {a m : ℕ} {c e : ℝ}
    (hg : ∀ k, k ≤ a+m → ‖∑ j ∈ range k, G j‖ ≤ c)
    (h : ∀ i < m, ‖F i + z - G (a+i)‖ ≤ e) :
    ‖∑ i ∈ range m, F i + (m:ℂ)*z‖ ≤ 2*c + m*e := by
  have he := norm_sum_le_of_le (range m) (fun i hi => h i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul] at he
  have hk := hg _ le_rfl
  rw [sum_range_add] at hk
  have hl : ‖∑ i ∈ range m, G (a+i)‖ ≤ 2*c := by
    rw [two_mul]
    exact le_trans (b := ‖(∑ i ∈ range a, G i) + (∑ i ∈ range m, G (a+i)) -
      ∑ i ∈ range a, G i‖) (by rw [add_sub_cancel_left])
      ((norm_sub_le _ _).trans (add_le_add hk (hg _ (by omega))))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hl).trans_eq (add_comm _ _))

namespace Jet
variable (J : Jet η R)

theorem window_overlap (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q) (hs : J.Sufficient ψ Q) (β : ℝ) :
    ∃ C D ρ : ℝ, 0 < C ∧ 0 < D ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n a m r : ℕ, 3*r+2 ≤ a →
      a+m+3*r+2 ≤ n →
      ‖J.currentPair β P ψ n (window η q n a m) + (m:ℂ)*J.response β P ψ Q q n‖ ≤
        2*(C * Real.sqrt (n+1:ℕ)) + m*(D * ρ^r * (n+1:ℕ)) := by
  obtain ⟨C,hC,hs'⟩ := J.record_size hp hs hq.aux β
  obtain ⟨D,ρ,hD,hρ,hρ',he⟩ := J.cut_error hp hq β
  refine ⟨C,D,ρ,hC,hD,hρ,hρ',fun n a m r ha hm => ?_⟩
  rw [window,strip_sum,map_sum]
  refine block_error _ (fun i => pairing (J.state β P ψ false n) (J.farEnd n)
    (record R Q (n+1) i)) _ (a:=a+1) (fun k hk => hs' n k (by omega)) ?_
  intro i hi
  rw [show a+1+i = a+i+1 by omega]
  exact he ⟨a+i,by omega⟩ (by simp; omega) (by simp; omega)

end Jet

end Kpz.Ballistic
