module

public import Quench.Three.Characters.VacuumCount
public import Quench.Potts.Marks.Translation

/-!
# Colour selection of a local spin in the three-state chain

A neutral label forces invariance under the colour cycle for every
vector in the spectral window, even when the chosen basis does not
resolve colour. Averaging over that cycle then makes the matrix
element of each centred spin vanish between two neutral windows.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Matrix

variable {n : ℕ} {a b : Label} {L : RowLine Colour (finRotate n)}
local notation "X" => (Fin n → Colour)

theorem cycle_entry (K : Level n) (hk : K.Neutral) (x : X) :
    K.v (fun i => x i+1) = K.v x := by
  have he := K.cycle
  rw [← Level.charge,hk,one_smul] at he
  have hi (y : X) : ((fun i => y i+1) = (fun i => x i+1)) ↔ y = x := by
    simp only [funext_iff,add_left_inj]
  have h := congrFun he (fun i => x i+1)
  simp only [mulVec,dotProduct,colourShift,Matrix.of_apply,hi,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true] at h
  exact h.symm

theorem invariant_of_overlap
    (h : ∀ K : Level n, star K.v ⬝ᵥ L.v ≠ 0 → K.Neutral) (x : X) :
    L.v (fun i => x i+1) = L.v x := by
  obtain ⟨b,hb⟩ := level_basis n
  have he := congrArg (WithLp.ofLp (p := 2)) (b.sum_repr (WithLp.toLp 2 L.v))
  simp only [WithLp.ofLp_sum,WithLp.ofLp_smul,
    OrthonormalBasis.repr_apply_apply,EuclideanSpace.inner_eq_star_dotProduct] at he
  rw [← he,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨K,hK⟩ := hb i
  rw [← hK,dotProduct_comm L.v]
  by_cases hi : star K.v ⬝ᵥ L.v = 0
  · simp only [hi,zero_smul,Pi.zero_apply]
  simp only [Pi.smul_apply,cycle_entry K (h K hi) x]

theorem Label.invariant (a : Label) (ha : a.Neutral) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n),
      a.Matches (n*L.rate normalization) (n*L.momentum) →
      ∀ x, L.v (fun i => x i+1) = L.v x := by
  filter_upwards [a.matching_sector] with n hn
  intro L hL
  apply invariant_of_overlap
  intro K hk
  refine (hn K ?_).mpr ha
  have hr : K.rate normalization = L.rate normalization := by
    rw [calibrated.rate_eq,calibrated.rate_eq,K.overlap_energy L.H_action hk]
  rw [hr,same_momentum hk]
  exact hL

theorem spin_zero_of_invariant [NeZero n] (S : RowSpectrum Colour n) {f : Colour → ℝ}
    (hf : ∑ c, f c = 0) (i j : X)
    (hi : ∀ x, (S.line i).v (fun k => x k+1) = (S.line i).v x)
    (hj : ∀ x, (S.line j).v (fun k => x k+1) = (S.line j).v x) :
    S.spin f i j = 0 := by
  have he (g : Colour → ℝ) :
      S.spin g i j = S.spin (fun c => g (c+1)) i j := by
    rw [RowSpectrum.spin,RowSpectrum.spin,S.entry_sum,S.entry_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addRight (fun _ => (1:Colour))) _ _ fun x => ?_
    change _ = star ((S.line i).v (fun k => x k+1)) * g (x 0+1) *
      (S.line j).v (fun k => x k+1)
    rw [hi,hj]
  have h₁ := he f
  have h₂ := he (fun c => f (c+1))
  have hg (c : Colour) : (f c:ℂ) + f (c+1) + f (c+1+1) = 0 := by
    have ht : (∑ d : Colour, f (c+d)) = 0 := (Equiv.sum_comp (Equiv.addLeft c) f).trans hf
    rw [Fin.sum_univ_three,add_zero] at ht
    rw [add_assoc c,show (1:Colour)+1 = 2 from rfl]
    exact_mod_cast ht
  have hu : S.spin f i j + S.spin (fun c => f (c+1)) i j +
      S.spin (fun c => f (c+1+1)) i j = 0 := by
    simp only [RowSpectrum.spin,S.entry_sum,← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    rw [← add_mul,← add_mul,← mul_add,← mul_add,hg,mul_zero,zero_mul]
  rw [← h₂,← h₁] at hu
  linear_combination (norm := ring) hu / 3

theorem neutral_pair (a b : Label) (ha : a.Neutral) (hb : b.Neutral)
    (f : Colour → ℝ) (hf : ∑ c, f c = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n),
      ∀ i ∈ window S a, ∀ j ∈ window S b, S.spin f i j = 0 := by
  filter_upwards [a.invariant ha,b.invariant hb] with n hn hm
  intro _ S i hi j hj
  exact spin_zero_of_invariant S hf i j (hn _ ((mem_window S a i).mp hi))
    (hm _ ((mem_window S b j).mp hj))

theorem neutral_spin (a : Label) (ha : a.family = 0 ∨ a.family = 1)
    (f : Colour → ℝ) (hf : ∑ c, f c = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n), S.Orthonormal →
      ∀ i ∈ window S origin, ∀ j ∈ window S a, S.spin f i j = 0 :=
  (neutral_pair origin a (.inl rfl) ha f hf).mono fun _ h _ S _ => h S

end Quench.Potts.Three.Modular
end
