module

public import Mbl.Probability.JetDirections
public import Mbl.Probability.Signed

/-!
# Isolating a summand by mixed derivatives

Several affine blocks may share all physical fields. Directions that
annihilate different subsets of the blocks can be applied together.
The resulting mixed derivative detects exactly the summands on which
every direction acts. All scalar parts drop out at order two.
-/

@[expose] public section
noncomputable section

open Filter Finset Matrix
open scoped Topology ContDiff

namespace Mbl.Probability

open Jet

variable {I α τ : Type*} [Fintype I] [DecidableEq I] [Fintype α] [LinearOrder α]

namespace SpectralBlock

variable {J : Type*} [Fintype J] [DecidableEq J] (P : SpectralBlock I J)

/-- A linear combination of available field directions. -/
def direction (u : I → ℝ) := ∑ i, (u i : ℂ) • P.B i

theorem along (u x : I → ℝ) (t : ℝ) :
    P.H (x + t • u) = P.H x + (t : ℂ) • P.direction u := by
  rw [P.formula, P.formula x, direction, Finset.smul_sum, add_assoc]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, add_smul, mul_smul, sum_add_distrib]

theorem direction_hermitian (u : I → ℝ) : (P.direction u).IsHermitian := by
  have hh := (P.hermitian u).sub (P.hermitian 0)
  rw [P.formula u, add_sub_cancel_left] at hh
  exact hh

variable [Nonempty α] {x : I → ℝ} {j : J}

theorem jet_at (u : α → I → ℝ) (hs : P.SimpleAt x j)
    {M : Matrix J J ℂ} {C : α → Matrix J J ℂ}
    (hm : P.H x = M) (hc : ∀ i, P.direction (u i) = C i) :
    ∃ p : JetState (affine M C), ∀ S, p.energy S = mixed u (fun y => P.levels y j) S x := by
  have hn : (Fintype.card α : ℕ∞ω) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨he,v,hv,hu,ha⟩ := HasLevels.smooth_state P.spectrum
    (P.contDiffAt_entry _ x) hn j (P.continuous_levels j).continuousAt hs
  have hl (a : α) (y : I → ℝ) (t : ℝ) : P.H (y + t • u a) = P.H y + (t : ℂ) • C a := by
    rw [P.along, hc]
  rw [← hm]
  exact ⟨JetState.of_mixed hl he hv hu (Eventually.of_forall ha), fun _ => rfl⟩

lemma missed (u : α → I → ℝ) (hs : P.SimpleAt x j) {a : α} (ha : P.direction (u a) = 0) :
    mixed u (fun y => P.levels y j) univ x = 0 := by
  obtain ⟨p,hp⟩ := P.jet_at u hs rfl (fun i => rfl)
  have hh := p.affine_hellmann (P.hermitian x) (fun i => P.direction_hermitian (u i))
    (notMem_erase a univ)
  rw [insert_erase (mem_univ _), hp, ha, transition_zero] at hh
  exact Complex.ofReal_eq_zero.mp hh

end SpectralBlock

namespace Occupied

omit [DecidableEq I] in
private lemma scalar_along (r v x : I → ℝ) (t : ℝ) :
    scalar r (x + t • v) = scalar r x + t * scalar r v := by
  simp only [scalar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

omit [DecidableEq I] [Fintype α] in
private lemma scalar_table (r : I → ℝ) (u : α → I → ℝ) (x : I → ℝ) :
    Table u x (fun S y => if S = ∅ then scalar r y else
      if S.card = 1 then ∑ a ∈ S, scalar r (u a) else 0) := by
  intro a S ha
  filter_upwards with y
  by_cases h : S = ∅
  · subst S
    simp only [ite_true, insert_ne_empty, ite_false, scalar_along]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (scalar r (u a))).const_add (scalar r y)
  · simp only [h, ite_false, insert_ne_empty, card_insert_of_notMem
      (before_notMem ha), Nat.succ_inj, card_eq_zero]
    exact hasDerivAt_const _ _

universe u

variable [Fintype τ] {J : τ → Type u} [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
    (P : ∀ a, SpectralBlock I (J a)) (r : τ → I → ℝ)
    {b : ∀ a, J a → ℝ} {x : I → ℝ}

theorem combination_smooth (h : Regular P b x) {n : ℕ∞ω} (hn : n ≠ 0) :
    ContDiffAt ℝ n (combination P r b) x := by
  have hh (a : τ) (i : J a) : ContDiffAt ℝ n (fun y => b a i * (P a).levels y i) x := by
    by_cases hb : b a i = 0
    · simp [hb, contDiffAt_const]
    · exact contDiffAt_const.mul ((P a).smooth_level (h a i hb) hn)
  unfold combination scalar
  exact ContDiffAt.sum (fun a _ => (ContDiffAt.sum (fun i _ => hh a i)).add (by fun_prop))

theorem combination_mixed (h : Regular P b x) (u : α → I → ℝ) (hk : 2 ≤ Fintype.card α) :
    mixed u (combination P r b) univ x =
      ∑ a, ∑ i, b a i * mixed u (fun y => (P a).levels y i) univ x := by
  have hn : (Fintype.card α : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (show Fintype.card α ≠ 0 by omega)
  have ht (a : τ) (i : J a) : Table u x
      (fun S y => b a i * mixed u (fun z => (P a).levels z i) S y) := by
    by_cases hb : b a i = 0
    · simpa only [hb, zero_mul, ite_self] using Table.const u x (0 : ℝ)
    · exact (table_mixed ((P a).smooth_level (h a i hb) hn) u).const_mul _
  have hu (a : τ) := Table.sum univ fun i _ => ht a i
  have hc (a : τ) : Table u x (fun S y =>
      (∑ i, b a i * mixed u (fun z => (P a).levels z i) S y) +
        if S = ∅ then scalar (r a) y else
          if S.card = 1 then ∑ l ∈ S, scalar (r a) (u l) else 0) := by
    intro i S hi
    filter_upwards [hu a i S hi, scalar_table (r a) u x i S hi] with y h1 h2
    exact h1.add h2
  have hsum := Table.sum univ fun a _ => hc a
  have hh := (table_mixed (combination_smooth P r h hn) u).congr hsum
    (by filter_upwards with y; simp [combination]) univ
  have hne : (univ : Finset α) ≠ ∅ := nonempty_iff_ne_empty.mp
    (card_pos.mp (by rw [card_univ]; omega))
  simpa only [hne, ite_false, card_univ, show Fintype.card α ≠ 1 by omega, add_zero] using
    hh.eq_of_nhds

theorem isolated (h : Regular P b x) (u : α → I → ℝ) (hk : 2 ≤ Fintype.card α)
    (a : τ) (ho : ∀ j, j ≠ a → ∃ l, (P j).direction (u l) = 0) :
    mixed u (combination P r b) univ x =
      ∑ i, b a i * mixed u (fun y => (P a).levels y i) univ x := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [combination_mixed P r h u hk, sum_eq_single_of_mem a (mem_univ _)]
  intro j _ hj
  obtain ⟨l, hl⟩ := ho j hj
  refine sum_eq_zero fun i _ => ?_
  by_cases hb : b j i = 0
  · rw [hb, zero_mul]
  · rw [(P j).missed u (h j i hb) hl, mul_zero]

end Occupied

end Mbl.Probability
