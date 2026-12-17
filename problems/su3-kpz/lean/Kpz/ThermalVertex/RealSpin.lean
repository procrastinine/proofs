import Kpz.Yangian.RealForm
import Kpz.Yangian.Rigidity
import Kpz.ThermalRegister.Twisted

/-!
# The bond inherits the reality of the spin

A conjugation fixing each matrix in a root basis need not fix
each Hermitian generator. One real direction is enough. The
coupling is fixed in root coordinates and uniqueness of the
solution to the local test then fixes the entire bond.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Rows Kpz.Yangian
open Kpz.ThermalRegister
open scoped Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {A : Rep G (Fin n)}
    {I J : Type*} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {B : RootBasis A I J} {W : One d} {U : One n}

/-- Reality in a root basis, including the Cartan coordinates. -/
structure RealSpin (R : RootBasis V I J) (W : One d) : Prop where
  unitary : W * Wᴴ = 1
  cartan : ∀ a, twist W (R.H a) = R.H a
  root : ∀ i, twist W (R.E i) = R.E i

namespace RealSpin

theorem exists_of_highest {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}
    (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0) :
    ∃ W, RealSpin R W := by
  obtain ⟨W,hw,hc,he⟩ := hx.real_form hV
  exact ⟨W,hw,hc,he⟩

lemma lower (h : RealSpin R W) (i : J) : twist W (R.F i) = R.F i := by
  rw [RootBrackets.F,twist_star,h.root]

lemma coupling_fixed (h : RealSpin R W) :
    twist (W ⊗ₖ W) (coupling V) = coupling V := by
  rw [R.dual_basis]
  simp only [map_add, map_sum, twist_kron, h.cartan, h.root, twist_star]

theorem direction (h : RealSpin R W) (hV : V.cT ≠ 0) (j : J) (hj : R.E j ≠ 0) :
    ∃ y, y ≠ 0 ∧ twist W (V.act y) = V.act y := by
  obtain ⟨a, ha⟩ := R.nonzero j
  have hn : R.H a ≠ 0 := by
    intro hh
    have hc := R.eig a j
    rw [hh, ad_apply, zero_mul, mul_zero, sub_self, eq_comm, smul_eq_zero] at hc
    exact hc.elim (fun he => ha (by exact_mod_cast he)) hj
  obtain ⟨z,hz⟩ := R.cartan a
  have hm : (V.lc z)ᴴ = V.lc z := by rw [hz, R.herm]
  have he := hz.symm.trans (V.lc_eq_act_of_herm hV hm)
  refine ⟨_, ?_, by rw [← he, h.cartan]⟩
  intro hw
  rw [hw, V.act_zero] at he
  exact hn he

lemma preserves (h : RealSpin R W) (hV : V.cT ≠ 0) {k : Two d} (hi : Invariant V k) :
    Invariant V (twist (W ⊗ₖ W) k) := by
  let L := adM (twist (W ⊗ₖ W) k) ∘ₗ (total (d:=d))
  have hp (M : One d) (hm : M ∈ lieImage V) (he : twist W M = M) : L M = 0 := by
    have hh : adM k (total M) = 0 := by
      obtain ⟨v,rfl⟩ := hm
      have h₀ (b : Fin N) : adM k (total (V.T b)) = 0 := ad_eq_zero (hi b)
      simp only [V.lc_apply, map_sum, map_smul, h₀, smul_zero, Finset.sum_const_zero]
    have hc := congrArg (twist (W ⊗ₖ W)) hh
    simp only [ad_apply, total_apply, map_sub, map_add, map_zero,
      twist_mul (unitary_prod h.unitary h.unitary), twist_kron, twist_one h.unitary, he] at hc
    dsimp only [L, LinearMap.comp_apply]
    rw [total_apply, map_add]
    exact hc
  intro a
  have hn : (V.cT:ℂ) ≠ 0 := by exact_mod_cast hV
  have hl : L (V.T a) = 0 := by
    apply (smul_eq_zero.mp (show (V.cT:ℂ) • L (V.T a) = 0 from ?_)).resolve_left hn
    rw [← map_smul,R.spin_expansion]
    simp only [map_add, map_sum, map_smul, fun b => hp _ (R.cartan b) (h.cartan b),
      fun i => hp _ (R.root i) (h.root i), fun i => hp _ (R.F_mem i) (h.lower i),
      smul_zero, add_zero, Finset.sum_const_zero]
  exact sub_eq_zero.mp hl

lemma bond [NeZero d] (h : RealSpin R W) (hV : V.cT ≠ 0)
    {k : Two d} (hi : Invariant V k) (hk : kᴴ = k) {y : Fin N → ℝ} (hy : y ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) (ht : Test V k σ (V.act y))
    {w : Fin N → ℝ} (hw : w ≠ 0) (hq : twist W (V.act w) = V.act w) :
    twist (W ⊗ₖ W) k = k := by
  have hu := unitary_prod h.unitary h.unitary
  have hf : Test V (twist (W ⊗ₖ W) k) σ (V.act w) := by
    have hc := ht.all hi hy w
    have hd := congrArg (twist (W ⊗ₖ W)) hc
    simp only [ad_apply, map_sub, twist_mul hu, h.coupling_fixed, twist_kron, hq,
      twist_one h.unitary, twist_smul, Complex.star_def, Complex.conj_ofReal] at hd
    simp only [Test, ad_apply, map_sub]
    exact hd
  obtain ⟨z,hz⟩ := hf.unique (h.preserves hV hi) hi hw hy hσ ht
  have hc := congrArg trace hz
  rw [trace_sub, trace_smul, smul_eq_mul, twist_apply, trace_mul_comm,
    ← mul_assoc, mul_eq_one_comm.mp hu, one_mul, trace_cj, ← trace_conjTranspose, hk,
    sub_self, trace_one] at hc
  rw [(mul_eq_zero.mp hc.symm).resolve_right (by exact_mod_cast Fintype.card_pos.ne'),
    zero_smul] at hz
  exact sub_eq_zero.mp hz

end RealSpin

end Kpz.ThermalVertex
