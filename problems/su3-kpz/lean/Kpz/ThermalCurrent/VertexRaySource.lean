import Kpz.ThermalCurrent.VertexRayEdge

/-!
# The complementary obstruction at the source

If the difference of highest weights along an oriented edge is the
positive root β, every root α with nonzero bracket against β must
pair nontrivially with the source weight. Indeed the raising direction
α+β gives no signal on the source. Applying the lowering operator
for α would also kill the signal in direction β.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

variable {Q : PairSpectrum V V F} {wt : F → I → ℝ} {ρ : I → ℝ}
    {i j : F} {a b k : J} {X Z : Two d}

lemma mixed_commutator (H : RootFrame R ρ) (hc : R.N a b k ≠ 0) :
    adM (R.F a) (R.E k) = (R.N a b k:ℂ) • R.E b := by
  obtain ⟨u,hu⟩ := H.chamber
  have hh : R.values u k = R.values u a + R.values u b := by
    change u ⬝ᵥ R.rootWeight k = u ⬝ᵥ R.rootWeight a + u ⬝ᵥ R.rootWeight b
    rw [RootBasis.weight_add hc,dotProduct_add]
  have h₁ (p : J) : R.N k p a = 0 := by
    by_contra hn
    have ht : R.values u a = R.values u k + R.values u p := by
      change u ⬝ᵥ R.rootWeight a = u ⬝ᵥ R.rootWeight k + u ⬝ᵥ R.rootWeight p
      rw [RootBasis.weight_add hn,dotProduct_add]
    linarith [hu p,hu b]
  have h₂ (p : J) (h : p ≠ b) : R.N a p k = 0 := by
    by_contra hn
    exact h (H.distinct (add_left_cancel ((RootBasis.weight_add hn).symm.trans
      (RootBasis.weight_add hc))))
  have hne : a ≠ k := by rintro rfl; linarith [hu b]
  simp only [RootBrackets.F,R.mixed a k hne,h₁,Complex.ofReal_zero,zero_smul,add_zero]
  exact sum_eq_single b (fun l _ hl => by rw [h₂ l hl,Complex.ofReal_zero,zero_smul])
    (fun hn => (hn (mem_univ _)).elim)

theorem source_pairing (H : RootFrame R ρ) (D : Q.HighestSectors R R.H R.E wt)
    (e : Q.graph.Adj j i) (hb : wt j - wt i = R.rootWeight b)
    (hc : R.N a b k ≠ 0) : R.rootWeight a ⬝ᵥ wt i ≠ 0 := by
  intro h₀
  have : Nonempty J := ⟨a⟩
  obtain ⟨u,hu⟩ := H.chamber
  obtain ⟨X,Y,hX,he,hy,hw,hn,hg⟩ := D.signal_highest H.positive.ne' hu e
  have h := lower_joint_zero H he (D.weight i X hX he) h₀
  rw [hb] at hw
  obtain ⟨z,rfl⟩ := Kpz.ThermalRegister.Casimir.root_line H hy b hw
  rw [map_smul] at hn
  obtain ⟨hz,hb'⟩ := smul_ne_zero_iff.mp hn
  have hk : Q.signal j X (R.E k) = 0 := by
    have hh := hg a
    rw [map_smul,mul_smul_comm,Q.signal_action j X (R.E b) (D.positive a),
      root_commutator H hc,he,Q.signal_apply j 0,mul_zero,add_zero,map_smul] at hh
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hz)).resolve_left
      (Complex.ofReal_ne_zero.mpr hc)
  have hf : joint (R.F a) (R.F a) * X = 0 := by
    simpa only [joint,total_apply,RootBrackets.F,conjTranspose_add,
      conjTranspose_kronecker,conjTranspose_one] using h
  obtain ⟨t,ht⟩ := R.F_mem a
  have hm := Q.signal_action j X (R.E k) (L:=R.F a) (M:=R.F a) ⟨t,ht,ht⟩
  rw [hk,mul_zero,hf,Q.signal_apply j 0,mul_zero,add_zero,
    mixed_commutator H hc,map_smul] at hm
  exact hb' ((smul_eq_zero.mp hm.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc))

end Reduction
end Kpz.ThermalCurrent
