import Kpz.ThermalRegister.LeviRoot
import Kpz.Yangian.HighestDominance
import Kpz.Yangian.RootStrings

/-!
# An obstruction to a transition between highest sectors

Suppose the weight difference on an edge is a positive root. If the
root operator is a commutator of two positive operators, the target
highest vector pairs nontrivially with both of their roots. Otherwise
the corresponding lowering operator would kill the target vector,
whereas covariance puts it in the range of the raising operator.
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

lemma lower_joint_zero (H : RootFrame R ρ) {ν : I → ℝ}
    (he : ∀ l, joint (R.E l) (R.E l) * X = 0)
    (hw : ∀ l, joint (R.H l) (R.H l) * X = (ν l : ℂ) • X)
    (h₀ : R.rootWeight a ⬝ᵥ ν = 0) : (total (R.E a))ᴴ * X = 0 := by
  have : Nonempty J := ⟨a⟩
  have hf : (total (R.E a))ᴴ = total (R.F a) := by
    simp only [total_apply,RootBrackets.F,conjTranspose_add,conjTranspose_kronecker,
      conjTranspose_one]
  have ht : total (R.E a) * (total (R.F a) * X) = 0 := by
    have h := RootBasis.total_weight (R:=R) (μ:=ν) (X:=X) hw (R.rootWeight a)
    change ∀ l, total (R.E l) * X = 0 at he
    rw [← H.coroot,← ad_total,ad_apply,sub_mul,mul_assoc,mul_assoc,he,mul_zero,
      sub_zero,h₀,Complex.ofReal_zero,zero_smul] at h
    exact h
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,hf,ht,mul_zero]

lemma root_commutator (H : RootFrame R ρ) (hc : R.N a b k ≠ 0) :
    adM (R.E a) (R.E b) = (R.N a b k:ℂ) • R.E k := by
  rw [R.raise]
  exact sum_eq_single k (fun l _ hl => by
    have hz : R.N a b l = 0 := by
      by_contra hn
      exact hl (H.distinct ((RootBasis.weight_add hn).trans (RootBasis.weight_add hc).symm))
    rw [hz,Complex.ofReal_zero,zero_smul]) (fun hn => (hn (mem_univ _)).elim)

theorem edge_pairing (H : RootFrame R ρ) (D : Q.HighestSectors R R.H R.E wt)
    (e : Q.graph.Adj j i) (hk : wt j - wt i = R.rootWeight k)
    (hc : R.N a b k ≠ 0) : R.rootWeight a ⬝ᵥ wt j ≠ 0 := by
  intro h₀
  have : Nonempty J := ⟨a⟩
  obtain ⟨u,hu⟩ := H.chamber
  obtain ⟨X,Y,_,he,hy,hw,hn,hg⟩ := D.signal_highest H.positive.ne' hu e
  have h := lower_joint_zero H hg (D.weight j _ (Q.target j X Y) hg) h₀
  rw [hk] at hw
  obtain ⟨z,rfl⟩ := Kpz.ThermalRegister.Casimir.root_line H hy k hw
  rw [map_smul] at hn h
  rw [mul_smul_comm] at h
  obtain ⟨hz,hn'⟩ := smul_ne_zero_iff.mp hn
  have hh := (smul_eq_zero.mp h).resolve_left hz
  have hm : total (R.E a) * Q.signal j X (R.E b) =
      (R.N a b k:ℂ) • Q.signal j X (R.E k) := by
    change joint (R.E a) (R.E a) * _ = _
    rw [Q.signal_action j X (R.E b) (D.positive a),he,root_commutator H hc,
      map_smul,Q.signal_apply j 0,mul_zero,add_zero]
  have hz' := congrArg (fun W => (Q.signal j X (R.E k))ᴴ * W) hm
  have hz₀ := congrArg Matrix.conjTranspose hh
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at hz₀
  rw [← mul_assoc,hz₀,zero_mul,mul_smul_comm] at hz'
  exact hn' (Matrix.conjTranspose_mul_self_eq_zero.mp
    ((smul_eq_zero.mp hz'.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc)))

end Reduction
end Kpz.ThermalCurrent
