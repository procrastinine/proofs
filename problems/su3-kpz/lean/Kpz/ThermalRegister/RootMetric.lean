import Kpz.ThermalRegister.RootGrading

/-!
# Normalization of the Cartan coordinates

The commutator of opposite roots is their coroot, normalized by
the spin trace form. Pairing with a Cartan element determines its
coordinates on every root and hence on their span.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

/-- No direction in the Cartan coordinate space is invisible to all roots. -/
def FullRank (w : J → L → ℝ) : Prop :=
  ∀ u : L → ℝ, (∀ j, u ⬝ᵥ w j = 0) → u = 0

variable [Nonempty J]

lemma ef_norm (D : RootFrame R ρ) (j : J) :
    eVec R j ⬝ᵥ fVec R j = 1 := by
  obtain ⟨u,hu⟩ := D.chamber
  have he := PowerWords.trace_root D.faithful D.distinct hu j
  rw [ntr_mul_comm,coords_pair' D.positive.ne' _ (show R.F j ∈ lieImage V from
    lieImage_star (R.root j))] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.positive.ne')
  rw [mul_one]
  exact he

lemma cartan_root (D : RootFrame R ρ) (u : L → ℝ) (j : J) :
    ntr (R.linearH u * R.linearH (R.rootWeight j)) =
      ((u ⬝ᵥ R.rootWeight j:ℝ):ℂ) * V.cT := by
  obtain ⟨v,hv⟩ := D.chamber
  rw [← D.coroot,← ntr_ad_swap,R.linearH_eig,smul_mul_assoc,ntr_smul,ntr_mul_comm,
    PowerWords.trace_root D.faithful D.distinct hv]
  rfl

lemma full_rank_complex {w : J → L → ℝ} (hw : FullRank w) {v : L → ℂ}
    (hv : ∀ j, ∑ a, v a * (w j a:ℂ) = 0) (a : L) : v a = 0 := by
  have hr : (fun b => (v b).re) = 0 := hw _ (fun j => by
    simpa only [dotProduct,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] using congrArg Complex.re (hv j))
  have hi : (fun b => (v b).im) = 0 := hw _ (fun j => by
    simpa only [dotProduct,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,Complex.zero_im] using congrArg Complex.im (hv j))
  exact Complex.ext (congrFun hr a) (congrFun hi a)

lemma cartan_coordinate (D : RootFrame R ρ) (hw : FullRank R.rootWeight)
    (u : L → ℝ) (a : L) :
    ntr (R.linearH u * R.H a) = (u a : ℂ) * V.cT := by
  apply sub_eq_zero.mp
  refine full_rank_complex (v := fun b => ntr (R.linearH u * R.H b) - (u b:ℂ)*V.cT)
    hw (fun j => ?_) a
  have he := cartan_root D u j
  conv_lhs at he => arg 1; rhs; rw [RootBasis.linearH]
  simp only [Finset.mul_sum,mul_smul_comm,ntr_sum,ntr_smul,dotProduct,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul] at he
  simp only [sub_mul,sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Eq.trans (sum_congr rfl fun _ _ => mul_comm _ _) (he.trans ?_)
  exact sum_congr rfl fun _ _ => by ring

theorem direction_pair (D : RootFrame R ρ) (hw : FullRank R.rootWeight)
    {u v : L → ℝ} {x y : Fin N → ℝ} (hx : V.act x = R.linearH u)
    (hy : V.act y = R.linearH v) : x ⬝ᵥ y = u ⬝ᵥ v := by
  have ht : ntr (R.linearH u * R.linearH v) = (V.cT:ℂ)*((u ⬝ᵥ v:ℝ):ℂ) := by
    conv_lhs => arg 1; rhs; rw [RootBasis.linearH]
    simp only [Finset.mul_sum,mul_smul_comm,ntr_sum,ntr_smul,cartan_coordinate D hw,
      dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [coords_pair' D.positive.ne' _ (linearH_mem R v),coords_linearH D.positive.ne' hx,
    coords_linearH D.positive.ne' hy] at ht
  apply Complex.ofReal_injective
  simpa only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul] using
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.positive.ne') ht

end Kpz.ThermalRegister.Casimir
