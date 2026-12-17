import Kpz.ThermalCurrent.VertexPowerFrame
import Kpz.Yangian.HighestSlice
import Kpz.Yangian.RootStrings

/-!
# A projection intrinsic to a single highest-weight representation

For two positive roots adding to the highest root, consider the
symmetrized product of their raising operators. If the two Cartan
eigenvalues coincide at the highest vector, this projection kills
the single highest-root lowering. It therefore has the same value
on the two orders of any lowering pair with the same sum.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.ThermalCurrent
namespace Kpz.Yangian.RootBasis.LongSplit

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {ρ ν w : I → ℝ}
    {θ a b j k : J} {v : One d}
    {x : Matrix (Fin d) Unit ℂ}

def projection (R : RootBasis V I J) (a b : J) : One d :=
  R.E b * R.E a + R.E a * R.E b

lemma exchange (R : RootBasis V I J) (a b : J) :
    projection R b a = projection R a b := add_comm _ _

lemma reversed (ha : R.N a b θ ≠ 0) : R.N b a θ ≠ 0 := by
  rw [R.anti b a]
  exact neg_ne_zero.mpr ha

lemma unique (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0) (hj : R.N a j θ ≠ 0) :
    j = b :=
  fr.distinct (add_left_cancel ((weight_add hj).symm.trans (weight_add ha)))

lemma single (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0) (X : J → One d) :
    ∑ i, (R.N a i θ:ℂ) • X i = (R.N a b θ:ℂ) • X b := by
  classical
  refine Finset.sum_eq_single b (fun i _ hi => ?_) (by simp)
  have hz : R.N a i θ = 0 := by_contra fun h => hi (unique fr ha h)
  rw [hz,Complex.ofReal_zero,zero_smul]

lemma raised (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0) :
    adM (R.E a) (R.E b) = (R.N a b θ:ℂ) • R.E θ := by
  classical
  rw [R.raise]
  refine Finset.sum_eq_single θ (fun i _ hi => ?_) (by simp)
  have hz : R.N a b i = 0 := by
    by_contra h
    exact hi (fr.distinct ((weight_add h).trans (weight_add ha).symm))
  rw [hz,Complex.ofReal_zero,zero_smul]

lemma lowered (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0) :
    adM (R.F a) (R.F b) = -(R.N a b θ:ℂ) • R.F θ := by
  have h := congrArg Matrix.conjTranspose (raised fr ha)
  rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal] at h
  rw [neg_smul,RootBrackets.F,RootBrackets.F,RootBrackets.F,←h,neg_sub,ad_apply]

lemma peak (fr : RootFrame R ρ) (hg : R.Grading θ (R.values w))
    (ha : R.N a b θ ≠ 0) :
    adM (R.F a) (R.E θ) = (R.N a b θ:ℂ) • R.E b := by
  have hn : a ≠ θ := by rintro rfl; exact ha (hg.high b _)
  rw [RootBrackets.F,R.mixed a θ hn]
  simp only [hg.high,Complex.ofReal_zero,zero_smul,add_zero]
  exact single fr ha _

lemma reorder (A B X : One d) :
    A * (B * X) = adM A B * X + B * (A * X) := by
  rw [ad_apply,sub_mul,mul_assoc,mul_assoc,sub_add_cancel]

lemma coroot (fr : RootFrame R ρ) (hx : R.HighestColumn ν x) (i : J) :
    adM (R.E i) (R.F i) * (x*xᴴ) = (R.values ν i:ℂ) • (x*xᴴ) := by
  have : Nonempty J := ⟨i⟩
  rw [fr.coroot,← Matrix.mul_assoc]
  change R.linearH (R.rootWeight i) * x * xᴴ = ((ν ⬝ᵥ R.rootWeight i : ℝ):ℂ) • (x*xᴴ)
  rw [dotProduct_comm ν]
  simp only [linearH, Matrix.sum_mul,Matrix.smul_mul,hx.cartan,smul_smul,dotProduct,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]

lemma diagonal (fr : RootFrame R ρ) (hx : R.HighestColumn ν x) (i : J) :
    R.E i * (R.F i * (x*xᴴ)) = (R.values ν i:ℂ) • (x*xᴴ) := by
  rw [reorder,coroot fr hx,hx.outer.annihilated,mul_zero,add_zero]

lemma off (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0) (hv : R.Highest v) :
    R.E a * (R.F θ * v) = -(R.N a b θ:ℂ) • (R.F b * v) := by
  have hn : a ≠ θ := by rintro rfl; exact ha (R.no_self _ _)
  rw [hv.offDiagonal hn, single fr ha (fun i => R.F i * v),neg_smul]

lemma kills (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0)
    (hx : R.HighestColumn ν x) (hl : R.values ν a = R.values ν b) :
    projection R a b * (R.F θ * (x*xᴴ)) = 0 := by
  rw [projection,add_mul,mul_assoc,mul_assoc,off fr ha hx.outer,
    off fr (reversed ha) hx.outer,mul_smul_comm,mul_smul_comm,diagonal fr hx,diagonal fr hx,
    hl,R.anti b a,Complex.ofReal_neg,neg_neg,neg_smul,neg_add_cancel]

lemma swap (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0)
    (hx : R.HighestColumn ν x) (hl : R.values ν a = R.values ν b)
    (hj : R.N j k θ ≠ 0) :
    projection R a b * (R.F j * (R.F k * (x*xᴴ))) =
    projection R a b * (R.F k * (R.F j * (x*xᴴ))) := by
  rw [reorder (R.F j),lowered fr hj,smul_mul_assoc,mul_add,mul_smul_comm,kills fr ha hx hl,
    smul_zero,zero_add]

end Kpz.Yangian.RootBasis.LongSplit

