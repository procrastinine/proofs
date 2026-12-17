import Kpz.Yangian.TorusHighest
import Kpz.ThermalRegister.RootMetric
import Kpz.Yangian.TorusScale
import Kpz.Yangian.HighestRoot
import Kpz.ThermalCurrent.VertexHighestLine

/-!
# A normalized simple-root datum from on-site matrices

The only choice of scale is the conventional squared length two
of a longest root. After this change of metric every nontrivial
irreducible site has a normalized positive-root frame, a connected
basis of simple roots, and integral Cartan pairings.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}
namespace Chamber
variable {D : C.Chamber} {i j : D.Positive}
namespace Seeds

variable {B : Seeds D} {θ : D.Positive} {t : ℝ}

open Kpz.ThermalCurrent

lemma normalization (θ : D.Positive) :
    ∃ t : ℝ, 0 < t ∧ t^2 * (θ.val ⬝ᵥ θ.val) = 2 := by
  have hp := square_pos (D.nonzero θ)
  exact ⟨Real.sqrt (2 / (θ.val ⬝ᵥ θ.val)),Real.sqrt_pos.mpr (div_pos (by norm_num) hp),
    by rw [Real.sq_sqrt (div_nonneg (by norm_num) hp.le),div_mul_cancel₀ _ hp.ne']⟩

variable (h : B.Compatible) (H : B.Highest θ) (ht : 0 < t)
    (he : t^2 * (θ.val ⬝ᵥ θ.val) = 2)

lemma distinct : Function.Injective (Rescale.basis h.basis ht.ne').rootWeight := by
  intro i j hij
  rw [Rescale.weight,Rescale.weight] at hij
  exact Subtype.ext (smul_right_injective _ ht.ne' hij)

lemma faithful (i : D.Positive) : (Rescale.basis h.basis ht.ne').E i ≠ 0 :=
  smul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') ((B.unit i).ne_zero D.cpos.ne')

include H he in
lemma frame : ∃ ρ, RootFrame (Rescale.basis h.basis ht.ne') ρ := by
  let R := Rescale.basis h.basis ht.ne'
  refine ⟨(2:ℝ)⁻¹ • (∑ j, R.rootWeight j),faithful h ht,distinct h ht,⟨D.u,fun i => ?_⟩,
    fun i => ?_,?_⟩
  · rw [Rescale.value]
    exact mul_pos ht i.prop.2
  · change R.values (R.rootWeight i) i ≤ 2
    unfold R
    rw [Rescale.metric]
    exact (mul_le_mul_of_nonneg_left (H.longest i) (sq_nonneg t)).trans_eq he
  rw [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

include H he in
lemma grading : (Rescale.basis h.basis ht.ne').Grading θ
    ((Rescale.basis h.basis ht.ne').values ((Rescale.basis h.basis ht.ne').rootWeight θ)) where
  add := RootBasis.values_add _ _
  two := by rw [Rescale.metric]; exact he
  other i hi := by
    rw [Rescale.metric]
    change t^2 * (θ.val ⬝ᵥ i.val) = 0 ∨ t^2 * (θ.val ⬝ᵥ i.val) = 1
    rcases H.grade i hi with hs|hs
    · exact Or.inl (by rw [hs,mul_zero])
    exact Or.inr (by rw [hs,← mul_div_assoc,he]; norm_num)

def datum (h : B.Compatible) (H : B.Highest θ) (ht : 0 < t)
    (he : t^2 * (θ.val ⬝ᵥ θ.val) = 2) :
    SimpleRoots (Rescale.basis h.basis ht.ne') D.Node where
  α := Subtype.val
  θ := θ
  m a i := coeff i a
  self := coeff_self
  other := coeff_other
  sum i j k hn a := by
    change t * B.coefficient i j k ≠ 0 at hn
    exact congrFun (coeff_add (B.additive i j k (right_ne_zero_of_mul hn))) a
  coordinates j := by
    simp only [Rescale.weight]
    change t • j.val = ∑ a : D.Node, (coeff j a:ℝ) • t • root a
    rw [← coeff_eq j,combine,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  highest := H.full_support
  grading := grading h H ht he
  obtuse i j hij := by
    rw [Rescale.metric]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t)
      (i.prop.obtuse j.prop (fun e => hij (Subtype.ext e)))
  connected s hs ht' := by
    obtain ⟨a,ha,b,hb,hab⟩ := H.connected s hs ht'
    refine ⟨a,ha,b,hb,?_⟩
    rw [Rescale.metric]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht.ne') hab
  faithful := faithful h ht
  distinct := distinct h ht

lemma integral (i j : D.Positive) :
    ∃ z : ℤ, 2 * ((Rescale.basis h.basis ht.ne').rootWeight i ⬝ᵥ
      (Rescale.basis h.basis ht.ne').rootWeight j) = z *
        ((Rescale.basis h.basis ht.ne').rootWeight i ⬝ᵥ (Rescale.basis h.basis ht.ne').rootWeight i) := by
  obtain ⟨z,hz⟩ := cartan_integer (B.unit i) (B.unit j).toEigen D.cpos
    (D.nonzero i) ((B.unit j).ne_zero D.cpos.ne')
  refine ⟨z,?_⟩
  simp only [Rescale.weight,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  change 2 * (t * (t * (i.val ⬝ᵥ j.val))) = z * (t * (t * (i.val ⬝ᵥ i.val)))
  linear_combination t^2 * hz

lemma full_rank : Kpz.ThermalRegister.Casimir.FullRank
    (Rescale.basis h.basis ht.ne').rootWeight := by
  intro u hu
  have hz (i : D.Positive) : u ⬝ᵥ i.val = 0 := by
    have hf := hu i
    rw [Rescale.weight,dotProduct_smul,smul_eq_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_left ht.ne'
  have hp (i : D.Positive) : adM (C.direction u) (B.E i) = 0 := by
    rw [(B.unit i).toEigen.value,hz,Complex.ofReal_zero,zero_smul]
  have hn (i : D.Positive) : adM (C.direction u) (B.E i)ᴴ = 0 := by
    rw [(B.unit i).toEigen.adj.value,dotProduct_neg,hz,neg_zero,Complex.ofReal_zero,zero_smul]
  have hc (a : Fin r) : adM (C.direction u) (C.H a) = 0 := by
    rw [ad_skew,(eigen_zero_iff.mp (C.direction_zero u)).2,neg_zero]
  obtain ⟨z,hz⟩ := V.irred (C.direction u) (fun b => by
    apply sub_eq_zero.mp
    rw [← ad_apply,← inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr D.cpos.ne')
      (adM (C.direction u) (V.T b)), ← map_smul,B.reconstruction (spin_mem V b)]
    simp only [projection,map_add,map_sum,map_smul,hc,hp,hn,smul_zero,
      Finset.sum_const_zero,add_zero])
  funext i
  have hs := C.direction_trace u i
  rw [hz,mul_smul_comm,mul_one,ntr_smul,Torus.H,V.ntr_act,mul_zero] at hs
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_right
    (Complex.ofReal_ne_zero.mpr D.cpos.ne'))

end Seeds
end Chamber
end Torus

open Kpz.ThermalCurrent

theorem simple_roots [NeZero N] (V : Rep G (Fin d)) (hV : 0 < V.cT) :
    ∃ (t : ℝ) (ht : 0 < t) (r : ℕ) (J K : Type) (_ : Fintype J) (_ : Fintype K)
      (R : RootBasis (Rescale.representation V ht.ne') (Fin r) J) (ρ : Fin r → ℝ)
      (D : SimpleRoots R K),
      RootFrame R ρ ∧ Kpz.ThermalRegister.Casimir.FullRank R.rootWeight ∧
        (∀ i j, D.m i j ≤ D.m i D.θ) ∧ ∀ i j, ∃ z : ℤ,
        2 * (R.rootWeight i ⬝ᵥ R.rootWeight j) = z * (R.rootWeight i ⬝ᵥ R.rootWeight i) := by
  obtain ⟨r,⟨C⟩⟩ := torus V
  obtain ⟨D⟩ := C.chamber hV
  obtain ⟨B,h⟩ := Torus.Chamber.Seeds.compatible D
  obtain ⟨θ,H⟩ := B.highest
  obtain ⟨t,ht,he⟩ := Torus.Chamber.Seeds.normalization θ
  obtain ⟨ρ,hρ⟩ := Torus.Chamber.Seeds.frame h H ht he
  exact ⟨t,ht,r,D.Positive,D.Node,inferInstance,inferInstance,_,ρ,
    Torus.Chamber.Seeds.datum h H ht he,hρ,Torus.Chamber.Seeds.full_rank h ht,
    (fun i j => H.dominates j i),Torus.Chamber.Seeds.integral h ht⟩

end Kpz.Yangian.RootConstruction

