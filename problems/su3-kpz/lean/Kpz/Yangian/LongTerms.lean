import Kpz.Yangian.LongSplit

/-!
# Signs of individual root splittings

When the crossed commutators vanish, the two orders of raising
produce one scalar term and two copies of a product of opposite
root operators. Away from the diagonal we can order the factors
to kill the product on the highest vector. On the diagonal both
operators are Cartan elements.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.ThermalCurrent
open scoped ComplexOrder
namespace Kpz.Yangian.RootBasis.LongSplit

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {ρ ν w : I → ℝ}
    {θ a b j k : J} {v : One d}
    {x : Matrix (Fin d) Unit ℂ}

lemma double (fr : RootFrame R ρ) (hg : R.Grading θ (R.values w))
    (ha : R.N a b θ ≠ 0) (hj : R.N j k θ ≠ 0)
    (hbj : adM (R.E b) (R.F j) = 0) :
    adM (R.E b) (adM (R.E a) (R.F j)) =
      ((R.N a b θ:ℂ) * R.N j k θ) • R.E k := by
  rw [ad_derivation,hbj,map_zero,add_zero,raised fr (reversed ha),ad_smul_left,
    ad_skew (R.E θ),peak fr hg hj,R.anti b a,Complex.ofReal_neg,neg_smul,smul_neg,
    neg_neg,smul_smul]

lemma project (fr : RootFrame R ρ) (hg : R.Grading θ (R.values w))
    (ha : R.N a b θ ≠ 0) (hj : R.N j k θ ≠ 0)
    (hbj : adM (R.E b) (R.F j) = 0) (hak : adM (R.E a) (R.F k) = 0)
    (hx : R.HighestColumn ν x) :
    projection R a b * (R.F j * (R.F k * (x*xᴴ))) =
      ((R.N a b θ:ℂ) * R.N j k θ * R.values ν k) • (x*xᴴ) +
        (2:ℂ) • (adM (R.E a) (R.F j) * (adM (R.E b) (R.F k) * (x*xᴴ))) := by
  let X := x*xᴴ
  have hE : R.E a * (R.F k * X) = 0 := by
    rw [reorder,hak,zero_mul,hx.outer.annihilated,mul_zero,zero_add]
  have hB : R.E a * (R.E b * (R.F k * X)) = 0 := by
    rw [reorder,raised fr ha,smul_mul_assoc,hE,mul_zero,add_zero]
    have hn : k ≠ θ := fun e => by
      have ht := (hg.split hj).2
      rw [e,hg.two] at ht
      norm_num at ht
    rw [hx.outer.below hg hn,smul_zero]
  have ht : R.E b * (R.F k * X) = adM (R.E b) (R.F k) * X := by
    rw [reorder,hx.outer.annihilated,mul_zero,add_zero]
  rw [projection,add_mul,mul_assoc,mul_assoc,reorder (R.E a) (R.F j),hE,mul_zero,add_zero,
    reorder (R.E b) (adM _ _),double fr hg ha hj hbj,smul_mul_assoc,diagonal fr hx,smul_smul,
    reorder (R.E b) (R.F j),hbj,zero_mul,zero_add,reorder (R.E a) (R.F j),hB,mul_zero,add_zero,
    ht,two_smul,add_assoc]

lemma rise (hv : R.Highest v) (h : a ≠ j)
    (he : adM (R.E a) (R.F j) * v ≠ 0) : ∃ i, R.N a i j ≠ 0 := by
  by_contra! hg
  apply he
  rw [ad_apply,sub_mul,mul_assoc,mul_assoc,hv.annihilated,mul_zero,sub_zero,
    hv.offDiagonal h]
  simp only [hg,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,neg_zero]

lemma opposite (fr : RootFrame R ρ) (ha : R.N a b θ ≠ 0) (hj : R.N j k θ ≠ 0)
    (hv : R.Highest v) (hn : a ≠ j) :
    adM (R.E a) (R.F j) * v = 0 ∨ adM (R.E b) (R.F k) * v = 0 := by
  have hm : b ≠ k := fun e => by
    subst k
    exact hn (unique fr (reversed hj) (reversed ha))
  by_contra! h
  obtain ⟨r,hr⟩ := rise hv hn h.1
  obtain ⟨s,hs⟩ := rise hv hm h.2
  obtain ⟨u,hu⟩ := fr.chamber
  have hu' := R.values_add u
  linarith [hu' _ _ _ hr,hu' _ _ _ hs,hu' _ _ _ ha,hu' _ _ _ hj,hu r,hu s]

lemma nonnegative (fr : RootFrame R ρ) (hx : R.HighestColumn ν x) (i : J) :
    0 ≤ R.values ν i := by
  have hx' : x*xᴴ ≠ 0 := mt Matrix.self_mul_conjTranspose_eq_zero.mp hx.nonzero
  have hp := re_ntr_conjTranspose_mul_self_nonneg (R.F i * (x*xᴴ))
  rw [conjTranspose_mul,show (R.F i)ᴴ = R.E i from conjTranspose_conjTranspose _,
    mul_assoc,diagonal fr hx,mul_smul_comm,ntr_smul,Complex.re_ofReal_mul] at hp
  exact nonneg_of_mul_nonneg_left hp (re_ntr_conjTranspose_mul_self_pos _ hx')

lemma away (fr : RootFrame R ρ) (hg : R.Grading θ (R.values w))
    (ha : R.N a b θ ≠ 0) (hj : R.N j k θ ≠ 0)
    (hbj : adM (R.E b) (R.F j) = 0) (hak : adM (R.E a) (R.F k) = 0)
    (hx : R.HighestColumn ν x) (hl : R.values ν a = R.values ν b) (hn : a ≠ j) :
    ∃ r : ℝ, 0 ≤ r ∧ projection R a b * (R.F j * (R.F k * (x*xᴴ))) =
      ((R.N a b θ:ℂ) * R.N j k θ * r) • (x*xᴴ) := by
  rcases opposite fr ha hj hx.outer hn with hz|hz
  · refine ⟨_,nonnegative fr hx j,?_⟩
    rw [swap fr ha hx hl hj,← exchange R a b,project fr hg (reversed ha) (reversed hj) hak hbj hx,
      hz,mul_zero,smul_zero,add_zero,R.anti b a,R.anti k j,Complex.ofReal_neg,Complex.ofReal_neg,
      neg_mul_neg]
  refine ⟨_,nonnegative fr hx k,?_⟩
  rw [project fr hg ha hj hbj hak hx,hz,mul_zero,smul_zero,add_zero]

lemma weighted (fr : RootFrame R ρ) (hg : R.Grading θ (R.values w))
    (ha : R.N a b θ ≠ 0) (hj : R.N j k θ ≠ 0)
    (hbj : adM (R.E b) (R.F j) = 0) (hak : adM (R.E a) (R.F k) = 0)
    (hx : R.HighestColumn ν x) (hl : R.values ν a = R.values ν b) (hp : 0 < R.values ν a)
    {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 ≤ r ∧ (a = j → 0 < r) ∧
      ((c:ℂ) * R.N j k θ) • (projection R a b * (R.F j * (R.F k * (x*xᴴ)))) =
        ((R.N a b θ:ℂ) * r) • (x*xᴴ) := by
  by_cases hn : a = j
  · subst j
    have he := unique fr ha hj
    subst k
    have hb : 0 < R.values ν b := hl ▸ hp
    let r := c * ((R.N a b θ)^2 * R.values ν b + 2 * R.values ν a * R.values ν b)
    have hr : 0 < r := by unfold r; positivity
    refine ⟨r,hr.le,fun _ => hr,?_⟩
    rw [project fr hg ha ha hbj hak hx,coroot fr hx,mul_smul_comm,coroot fr hx,smul_smul,
      smul_smul,←add_smul,smul_smul]
    congr 1
    unfold r
    push_cast
    ring
  obtain ⟨l,h₀,he⟩ := away fr hg ha hj hbj hak hx hl hn
  refine ⟨c * (R.N j k θ)^2 * l,by positivity,fun e => (hn e).elim,?_⟩
  rw [he,smul_smul]
  congr 1
  push_cast
  ring

end Kpz.Yangian.RootBasis.LongSplit

