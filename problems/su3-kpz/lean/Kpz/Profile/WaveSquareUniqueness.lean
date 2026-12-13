module

public import Kpz.Profile.WaveSquareFactorization
public import Mathlib.Analysis.Complex.Liouville

/-!
# Uniqueness of the outgoing edges

The quotient of two proposed outgoing pairs is entire in the first
coordinate and has a finite limit at its point at infinity, by the
representation in the other coordinate. Liouville's theorem and
normalization at the common origin give the identity.
-/

@[expose] public section

noncomputable section

open Matrix Set Metric Filter
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {A B : Table n}

lemma Entire.adj (h : A.Entire) (e o : Bool) (a b : Fin n) :
    Differentiable ℂ (fun z => (A.read e o z).adjugate a b) := by
  simp only [Matrix.adjugate_apply,Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  apply Differentiable.fun_finsetProd
  intro i _
  by_cases he : σ i = b
  · simp only [Matrix.updateRow_apply,he,ite_true]
    exact differentiable_const _
  · simp only [Matrix.updateRow_apply,he,ite_false]
    exact h.entry e o (σ i) i

namespace Factorization

lemma left (h : A.Factorization) (e o : Bool) (z : ℂ) :
    (A.read e o z).adjugate * A.read e o z = 1 := by
  rw [Matrix.adjugate_mul,h.det,one_smul]

lemma right (h : A.Factorization) (e o : Bool) (z : ℂ) :
    A.read e o z * (A.read e o z).adjugate = 1 :=
  mul_eq_one_comm.mp (h.left e o z)

lemma adjoint (h : A.Factorization) (e o : Bool) (z : ℂ) :
    (A.read e o z).adjugate = (A.read e o (conj z))ᴴ := by
  calc
    _ = 1 * (A.read e o z).adjugate := (one_mul _).symm
    _ = _ := by rw [← h.reflect e o z,Matrix.mul_assoc,h.right,Matrix.mul_one]

lemma ratio (ha : A.Factorization) (hb : B.Factorization)
    (hp : A.P = B.P) (hq : A.Q = B.Q) {z : ℂ} (hz : z ≠ -1) :
    A.S z * (B.S z).adjugate =
      (A.R (localize 1 z)).adjugate * B.R (localize 1 z) := by
  have he : A.R (localize 1 z) * A.S z = B.R (localize 1 z) * B.S z := by
    rw [← (show A.P z * A.Q (localize 1 z) = _ from ha.balance z hz),hp,hq]
    exact hb.balance z hz
  have hd := congrArg (fun M => (A.R (localize 1 z)).adjugate * M * (B.S z).adjugate) he
  simp only [R,S,← Matrix.mul_assoc,ha.left,Matrix.one_mul] at hd
  rw [Matrix.mul_assoc _ (B.read false true z),hb.right,Matrix.mul_one] at hd
  exact hd

private lemma at_infinity : Tendsto (localize 1) (cocompact ℂ) (𝓝 1) := by
  have ht : Tendsto (fun z : ℂ => (1+z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_const_add_cobounded (1:ℂ))
  have h := ht.const_sub (1:ℂ)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(isCompact_singleton (x := (-1:ℂ))).compl_mem_cocompact] with z hz
  have hn : 1+z ≠ 0 := by
    intro he
    exact hz (eq_neg_of_add_eq_zero_right he)
  rw [localize,Complex.ofReal_one,one_mul]
  field_simp
  ring

theorem unique (ha : A.Factorization) (hb : B.Factorization)
    (hp : A.P = B.P) (hq : A.Q = B.Q) : A = B := by
  let F := fun z => A.S z * (B.S z).adjugate
  let G := fun z => (A.R z).adjugate * B.R z
  have hd (i j : Fin n) : Differentiable ℂ (fun z => F z i j) := by
    simp only [F,Matrix.mul_apply]
    exact Differentiable.fun_sum fun k _ => (ha.entire.entry false true i k).mul
      (hb.entire.adj false true k j)
  have hc : Continuous G := ((A.continuous_along true true).matrix_adjugate).matrix_mul
    (B.continuous_along true true)
  have ht : Tendsto F (cocompact ℂ) (𝓝 (G 1)) := by
    refine ((hc.tendsto 1).comp at_infinity).congr' ?_
    filter_upwards [(isCompact_singleton (x := (-1:ℂ))).compl_mem_cocompact] with z hz
    exact (ha.ratio hb hp hq hz).symm
  have hF (z : ℂ) : F z = G 1 := by
    ext i j
    exact (hd i j).apply_eq_of_tendsto_cocompact z
      ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp ht)
  have h0 : G 1 = 1 := by
    rw [← hF 0]
    simp [F,S,ha.origin,hb.origin]
  have hs : A.S = B.S := by
    funext z
    have he := congrArg (fun M => M * B.S z) ((hF z).trans h0)
    simpa only [F,S,Matrix.mul_assoc,hb.left,Matrix.mul_one,Matrix.one_mul] using he
  have hG (z : ℂ) : G z = 1 := by
    by_cases hz : z = 1
    · exact hz.symm ▸ h0
    let w := z/(1-z)
    have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hw : 1+w = (1-z)⁻¹ := by unfold w; field_simp; ring
    have hw' : w ≠ -1 := by
      intro he
      exact (inv_ne_zero hn) (by rw [← hw,he,add_neg_cancel])
    have he : localize 1 w = z := by
      rw [localize,Complex.ofReal_one,one_mul,hw,div_inv_eq_mul]
      exact div_mul_cancel₀ _ hn
    calc
      G z = G (localize 1 w) := by rw [he]
      _ = F w := (ha.ratio hb hp hq hw').symm
      _ = 1 := (hF w).trans h0
  have hr : A.R = B.R := by
    funext z
    have he := congrArg (fun M => A.R z * M) (hG z)
    simpa only [G,R,← Matrix.mul_assoc,ha.right,Matrix.one_mul,Matrix.mul_one] using he.symm
  funext i
  obtain ⟨e,o,i,j⟩ := i
  apply ContinuousMap.ext
  intro z
  cases e <;> cases o
  · exact congrArg (fun f => f z i j) hp
  · exact congrArg (fun f => f z i j) hs
  · exact congrArg (fun f => f z i j) hq
  · exact congrArg (fun f => f z i j) hr

end Factorization

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
