import Kpz.Yangian.LeviBound
import Kpz.ThermalCurrent.VertexRootTransfer

/-!
# Extremal weights of a representation with three grades

If the grading operator satisfies a cubic equation, then every vector
at grade one is killed by every raising operator of positive grade.
At grade minus one all corresponding lowering operators vanish instead.
For two Levi highest vectors at the same extreme, this gives a common
orientation of each pair of root spaces. Their inner product cannot
vanish, forcing equality of all their Cartan eigenvalues.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Extreme

open Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J] {U : RootBasis V I J}
    {B : Rep G (Fin n)} {ω η ξ : I → ℝ} {x : Fin N → ℝ}

variable {X Y : Matrix (Fin n) Unit ℂ}

structure Column (U : RootBasis V I J) (B : Rep G (Fin n)) (ω η : I → ℝ)
    (X : Matrix (Fin n) Unit ℂ) : Prop where
  ne : X ≠ 0
  killed : ∀ i, U.values ω i = 0 → raiseOp U B i * X = 0
  weight : ∀ a, cartan U B a * X = (η a:ℂ) • X

lemma Column.of_row {z : Matrix Unit (Fin n) ℂ}
    (h : z ∈ U.leviHighest (cartan U B) (raiseOp U B) ω η) (hne : z ≠ 0) :
    Column U B ω η zᵀ := by
  obtain ⟨hz,hz'⟩ := h
  refine ⟨?_,fun i hi => ?_,fun a => ?_⟩
  · exact fun he => hne (by simpa using congrArg Matrix.transpose he)
  · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero]
      using congrArg Matrix.transpose (hz i hi)
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul]
    using congrArg Matrix.transpose (hz' a)

lemma column (hp : 0 < Module.finrank ℂ
    (U.leviHighest (cartan U B) (raiseOp U B) ω η)) : ∃ X, Column U B ω η X := by
  have hn : U.leviHighest (cartan U B) (raiseOp U B) ω η ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hp
    exact hp.false
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨_,Column.of_row hz hne⟩

lemma Column.grade (h : Column U B ω η X)
    (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω) :
    B.act x * X = ((ω ⬝ᵥ η : ℝ):ℂ) • X := by
  rw [send_linear hV hx,Matrix.sum_mul,dotProduct,Complex.ofReal_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_mul,h.weight,smul_smul,
    Complex.ofReal_mul]

private lemma three {D : One n} {r : ℝ}
    (hd : D * D * D = D) (hn : X ≠ 0) (he : D * X = (r:ℂ) • X) :
    r = -1 ∨ r = 0 ∨ r = 1 := by
  have hg := congrArg (fun M => M * X) hd
  change D * D * D * X = D * X at hg
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.mul_assoc,he,Matrix.mul_smul,he,
    smul_smul,smul_smul] at hg
  have hr : r * (r*r) = r := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_mul,← mul_assoc]
    exact smul_left_injective ℂ hn hg
  have hh : (r+1) * (r * (r-1)) = 0 := by nlinarith
  rw [mul_eq_zero,mul_eq_zero] at hh
  rcases hh with h | h | h
  · left; linarith
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (sub_eq_zero.mp h))

private lemma step {D A : One n} {r t : ℝ}
    (hd : D * D * D = D) (he : D * X = (r:ℂ) • X)
    (ha : adM D A = (t:ℂ) • A) (h : r + t < -1 ∨ 1 < r + t) : A * X = 0 := by
  by_contra hn
  have hg : D * (A * X) = ((r+t:ℝ):ℂ) • (A * X) := by
    rw [ad_apply,sub_eq_iff_eq_add] at ha
    rw [← Matrix.mul_assoc,ha,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,he,
      Matrix.mul_smul,Complex.ofReal_add,add_smul,add_comm]
  rcases three hd hn hg with hh | hh | hh <;> rcases h with h | h <;> linarith

lemma Column.range (h : Column U B ω η X)
    (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω)
    (hd : B.act x * B.act x * B.act x = B.act x) :
    ω ⬝ᵥ η = -1 ∨ ω ⬝ᵥ η = 0 ∨ ω ⬝ᵥ η = 1 :=
  three hd h.ne (h.grade hV hx)

lemma Column.upper (h : Column U B ω η X)
    (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω)
    (hd : B.act x * B.act x * B.act x = B.act x)
    (hs : ω ⬝ᵥ η = 1) (i : J) (hi : U.values ω i = 1) : raiseOp U B i * X = 0 :=
  step hd (h.grade hV hx) (raise_ad hV hx i) (Or.inr (by rw [hs,hi]; norm_num))

lemma Column.lower (h : Column U B ω η X)
    (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω)
    (hd : B.act x * B.act x * B.act x = B.act x)
    (hs : ω ⬝ᵥ η = -1) (i : J) (hi : U.values ω i = 1) : (raiseOp U B i)ᴴ * X = 0 :=
  step hd (h.grade hV hx) (t:=-U.values ω i) (by
    rw [Complex.ofReal_neg,lower_ad hV hx]) (Or.inl (by rw [hs,hi]; norm_num))

lemma Column.row (h : Column U B ω η X) (hV : V.cT ≠ 0) (a : I) :
    Xᴴ * cartan U B a = (η a:ℂ) • Xᴴ := by
  have he := congrArg Matrix.conjTranspose (h.weight a)
  rwa [Matrix.conjTranspose_mul,cartan_star hV,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal] at he

lemma Column.pair (h : Column U B ω η X) (h' : Column U B ω ξ Y)
    (hV : V.cT ≠ 0)
    (he : ∀ i, (raiseOp U B i * X = 0 ∧ raiseOp U B i * Y = 0) ∨
      ((raiseOp U B i)ᴴ * X = 0 ∧ (raiseOp U B i)ᴴ * Y = 0)) :
    Xᴴ * Y ≠ 0 ∧ η = ξ := by
  have ho : Xᴴ * Y ≠ 0 := by
    refine overlap (V:=B) (fun hz => h.ne (by
      simpa using congrArg Matrix.conjTranspose hz)) h'.ne
      (send_span (U:=U) hV (fun a => Submodule.mem_sup_left ⟨_,h.row hV a⟩)
        (fun i => ?_) (fun i => ?_))
    · rcases he i with ⟨_,hz⟩ | ⟨hz,_⟩
      · exact Submodule.mem_sup_right ⟨send_mem _,hz⟩
      exact Submodule.mem_sup_left ⟨0,by simpa using congrArg Matrix.conjTranspose hz⟩
    rcases he i with ⟨hz,_⟩ | ⟨_,hz⟩
    · exact Submodule.mem_sup_left ⟨0,by simpa using congrArg Matrix.conjTranspose hz⟩
    exact Submodule.mem_sup_right ⟨lieImage_star (send_mem _),hz⟩
  refine ⟨ho,?_⟩
  funext a
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ ho
  dsimp only
  rw [← Matrix.smul_mul,← h.row hV a,Matrix.mul_assoc,h'.weight,Matrix.mul_smul]

lemma Column.same_extreme (h : Column U B ω η X) (h' : Column U B ω ξ Y)
    (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω)
    (hd : B.act x * B.act x * B.act x = B.act x)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hs : ω ⬝ᵥ η = ω ⬝ᵥ ξ) (hn : ω ⬝ᵥ η ≠ 0) : η = ξ := by
  have he (i : J) : (raiseOp U B i * X = 0 ∧ raiseOp U B i * Y = 0) ∨
      ((raiseOp U B i)ᴴ * X = 0 ∧ (raiseOp U B i)ᴴ * Y = 0) := by
    rcases hc i with hi | hi
    · exact Or.inl ⟨h.killed i hi,h'.killed i hi⟩
    rcases h.range hV hx hd with hg | hg | hg
    · exact Or.inr ⟨h.lower hV hx hd hg i hi,h'.lower hV hx hd (hs.symm.trans hg) i hi⟩
    · exact (hn hg).elim
    exact Or.inl ⟨h.upper hV hx hd hg i hi,h'.upper hV hx hd (hs.symm.trans hg) i hi⟩
  exact (h.pair h' hV he).2

/-- A finite set of Levi labels with a unique possible weight at each
outer grade. Finiteness follows from the spectra of the Cartan generators. -/
theorem support (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω)
    (hd : B.act x * B.act x * B.act x = B.act x)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1) :
    ∃ (T : Type) (_ : Fintype T) (μ : T → I → ℝ),
      (∀ η, 0 < Module.finrank ℂ (U.leviHighest (cartan U B) (raiseOp U B) ω η) →
        ∃ i, η = μ i) ∧
      (∀ i, ω ⬝ᵥ μ i = -1 ∨ ω ⬝ᵥ μ i = 0 ∨ ω ⬝ᵥ μ i = 1) ∧
      (∀ i j, ω ⬝ᵥ μ i = ω ⬝ᵥ μ j → ω ⬝ᵥ μ i ≠ 0 → μ i = μ j) := by
  classical
  let T := {η : I → ℝ // ∃ X, Column U B ω η X}
  let M (a : I) : Module.End ℂ (Matrix (Fin n) Unit ℂ) := mulLeftLinearMap Unit ℂ (cartan U B a)
  let E (a : I) := {z : ℂ // (M a).HasEigenvalue z}
  have hf (a : I) : Finite (E a) := (Module.End.finite_hasEigenvalue (M a)).to_subtype
  let f : T → ∀ a, E a := fun i a => ⟨(i.1 a:ℂ),by
    obtain ⟨X,h⟩ := i.2
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=X)
      ⟨Module.End.mem_eigenspace_iff.mpr (h.weight a),h.ne⟩⟩
  have hi : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (funext fun a => Complex.ofReal_injective
      (congrArg Subtype.val (congrFun hij a)))
  have : Finite T := Finite.of_injective f hi
  refine ⟨T,Fintype.ofFinite T,Subtype.val,fun η hp => ⟨⟨η,column hp⟩,rfl⟩,
    fun i => ?_,fun i j => ?_⟩
  · obtain ⟨X,h⟩ := i.2
    exact h.range hV hx hd
  obtain ⟨X,h⟩ := i.2
  obtain ⟨Y,h'⟩ := j.2
  exact h.same_extreme h' hV hx hd hc

end Extreme
end Kpz.ThermalCurrent
