import Kpz.ThermalCurrent.VertexQuadraticLevi
import Kpz.ThermalRegister.PowerConstruction

/-!
# The Cartan subrepresentation contains the full tensor line

The Levi multiplicity bound at the sum of the highest weights is
one, even when one factor is trivial. Consequently every orthogonal
irreducible decomposition contains an individual summand fixing the
product of highest columns.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {θ ν τ : L → ℝ} {h : ℝ} {r m' : ℕ}

open Reduction
open Kpz.ThermalRegister.Casimir
open PairSpectrum

variable {b : Matrix (Fin n) Unit ℂ} {a₀ : L → ℝ}


def tensorColumn (x : Matrix (Fin d) Unit ℂ) (y : Matrix (Fin n) Unit ℂ) :
    Matrix (Fin d × Fin n) Unit ℂ := Matrix.of fun i _ => x i.1 () * y i.2 ()

lemma tensorColumn_ne (hx : x ≠ 0) (hy : b ≠ 0) : tensorColumn x b ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have hi' : x i () ≠ 0 := fun h => hi (funext fun k => by cases k; exact h)
  have hj' : b j () ≠ 0 := fun h => hj (funext fun k => by cases k; exact h)
  intro h
  exact mul_ne_zero hi' hj' (congrArg (fun Z => Z (i,j) ()) h)

lemma joint_column (A : One d) (B : One n) :
    joint A B * tensorColumn x b =
      tensorColumn (A*x) b + tensorColumn x (B*b) := by
  rw [joint,Matrix.add_mul]
  ext ⟨i,j⟩ k
  simp only [Matrix.add_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,tensorColumn,Matrix.of_apply,kroneckerMap_apply,
    Matrix.one_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,
    sum_ite_eq,sum_ite_irrel,mem_univ,ite_true,Finset.mul_sum,Finset.sum_mul]
  simp [mul_comm,mul_left_comm]

private lemma top_overlap [Nonempty J] (hr : W.cT ≠ 0 → RootFrame R ρ)
    (hb : R.HighestColumn η b) {z : Matrix Unit (Fin n) ℂ}
    (hz : z ∈ U.leviHighest R.H R.E ν η) (hn : z ≠ 0) :
    bᴴ * zᵀ ≠ 0 := by
  have hz' : zᵀ ≠ 0 := fun he => hn (by simpa using congrArg Matrix.transpose he)
  by_cases hp : W.cT = 0
  · have ht (i : Fin N) : W.T i = 0 := by
      by_contra he
      have h := re_ntr_conjTranspose_mul_self_pos _ he
      rw [W.herm,W.trace_orth,ite_eq_left rfl,hp,Complex.ofReal_zero,Complex.zero_re] at h
      exact h.false
    obtain ⟨a,ha⟩ := W.irred (b*bᴴ) (fun i => by rw [ht,Matrix.mul_zero,Matrix.zero_mul])
    have hu : a ≠ 0 := by
      intro h
      rw [h,zero_smul] at ha
      exact hb.nonzero (Matrix.self_mul_conjTranspose_eq_zero.mp ha)
    intro he
    have eq := congrArg (b * ·) he
    rw [← Matrix.mul_assoc,ha,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_zero] at eq
    exact hz' ((smul_eq_zero.mp eq).resolve_left hu)
  apply outer (hr hp) hb hb.nonzero hz' _ _ le_rfl
  · exact fun a => by rw [← Matrix.mul_assoc,hb.cartan,Matrix.smul_mul]
  intro a
  have he := congrArg Matrix.transpose (hz.2 a)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul] at he
  rw [← Matrix.mul_assoc,he,Matrix.smul_mul]

lemma top_small [Nonempty J] (hr : W.cT ≠ 0 → RootFrame R ρ)
    (hb : R.HighestColumn η b) :
    Module.finrank ℂ (U.leviHighest R.H R.E ν η) ≤ 1 := by
  refine Branching.small bᴴᵀ fun z hz he => ?_
  by_contra hn
  exact top_overlap hr hb hz hn (by simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_zero] using congrArg Matrix.transpose he)

lemma cartan_block [NeZero d] [NeZero n] [Nonempty J] (hu : RootFrame U ρ)
    (hr : W.cT ≠ 0 → RootFrame R ρ) (hc : Matching U W R.H R.E)
    (hx : U.HighestColumn ν x) (hb : R.HighestColumn η b) :
    ∃ Z, Block (generators V W) Z ∧ Z * tensorColumn x b = tensorColumn x b := by
  classical
  obtain ⟨D,inst,Q,k,wt,q,hk⟩ := hc.physical hu hx hb
  have h₀ := q.levi_count hu.positive.ne' hx (ν+η)
  rw [add_sub_cancel_left,Nat.card_eq_fintype_card] at h₀
  have ht : Subsingleton {j // wt j = ν+η} := Fintype.card_le_one_iff_subsingleton.mp
    (h₀.trans (top_small hr hb))
  let y := tensorColumn x b
  have he (i : J) : joint (U.E i) (R.E i) * y = 0 := by
    rw [joint_column,hx.raised,hb.raised]
    ext
    simp [tensorColumn]
  have hw (a : L) : joint (U.H a) (R.H a) * y = ((ν+η) a:ℂ) • y := by
    rw [joint_column,hx.cartan,hb.cartan]
    ext
    simp [y,tensorColumn]
    ring
  have ho (j : D) (hjk : j ≠ k) : Q.P j * y = 0 := by
    by_contra hn
    let Z := (Q.P j * y) * (Q.P j * y)ᴴ
    have hZ : Z ≠ 0 := fun e => hn (Matrix.self_mul_conjTranspose_eq_zero.mp e)
    have hq : Q.P j * Z = Z := by
      unfold Z
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Q.idem]
    have hb' (i : J) : joint (U.E i) (R.E i) * Z = 0 := by
      unfold Z
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← (Q.joint_inv j (q.positive i)).eq,
        Matrix.mul_assoc (Q.P j) _ y,he,Matrix.mul_zero,Matrix.zero_mul]
    have hj : wt j = ν+η := by
      ext a
      have hd := q.weight j Z hq hb' a
      unfold Z at hd
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← (Q.joint_inv j (q.cartan a)).eq,
        Matrix.mul_assoc (Q.P j) _ y,hw,Matrix.mul_smul,Matrix.smul_mul] at hd
      exact Complex.ofReal_injective (smul_left_injective ℂ hZ hd.symm)
    exact hjk (congrArg Subtype.val (Subsingleton.elim
      (⟨j,hj⟩ : {i // wt i = ν+η}) (⟨k,hk⟩ : {i // wt i = ν+η})))
  refine ⟨Q.P k,block q.irreducible,?_⟩
  have hf := congrArg (· * y) Q.complete
  rwa [Matrix.sum_mul,Finset.sum_eq_single k (fun j _ h => ho j h)
    (fun h => (h (mem_univ k)).elim),Matrix.one_mul] at hf

end ShortRoot
end Kpz.ThermalCurrent
