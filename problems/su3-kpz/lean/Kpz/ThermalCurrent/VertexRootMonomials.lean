import Kpz.Yangian.RootStrings
import Kpz.ThermalCurrent.VertexRootDiagonal
import Kpz.ThermalRegister.RootKilling
import Kpz.Yangian.LeviBound

/-!
# Commuting lowering operators on a cominuscule power

The grade-zero lowering operators annihilate the highest column.
Moving them to the right expresses every column using grade-one
lowering operators alone. These commute, and a long root of grade
one can occur at most as many times as the power of the weight.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open scoped ComplexOrder

namespace Branching

open Kpz.ThermalRegister.Casimir

variable {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
    {ρ ω η : L → ℝ} {Γ : LongRoots I L} {a : I → J}
    {X : Matrix (Fin d) Unit ℂ} {Y : Matrix Unit (Fin d) ℂ}


def pairing (Y : Matrix Unit (Fin d) ℂ) (X : Matrix (Fin d) Unit ℂ) :
    One d →ₗ[ℂ] Matrix Unit Unit ℂ where
  toFun M := Y * (M*X)
  map_add' M M' := by rw [Matrix.add_mul,Matrix.mul_add]
  map_smul' c M := by rw [Matrix.smul_mul,Matrix.mul_smul]; rfl

lemma pairing_ad {A : One d} (hx : A * X = 0) (hy : Y * A = 0)
    (M : One d) : pairing Y X (adM A M) = 0 := by
  change Y * ((A*M - M*A) * X) = 0
  rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hx,Matrix.mul_zero,sub_zero,
    ← Matrix.mul_assoc,hy,Matrix.zero_mul]

def lowering (R : RootBasis V L J) (ω : L → ℝ) (i : GradeIndex R.rootWeight ω 1) :=
  R.F i.val

lemma commute
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    {i j : J} (hi : ω ⬝ᵥ R.rootWeight i = 1) (hj : ω ⬝ᵥ R.rootWeight j = 1) :
    Commute (R.F i) (R.F j) := by
  have hh (k : J) : R.N i j k = 0 := by
    by_contra h
    have he := hc k
    rw [RootBasis.weight_add h,dotProduct_add,hi,hj] at he
    norm_num at he
  apply sub_eq_zero.mp
  rw [← ad_apply,R.toRootBrackets.lower]
  simp only [hh,Complex.ofReal_zero,zero_smul,sum_const_zero,neg_zero]

lemma levi_kill (hV : V.cT ≠ 0) (hx : R.HighestColumn ((s:ℝ) • ω) X)
    {j : J} (hj : ω ⬝ᵥ R.rootWeight j = 0) : R.F j * X = 0 := by
  apply hx.orthogonal hV
  change (s:ℝ) • ω ⬝ᵥ R.rootWeight j = 0
  rw [smul_dotProduct,hj,smul_zero]

theorem row_ext (hV : V.cT ≠ 0)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hx : R.HighestColumn ((s:ℝ) • ω) X)
    (hz : ∀ w, pairing Y X (monomial (lowering R ω) w) = 0) : Y = 0 := by
  classical
  let M := LinearMap.ker (mulLeftLinearMap Unit ℂ Y)
  have hall : ∀ n : ℕ, ∀ w : List J, w.length < n → PowerWords.word R w * X ∈ M := by
    intro n
    induction n with
    | zero => intro w hw; omega
    | succ n ih =>
      intro w hw
      by_cases he : ∀ i ∈ w, ω ⬝ᵥ R.rootWeight i = 1
      · let v := w.attach.map
          (fun i => (⟨i.1,he _ i.2⟩ : GradeIndex R.rootWeight ω 1))
        have h : monomial (lowering R ω) v = PowerWords.word R w := by
          simp [monomial,v,List.map_map,lowering,PowerWords.word,Function.comp_def]
        rw [← h]
        exact hz v
      push Not at he
      obtain ⟨i,hi,hn⟩ := he
      have hp : w.Perm (w.erase i ++ [i]) :=
        (List.perm_cons_erase hi).trans (List.perm_append_singleton _ _).symm
      have hq := PowerWords.permuted ih hp [] (by simp; omega)
      have hl : PowerWords.word R [i] = R.F i := by simp [PowerWords.word]
      rw [List.nil_append,List.nil_append,PowerWords.word_append,hl,Matrix.mul_assoc,
        levi_kill hV hx ((hc i).resolve_right hn),Matrix.mul_zero,sub_zero] at hq
      exact hq
  have hh : Y * Yᴴ = 0 := by
    have hh := PowerWords.columns (RootBasis.Lowered.all hx hV 1)
      (fun w => hall (w.length+1) w (by omega)) Yᴴ []
    rw [show PowerWords.word R [] = 1 from rfl,Matrix.one_mul,Matrix.one_mul] at hh
    exact hh
  exact Matrix.self_mul_conjTranspose_eq_zero.mp hh

private lemma ladder {E F H : One d} (ha : adM E F = H)
    (hb : adM H F = (-2:ℂ) • F) (he : E * X = 0) (hx : H * X = (s:ℂ) • X)
    (k : ℕ) : H * (F^k*X) = ((s:ℂ)-2*k) • (F^k*X) ∧
      E * (F^(k+1)*X) = (((k:ℂ)+1)*(s-k:ℂ)) • (F^k*X) := by
  rw [ad_apply,sub_eq_iff_eq_add] at ha hb
  induction k with
  | zero =>
    simp only [pow_zero,Matrix.one_mul,zero_add,pow_one,Nat.cast_zero,mul_zero,sub_zero,
      one_mul,hx,← Matrix.mul_assoc E,ha,Matrix.add_mul,Matrix.mul_assoc F,he,Matrix.mul_zero,
      add_zero,and_self]
  | succ k ih =>
    have ht : H * (F^(k+1)*X) = ((s:ℂ)-2*(k+1)) • (F^(k+1)*X) := by
      rw [pow_succ',Matrix.mul_assoc,← Matrix.mul_assoc H,hb,Matrix.add_mul,
        Matrix.smul_mul,Matrix.mul_assoc F,ih.1,Matrix.mul_smul,← add_smul]
      congr 1
      ring
    refine ⟨by rw [Nat.cast_add,Nat.cast_one]; exact ht,?_⟩
    rw [pow_succ' _ (k+1),Matrix.mul_assoc,← Matrix.mul_assoc E,ha,Matrix.add_mul,ht,
      Matrix.mul_assoc F,ih.2,Matrix.mul_smul,← Matrix.mul_assoc F,← pow_succ',
      ← add_smul]
    congr 1
    push_cast
    ring

theorem cutoff [Nonempty J] (h : RootFrame R ρ)
    (hx : R.HighestColumn ((s:ℝ) • ω) X)
    {j : J} (hj : ω ⬝ᵥ R.rootWeight j = 1)
    (hn : R.rootWeight j ⬝ᵥ R.rootWeight j = 2) : R.F j ^ (s+1) * X = 0 := by
  have he : R.linearH (R.rootWeight j) * X = (s:ℂ) • X := by
    rw [RootBasis.linearH,Matrix.sum_mul]
    simp only [Matrix.smul_mul,hx.cartan,smul_smul,← Finset.sum_smul,
      ← Complex.ofReal_mul,← Complex.ofReal_sum]
    change (((R.rootWeight j ⬝ᵥ ((s:ℝ) • ω):ℝ):ℂ)) • X = _
    rw [dotProduct_comm,smul_dotProduct,hj,smul_eq_mul,mul_one,Complex.ofReal_natCast]
  have hf : adM (R.linearH (R.rootWeight j)) (R.F j) = (-2:ℂ) • R.F j := by
    rw [linearH_lower,show R.values (R.rootWeight j) j = 2 from hn]
    norm_num
  have hm := (ladder (h.coroot j) hf (hx.raised j) he s).2
  rw [sub_self,mul_zero,zero_smul] at hm
  rw [pow_succ',Matrix.mul_assoc] at hm ⊢
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,
    show (R.F j)ᴴ = R.E j from Matrix.conjTranspose_conjTranspose _,hm,Matrix.mul_zero]

end Branching
end Kpz.ThermalCurrent
