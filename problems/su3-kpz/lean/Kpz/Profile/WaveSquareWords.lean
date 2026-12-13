import Kpz.Profile.WaveSquareIndependent

/-!
# Moments of a finite rail

Each entry of the tensor transfer matrix is a scalar mixed moment.
Independence on the ordered list turns the mean into the noncommutative
product of the one-site transfer matrices.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter Kpz.Lax Kpz.CurrentBound
open scoped ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Word

variable {n m : ℕ} {ι : Type}

def signed (s : Bool) (z : ℂ) := if s then conj z else z

def encode (s : Fin m → Bool) (a : Fin m → ℂ) (k : Fin m) := signed (s k) (a k)

lemma encode_continuous (s : Fin m → Bool) : Continuous (encode s) := by
  apply continuous_pi
  intro k
  by_cases h : s k = true
  · simp only [encode,signed,ite_eq_left h]
    exact Complex.continuous_conj.comp (continuous_apply k)
  simp only [encode,signed,ite_eq_right h]
  exact continuous_apply k

lemma norm_signed (s : Bool) (z : ℂ) : ‖signed s z‖ = ‖z‖ := by
  cases s <;> simp [signed]

def promote (s : Bool) (A : SquareMatrix n) :=
  Matrix.of fun i j => signed s (A i j)

lemma promote_patch (s : Bool) (P : Plane (Fin n)) (r : ℝ) (z : ℂ) :
    promote s (patch P.val (r*z)) = letter s P (r*signed s z) := by
  cases s
  · rfl
  ext i j : 1
  have hp : P.valᴴ = P.val := P.property.isSelfAdjoint
  have he : conj (P.val i j) = P.val j i := congrArg (fun A => A j i) hp
  simp only [letter,promote,signed,patch,↓reduceIte,Matrix.transpose_apply,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,map_mul,map_add,map_sub,map_div₀,
    Complex.conj_ofReal,← Complex.exp_conj,map_neg,map_natCast,map_one,he]
  simp [Matrix.one_apply,eq_comm]

lemma promote_mul (s : Bool) (A B : SquareMatrix n) :
    promote s (A*B) = promote s A * promote s B := by
  cases s
  · rfl
  ext i j : 1
  simp [promote,signed,Matrix.mul_apply,map_sum]

lemma promote_one (s : Bool) : promote s (1:SquareMatrix n) = 1 := by
  ext i j : 1
  cases s <;> simp [promote,signed,Matrix.one_apply]

def network (L : List ι) (r : ι → ℝ) (a : ι → Fin m → ℂ)
    (p : ι → Plane (Fin n)) (k : Fin m) :=
  (L.map fun i => patch (p i).val (r i * a i k)).prod

lemma network_tensor (L : List ι) (s : Fin m → Bool) (r : ι → ℝ) (a : ι → Fin m → ℂ)
    (p : ι → Plane (Fin n)) :
    tpv (fun k => promote (s k) (network L r a p k)) =
      passage L (fun i => site s (encode s (a i)) (r i)) p := by
  induction L with
  | nil =>
    simp only [network,List.map_nil,List.prod_nil,promote_one,tpv_one,passage]
  | cons i L ih =>
    change tpv (fun k => promote (s k) (patch (p i).val (r i * a i k) *
      network L r a p k)) = site s (encode s (a i)) (r i) (p i) * _
    simp_rw [promote_mul,promote_patch]
    rw [← tpv_mul,ih]
    rfl

lemma continuous_site (s : Fin m → Bool) (a : Fin m → ℂ) (z : ℂ) :
    Continuous (site s a z : Plane (Fin n) → Algebra n m) := by
  apply continuous_matrix
  intro i j
  exact (site_continuous (n := n) s i j).comp (f := fun P => ((a,z),P))
    (continuous_const.prodMk continuous_id)

theorem moments [NeZero n] [Fintype ι] {L : List ι} (hl : L.Nodup)
    (s : Fin m → Bool) (r : ι → ℝ) (a : ι → Fin m → ℂ) (x y : Cfg n m) :
    (∫ p, ∏ k, signed (s k) (network L r a p k (x k) (y k)) ∂ArrayLaw n ι) =
      (L.map (fun i => transfer n s (encode s (a i)) (r i))).prod x y := by
  change (∫ p, tpv (fun k => promote (s k) (network L r a p k)) x y ∂ArrayLaw n ι) = _
  simp_rw [network_tensor]
  exact passage_mean (fun _ => continuous_site _ _ _) hl x y

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Word
