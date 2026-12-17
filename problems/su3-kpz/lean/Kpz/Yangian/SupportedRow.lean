import Kpz.Yangian.SupportedSecond

/-!
# A nonnegative correction on the simple row

The degree-zero raising equations transfer a root coefficient from
the first tensor factor to the second. For fixed source and raising
root there is at most one destination, so the correction reduces to
a sum of real squares.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}
namespace SymmetricSquare

variable {T : J → J → ℂ} {z : J}

variable {s : J}

def correction (D : SimpleRoots R K) (f : K → ℕ) (c : J) : ℝ :=
  ∑ z, ∑ b, if D.degree f z = 0 then (R.N z b c)^2 else 0

lemma correction_nonneg (D : SimpleRoots R K) (f : K → ℕ) (c : J) :
    0 ≤ correction D f c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    by split <;> first | exact sq_nonneg _ | exact le_rfl

lemma correction_one (p : Peak D f T) (hs : D.degree f s = 1) (z b c : J) :
    (∑ a, T a b * ((R.N z s a:ℂ) * R.N z b c)) =
      -(T s c * ((if D.degree f z = 0 then (R.N z b c)^2 else 0 : ℝ):ℂ)) := by
  classical
  by_cases hz : D.degree f z = 0
  · rw [ite_eq_left hz,Complex.ofReal_pow]
    have hh : move R z T s b = 0 := congrFun (congrFun (p.highest z hz) s) b
    rw [move,add_eq_zero_iff_eq_neg] at hh
    calc
      _ = (∑ a, (R.N z s a:ℂ) * T a b) * R.N z b c := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [hh,neg_mul,Finset.sum_mul,Finset.sum_eq_single c]
        · ring
        · intro j _ hj
          by_cases h : R.N z b j = 0
          · rw [h,Complex.ofReal_zero,zero_mul,zero_mul]
          have he : R.N z b c = 0 := by
            by_contra hn
            exact hj (D.distinct ((RootBasis.weight_add h).trans (RootBasis.weight_add hn).symm))
          rw [he,Complex.ofReal_zero,mul_zero]
        exact fun h => (h (mem_univ _)).elim
  rw [ite_eq_right hz,Complex.ofReal_zero,mul_zero,neg_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases he : T a b = 0
  · rw [he,zero_mul]
  have hn : R.N z s a = 0 := by
    by_contra h
    have := p.degree _ _ he
    have := D.degree_add f h
    omega
  rw [hn,Complex.ofReal_zero,zero_mul,mul_zero]

lemma correction_total (p : Peak D f T) (hs : D.degree f s = 1) (c : J) :
    (∑ a, ∑ b, T a b * ∑ z, (R.N z s a:ℂ) * R.N z b c) =
      -(T s c * (correction D f c:ℂ)) := by
  simp only [correction,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => correction_one p hs z b c

variable [DecidableEq J]

def factor (D : SimpleRoots R K) (f : K → ℕ) (s c a b : J) : ℂ :=
  delta s a * ((D.pairing f s:ℂ) - R.values (R.rootWeight s) b) * delta c b -
    (∑ z, (R.N z s a:ℂ) * R.N z b c) + delta s b * (D.pairing f s:ℂ) * delta c a

def multiplier (D : SimpleRoots R K) (f : K → ℕ) (s c : J) : ℝ :=
  2 * D.pairing f s - R.values (R.rootWeight s) c + correction D f c

lemma sum_factor (p : Supported D f T) (s c : J) :
    (∑ a, ∑ b, T a b * factor D f s c a b) =
      T s c * (2 * (D.pairing f s:ℂ) - R.values (R.rootWeight s) c) -
        ∑ a, ∑ b, T a b * ∑ z, (R.N z s a:ℂ) * R.N z b c := by
  simp only [factor,mul_add,mul_sub (T _ _) (_ * _ * _),
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [delta,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,
    Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Finset.sum_const_zero]
  rw [p.symm c s]
  ring

lemma row_balance (p : Supported D f T) (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (ht : evaluate R v T = 0) (hs : D.degree f (D.α i) = 1) (hc : D.degree f c = 1) :
    T (D.α i) c * (2 * (D.pairing f (D.α i):ℂ) - R.values (R.rootWeight (D.α i)) c) =
      ∑ a, ∑ b, T a b * ∑ z, (R.N z (D.α i) a:ℂ) * R.N z b c := by
  rw [← sub_eq_zero,← sum_factor p]
  have hp := D.degree_pos_pairing (f:=f) (a:=c) (by omega)
  have hv := smul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') H.nonzero
  refine (smul_eq_zero.mp (show (∑ a, ∑ b, T a b * factor D f (D.α i) c a b) •
    ((D.pairing f c:ℂ) • v) = 0 from ?_)).resolve_right hv
  have he := congrArg (fun X => R.E c * (R.E (D.α i) * X)) ht
  rw [mul_zero,mul_zero] at he
  rw [← he,evaluate,Finset.sum_smul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hn : T a b = 0
  · rw [hn,zero_mul,zero_smul,zero_smul,mul_zero,mul_zero]
  obtain ⟨ha,hb⟩ := p.both hn
  rw [mul_smul_comm,mul_smul_comm,raise_pair H fr hs ha hb hc,mul_smul]
  rfl

lemma row (p : Peak D f T) (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (ht : evaluate R v T = 0) (hs : D.degree f (D.α i) = 1) (hc : D.degree f c = 1) :
    T (D.α i) c * (multiplier D f (D.α i) c:ℂ) = 0 := by
  have h := row_balance p.toSupported H fr ht hs hc
  rw [correction_total p hs] at h
  rw [multiplier,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,mul_add,h,neg_add_cancel]

omit [DecidableEq J] in
lemma simple_bound (D : SimpleRoots R K) (hi : 0 < f i) (hc : D.degree f c = 1) :
    R.values (R.rootWeight (D.α i)) c ≤ 2 * D.scale i := by
  classical
  have hmi := (D.le_degree hi c).trans_eq hc
  rw [scale,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),R.values_swap,D.coordinates c,R.values_sum]
  refine (Finset.sum_le_sum (g:=fun k => if k = i then
    R.values (R.rootWeight (D.α i)) (D.α i) else 0) (fun k _ => ?_)).trans ?_
  · rw [R.values_smul]
    by_cases h : k = i
    · subst k
      rw [ite_eq_left rfl]
      exact mul_le_of_le_one_left (R.root_length _).le (by exact_mod_cast hmi)
    rw [ite_eq_right h]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (D.obtuse _ _ h)
  simp

omit [DecidableEq J] in
lemma multiplier_pos (D : SimpleRoots R K) (hi : 2 ≤ f i)
    (hs : D.degree f (D.α i) = 1) (hc : D.degree f c = 1) :
    0 < multiplier D f (D.α i) c := by
  have hp : 0 < f i := by omega
  rw [multiplier,D.one_pairing hs hp (D.self i)]
  have ht : D.scale i < (f i:ℝ) * D.scale i :=
    lt_mul_of_one_lt_left (D.scale_pos i) (by exact_mod_cast (show 1 < f i from hi))
  linarith [simple_bound D hp hc,correction_nonneg D f c]

omit [DecidableEq J] in
theorem kernel_zero (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hd : ∀ i, 0 < f i → 2 ≤ f i) (h : Supported D f T) (ht : evaluate R v T = 0) :
    T = 0 := by
  classical
  have : Nonempty J := ⟨D.θ⟩
  by_contra hn
  obtain ⟨A,p,ha⟩ := peak H h ht hn
  obtain ⟨i,c,hi,he⟩ := p.supported_simple fr.positive
  obtain ⟨hs,hc⟩ := p.both he
  have hp := multiplier_pos D (hd i hi) hs hc
  exact mul_ne_zero he (Complex.ofReal_ne_zero.mpr hp.ne') (row p H fr ha hs hc)

end SymmetricSquare

end Kpz.Yangian.SimpleRoots

