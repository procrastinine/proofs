import Kpz.ThermalCurrent.SparseFrame

/-!
# Comparing a product of unitary paths to a simultaneous rotation

Work in the frame that cancels the instantaneous generator. Adding
a new site only requires commuting the previous generators with its
unitary, so the loss is quadratic in the number of selected sites.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} {Z : Fin n → ℝ → Matrix τ τ ℂ} {E : Finset (Fin n)}
    {F : ℝ → Matrix τ τ ℂ} {D U : Matrix τ τ ℂ} {t ε : ℝ}

lemma ad_inverse (hu : Uᴴ * U = 1) (B : Matrix τ τ ℂ) :
    ‖adM B Uᴴ‖ ≤ ‖adM B U‖ := by
  have he : adM B Uᴴ = -(Uᴴ * adM B U * Uᴴ) := by
    rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,mul_eq_one_comm.mp hu,mul_one,← Matrix.mul_assoc Uᴴ U B,hu,one_mul,neg_sub]
  have hz : ‖Uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose,norm_unitary hu]
  rw [he,norm_neg]
  refine (norm_mul_le ..).trans ?_
  rw [hz,mul_one]
  exact (norm_mul_le ..).trans_eq (by rw [hz,one_mul])

def frame (Z : Fin n → ℝ → Matrix τ τ ℂ) (E : Finset (Fin n))
    (F : ℝ → Matrix τ τ ℂ) (t : ℝ) :=
  let U := product (fun i => Z i t) E (Real.pi/2)
  U * F t * Uᴴ

omit [Nonempty τ] in
lemma frame_insert {i : Fin n} (hi : ∀ j ∈ E, i < j) :
    frame Z (insert i E) F =
      frame Z E (fun u => Z i u * F u * (Z i u)ᴴ) := by
  funext u
  simp only [frame,product_next _ hi,at_half,conjTranspose_mul,Matrix.mul_assoc]

lemma frame_deriv {K : Fin n → Matrix τ τ ℂ} (hu : ∀ i, (Z i t)ᴴ * Z i t = 1)
    (hd : ∀ i, HasDerivAt (Z i) (Z i t * K i) t)
    (hs : ∀ i, HasDerivAt (fun u => (Z i u)ᴴ) (-(K i * (Z i t)ᴴ)) t)
    (hε : 0 ≤ ε) (hc : ∀ i j, i ≠ j → ‖adM (K j) (Z i t)‖ ≤ ε)
    (E : Finset (Fin n)) (hF : HasDerivAt F D t) :
    ∃ A, HasDerivAt (frame Z E F) A t ∧
      ‖A‖ ≤ ‖D - adM (F t) (∑ j ∈ E, K j)‖ + (E.card:ℝ)^2 * ‖F t‖ * ε := by
  induction E using Finset.induction_on_min generalizing F D with
  | empty =>
    have he : frame Z ∅ F = F := by ext; simp [frame,product]
    exact ⟨D,he.symm ▸ hF,by simp⟩
  | insert i E hi ih =>
    have hn : i ∉ E := fun h => (hi i h).false
    have hc' : ‖adM (∑ j ∈ E, K j) (Z i t)ᴴ‖ ≤ (E.card:ℝ) * ε := by
      refine (ad_inverse (hu i) _).trans ?_
      rw [ad_skew,norm_neg,map_sum]
      refine (norm_sum_le_of_le E (n:=fun _ => ε) ?_).trans_eq (by simp)
      intro j hj
      rw [ad_skew,norm_neg]
      exact hc i j (hi _ hj).ne
    have hD : HasDerivAt (fun u => Z i u * F u * (Z i u)ᴴ)
        (Z i t * (D - adM (F t) (K i)) * (Z i t)ᴴ) t := by
      refine (((hd i).mul hF).mul (hs i)).congr_deriv ?_
      simp only [Pi.mul_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,
        Matrix.add_mul,Matrix.mul_assoc]
      abel
    obtain ⟨A,hA,ha⟩ := ih hD
    rw [frame_insert hi]
    refine ⟨A,hA,ha.trans ?_⟩
    have h₁ : ((Z i t)ᴴ)ᴴ * (Z i t)ᴴ = 1 := by
      rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp (hu i)]
    have h₂ := ad_change h₁ (D - adM (F t) (K i)) (F t) (∑ j ∈ E, K j)
    have h₃ := sandwich_norm h₁ (F t)
    rw [conjTranspose_conjTranspose] at h₂ h₃
    rw [sum_insert hn,map_add,← sub_sub,card_insert_of_notMem hn,Nat.cast_succ]
    refine (add_le_add (h₂.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hc' (by positivity))))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)) hε)).trans ?_
    nlinarith only [mul_nonneg (norm_nonneg (F t)) hε]

omit [Nonempty τ] in
lemma frame_unit (hu : ∀ i, (Z i t)ᴴ * Z i t = 1) (E : Finset (Fin n)) :
    (product (fun i => Z i t) E (Real.pi/2))ᴴ * product (fun i => Z i t) E (Real.pi/2) = 1 := by
  induction E using Finset.induction_on_min with
  | empty => simp [product]
  | insert i E hi ih =>
    rw [product_next _ hi,at_half,conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (Z i t),ih,one_mul,hu]

theorem arc_comparison {K : Fin n → ℝ → Matrix τ τ ℂ} {D M b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ i t, (Z i t)ᴴ * Z i t = 1) (hz : ∀ i, Z i 0 = 1)
    (hd : ∀ i t, HasDerivAt (Z i) (Z i t * K i t) t)
    (hs : ∀ i t, HasDerivAt (fun u => (Z i u)ᴴ) (-(K i t * (Z i t)ᴴ)) t)
    (hε : 0 ≤ ε) (hc : ∀ t ∈ Set.Icc (0:ℝ) b, ∀ i j, i ≠ j → ‖adM (K j t) (Z i t)‖ ≤ ε)
    (E : Finset (Fin n))
    (h : ∀ t ∈ Set.Icc (0:ℝ) b, ‖F t‖ ≤ M ∧ ∃ A, HasDerivAt F A t ∧
      ‖A - adM (F t) (∑ j ∈ E, K j t)‖ ≤ D) :
    ‖path (fun i => Z i b) E (Real.pi/2) (F 0) - F b‖ ≤ (D + (E.card:ℝ)^2*M*ε)*b := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) b) :
      ∃ A, HasDerivAt (frame Z E F) A t ∧ ‖A‖ ≤ D + (E.card:ℝ)^2*M*ε := by
    obtain ⟨hm,A,hA,ha⟩ := h t ht
    obtain ⟨B,hB,hb⟩ := frame_deriv (fun i => hu i t) (fun i => hd i t)
      (fun i => hs i t) hε (hc t ht) E hA
    exact ⟨B,hB,hb.trans (add_le_add ha
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) hε))⟩
  choose! A hA ha using hh
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := frame Z E F) (s := Set.Icc (0:ℝ) b)
    (fun t ht => (hA t ht).hasDerivWithinAt) ha (convex_Icc _ _)
    (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hb,norm_sub_rev] at hm
  let U := product (fun i => Z i b) E (Real.pi/2)
  have hu' : Uᴴ * U = 1 := frame_unit (fun i => hu i b) E
  have he := (sandwich_norm hu' _).trans hm
  rw [Matrix.mul_sub,Matrix.sub_mul,
    show frame Z E F 0 = F 0 by simp [frame,product,hz,at_half],
    show frame Z E F b = U * F b * Uᴴ from rfl,← Matrix.mul_assoc Uᴴ (U * _),
    ← Matrix.mul_assoc Uᴴ U,hu',one_mul,Matrix.mul_assoc (F b),hu',mul_one] at he
  exact he

end Kpz.ThermalCurrent.Turn
