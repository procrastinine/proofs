module

public import Kpz.Profile.WaveSphereGrid
public import Mathlib.Analysis.Complex.AbsMax

/-!
# A uniform estimate from the two incoming products

Reality gives norm one on a real diameter. A quadratic harmonic
majorant on each half disk therefore bounds the inner norm by the
square root of the outer norm. On the outer circle the exchange
identity expresses each outgoing product through the other one at
a point of the inner disk. Combining the two bounds eliminates the
unknown outgoing norms.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {q z : ℂ} {e B L r δ : ℝ}

private def barrier (e : ℝ) (z : ℂ) :=
  (((1:ℝ)/100 : ℝ) : ℂ) * (z-1)^2 - ((e/5:ℝ) : ℂ) * Complex.I * (z-1)

private lemma barrier_re (e : ℝ) (z : ℂ) :
    (barrier e z).re = (‖z-1‖^2 - 2*z.im^2)/100 + e*z.im/5 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [barrier,sq,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.sub_im,Complex.one_im]
  ring

private lemma barrier_outer (he : |e| = 1) (hz : ‖z-1‖ = 10) (hi : 0 ≤ e*z.im) :
    1 ≤ (barrier e z).re := by
  have ht : e*z.im = |z.im| := by rw [← abs_of_nonneg hi,abs_mul,he,one_mul]
  have hb : |z.im| ≤ 10 := by simpa only [Complex.sub_im,Complex.one_im,sub_zero,hz]
    using Complex.abs_im_le_norm (z-1)
  rw [barrier_re,hz,ht,← sq_abs z.im]
  nlinarith [mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr hb)]

private lemma barrier_inner (he : |e| = 1) (hz : ‖z-1‖ ≤ 2) :
    (barrier e z).re ≤ 1/2 := by
  have hb : |z.im| ≤ 2 := by simpa only [Complex.sub_im,Complex.one_im,sub_zero]
    using (Complex.abs_im_le_norm (z-1)).trans hz
  have ht := le_abs_self (e*z.im)
  rw [abs_mul,he,one_mul] at ht
  rw [barrier_re]
  nlinarith [sq_nonneg z.im,norm_nonneg (z-1)]

private lemma barrier_norm {F : ℂ → E} :
    ‖Complex.exp (-((Real.log B : ℂ) * barrier e z)) • F z‖ ≤ 1 ↔
      ‖F z‖ ≤ Real.exp (Real.log B * (barrier e z).re) := by
  rw [norm_smul,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]

/-- Interpolation from a real diameter and the surrounding circle. -/
theorem diameter_estimate {F : ℂ → E} (hr : 10 < r) (hF : Hol r F)
    (hB : 1 ≤ B) (hreal : ∀ z, ‖z-1‖ ≤ 10 → z.im = 0 → ‖F z‖ ≤ 1)
    (houter : ∀ z, ‖z-1‖ = 10 → ‖F z‖ ≤ B) (hq : ‖q-1‖ ≤ 2) :
    ‖F q‖ ≤ Real.sqrt B := by
  obtain ⟨e,he,hi⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 ≤ e*q.im := by
    rcases le_total 0 q.im with h|h
    · exact ⟨1,abs_one,by simpa⟩
    exact ⟨-1,by norm_num,by linarith⟩
  let U := closedBall (1:ℂ) 10 ∩ {z : ℂ | 0 ≤ e*z.im}
  have hce : Continuous (fun z : ℂ => e*z.im) := continuous_const.mul Complex.continuous_im
  have hc : IsClosed U := isClosed_closedBall.inter (isClosed_le continuous_const hce)
  have hb : Bornology.IsBounded U := isBounded_closedBall.subset inter_subset_left
  have hu : q ∈ closure U := by
    rw [hc.closure_eq]
    exact ⟨by rw [mem_closedBall,dist_eq_norm]; linarith,hi⟩
  let J := fun z => Complex.exp (-((Real.log B : ℂ) * barrier e z)) • F z
  have hd : DiffContOnCl ℂ J U := by
    apply DifferentiableOn.diffContOnCl
    rw [hc.closure_eq]
    intro z hz
    have hf := hF z (closedBall_subset_ball hr hz.1)
    have hg : DifferentiableAt ℂ (fun w => Complex.exp (-((Real.log B : ℂ) * barrier e w))) z := by
      unfold barrier
      fun_prop
    exact (hg.smul hf).differentiableWithinAt
  have hlog := Real.log_nonneg hB
  have hm : ∀ z ∈ frontier U, ‖J z‖ ≤ 1 := by
    intro z hz
    have hu' := frontier_subset_closure hz
    rw [hc.closure_eq] at hu'
    apply barrier_norm.mpr
    rcases frontier_inter_subset _ _ hz with hl|hl
    · have hh := frontier_closedBall_subset_sphere hl.1
      rw [mem_sphere,dist_eq_norm] at hh
      refine (houter z hh).trans ?_
      calc
        _ = Real.exp (Real.log B) := (Real.exp_log (by linarith : 0 < B)).symm
        _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right hlog (barrier_outer he hh hu'.2))
    have hs : 0 = e*z.im := frontier_le_subset_eq continuous_const hce hl.2
    have hz' : z.im = 0 := (mul_eq_zero.mp hs.symm).resolve_left
      (fun h => by rw [h,abs_zero] at he; exact zero_ne_one he)
    refine (hreal z (by simpa only [mem_closedBall,dist_eq_norm] using hu'.1) hz').trans ?_
    rw [Real.one_le_exp_iff,barrier_re,hz']
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
      sub_zero,zero_div,add_zero]
    positivity
  have hf := barrier_norm.mp (Complex.norm_le_of_forall_mem_frontier_norm_le hb hd hm hu)
  refine hf.trans ?_
  calc
    _ ≤ Real.exp (Real.log B / 2) := Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left (barrier_inner he hq) hlog])
    _ = _ := by rw [Real.exp_half,Real.exp_log (by linarith : 0 < B)]

namespace Frame

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S P' Q' R' S' : Frame ι r}

lemma RealForm.bounded {ρ : ℝ} (hP : P.RealForm) (hr : ρ < r)
    (h : ∀ z : ℂ, ‖z-1‖ ≤ ρ → ‖P.val z‖ ≤ L) : P.BoundedBy ρ L := by
  intro z hz
  refine ⟨h z hz,?_⟩
  rw [← hP _ (mem_disk.mpr (hz.trans_lt hr)),← Matrix.star_eq_conjTranspose,norm_star]
  exact h _ (by simpa only [map_sub,map_one,Complex.norm_conj] using
    (show ‖conj (z-1)‖ ≤ ρ by rwa [Complex.norm_conj]))

private lemma Exchange.outer (h : Exchange P Q R S) (hr : 10 < r)
    (hL : 1 ≤ L) (hP : P.BoundedBy 10 L) (hQ : Q.BoundedBy 10 L)
    (hB : 1 ≤ B) (hR : ∀ z : ℂ, ‖z-1‖ ≤ 2 → ‖R.val z‖ ≤ B)
    (hq : ‖q-1‖ = 10) : ‖S.val q‖ ≤ L^2 * B := by
  let z := 1+(q-1)⁻¹
  have hn : q-1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have hz : ‖z-1‖ ≤ 2 := by
    rw [show z-1 = (q-1)⁻¹ from add_sub_cancel_left _ _,norm_inv,hq]
    norm_num
  have hz' : ‖z-1‖ ≤ 10 := by linarith
  have hqz : q*z = q+z := by
    unfold z
    field_simp
    ring
  have he : S.val q = R.val z * P.val q * Q.rev z := by
    have hz'' := mem_disk.mpr (hz'.trans_lt hr)
    rw [h _ _ (mem_disk.mpr (hq.le.trans_lt hr)) hz'' hqz,mul_assoc,Q.right hz'',mul_one]
  rw [he]
  have hl := zero_le_one.trans hL
  have hb := zero_le_one.trans hB
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ B * L * L := mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (hR _ hz) (hP _ hq.le).1 (norm_nonneg _) hb))
      (hQ _ hz').2 (norm_nonneg _) (mul_nonneg hb hl)
    _ = _ := by ring

variable [Nonempty ι]

/-- Every normalized real exchange has a bound depending only on its
two inputs, even if their product is far from the identity. -/
theorem Exchange.apriori (h : Exchange P Q R S) (hr : 10 < r)
    (hR : R.RealForm) (hS : S.RealForm)
    (hL : 1 ≤ L) (hP : P.BoundedBy 10 L) (hQ : Q.BoundedBy 10 L) :
    R.BoundedBy 2 (L^2) ∧ S.BoundedBy 2 (L^2) := by
  let N := fun q => max ‖R.val q‖ ‖S.val q‖
  have hr' : 2 < r := by linarith
  have hu : closedBall (1:ℂ) 2 ⊆ disk r := closedBall_subset_ball hr'
  have hc : ContinuousOn N (closedBall (1:ℂ) 2) :=
    ((R.hol.continuousOn.mono hu).norm).sup (S.hol.continuousOn.mono hu).norm
  obtain ⟨b,hb,hm⟩ := (isCompact_closedBall (1:ℂ) 2).exists_isMaxOn
    ⟨1,mem_closedBall_self (by norm_num)⟩ hc
  have hh : ∀ z : ℂ, ‖z-1‖ ≤ 2 → ‖R.val z‖ ≤ N b ∧ ‖S.val z‖ ≤ N b :=
    fun z hz => max_le_iff.mp (hm (show z ∈ closedBall (1:ℂ) 2 by
      rwa [mem_closedBall,dist_eq_norm]))
  have hB : 1 ≤ N b := by
    simpa only [R.base,norm_one] using (hh 0 (by norm_num)).1
  have hB' : 1 ≤ L^2 * N b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hB
  have hb' : ‖b-1‖ ≤ 2 := by rwa [mem_closedBall,dist_eq_norm] at hb
  have hs : N b ≤ Real.sqrt (L^2 * N b) := by
    apply max_le
    · exact diameter_estimate hr R.hol hB'
        (fun _ hz hi => (hR.norm_real (mem_disk.mpr (hz.trans_lt hr)) hi).le)
        (fun _ hz => h.swap.outer hr hL hQ hP hB (fun z he => (hh z he).2) hz) hb'
    exact diameter_estimate hr S.hol hB'
      (fun _ hz hi => (hS.norm_real (mem_disk.mpr (hz.trans_lt hr)) hi).le)
      (fun _ hz => h.outer hr hL hP hQ hB (fun z he => (hh z he).1) hz) hb'
  have hn : N b ≤ L^2 := by
    have hp : 0 < N b := zero_lt_one.trans_le hB
    rw [Real.le_sqrt' hp,sq] at hs
    exact (le_of_mul_le_mul_right hs hp)
  exact ⟨hR.bounded hr' fun z hz => (hh z hz).1.trans hn,
    hS.bounded hr' fun z hz => (hh z hz).2.trans hn⟩

omit [Nonempty ι] in
private lemma Exchange.product_error (h : Exchange P Q R S) (h' : Exchange P' Q' R' S')
    (hr : 10 < r)
    (hP : P.BoundedBy 10 L) (hQ' : Q'.BoundedBy 10 L)
    (hQreal : Q.RealForm) (hQ'real : Q'.RealForm)
    (hp : P'.Within P 2 δ) (ht : Q'.Within Q 2 δ)
    (he : reciprocal 2 q z) :
    ‖R'.symbol S' q z - R.symbol S q z‖ ≤ 2 * L * δ := by
  have hr' : 2 < r := by linarith
  have hz : ‖z-1‖ ≤ 2 := by rw [he.2.2]; norm_num
  rw [h'.symbol_eq (he.left hr') (he.right (by norm_num) hr') he.1,
    h.symbol_eq (he.left hr') (he.right (by norm_num) hr') he.1]
  exact (mul_gap (hP q (he.2.1.le.trans (by norm_num))).1 (hQ' z (hz.trans (by norm_num))).2
    (hp q he.2.1.le) (ht.rev hQ'real hQreal hr' hz)).trans (le_of_eq (by ring))

/-- Control of one relative factor from both incoming errors. No
smallness condition is imposed on the error. -/
theorem Exchange.relative_error (h : Exchange P Q R S) (h' : Exchange P' Q' R' S')
    (hr : 10 < r) (hL : 1 ≤ L) (hd : 0 ≤ δ)
    (hP : P.BoundedBy 10 L) (hQ : Q.BoundedBy 10 L)
    (hP' : P'.BoundedBy 10 L) (hQ' : Q'.BoundedBy 10 L)
    (hQreal : Q.RealForm) (hQ'real : Q'.RealForm)
    (hR : R.RealForm) (hS : S.RealForm) (hR' : R'.RealForm) (hS' : S'.RealForm)
    (hp : P'.Within P 2 δ) (ht : Q'.Within Q 2 δ)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ' : σ < 2) (hq : ‖q-1‖ ≤ σ) :
    ‖S'.relative S q - 1‖ ≤ 8 / (2-σ) * L^5 * δ := by
  have hs := (h.apriori hr hR hS hL hP hQ).2
  have hv := (h'.apriori hr hR' hS' hL hP' hQ').1
  have hr' : 2 < r := by linarith
  have hl := zero_le_one.trans hL
  have he : ∀ x z, reciprocal 2 x z →
      ‖S'.relative S x - R'.relative R z‖ ≤ 2*L^5*δ := by
    intro x z hx
    have hz : ‖z-1‖ ≤ 2 := by rw [hx.2.2]; norm_num
    rw [symbol_sub (hx.left hr') (hx.right (by norm_num) hr')]
    apply (norm_mul_le _ _).trans
    calc
      _ ≤ L^2 * (2 * L * δ) * L^2 := mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (hv z hz).1
          (h.product_error h' hr hP hQ' hQreal hQ'real hp ht hx)
          (norm_nonneg _) (sq_nonneg _)))
        (hs x hx.2.1.le).2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hv' := cauchy_variation hσ hσ' hr' (S'.hol_relative S) (R'.hol_relative R) he hq
  rw [S'.relative_base S (by linarith)] at hv'
  exact hv'.trans (le_of_eq (by ring))

/-- Lipschitz bound for the matrix field at the common spectral
endpoint of the two paths. -/
theorem Exchange.field_lipschitz (h : Exchange P Q R S) (h' : Exchange P' Q' R' S')
    (hr : 10 < r) (hL : 1 ≤ L) (hd : 0 ≤ δ)
    (hP : P.BoundedBy 10 L) (hQ : Q.BoundedBy 10 L)
    (hP' : P'.BoundedBy 10 L) (hQ' : Q'.BoundedBy 10 L)
    (hPreal : P.RealForm) (hP'real : P'.RealForm)
    (hR : R.RealForm) (hS : S.RealForm) (hR' : R'.RealForm) (hS' : S'.RealForm)
    (hp : P'.Within P 2 δ) (ht : Q'.Within Q 2 δ) :
    ‖field P' R' - field P R‖ ≤ (8*L^5+1)*δ := by
  have hr' : 1 < r := by linarith
  have he : ‖(2:ℂ)-1‖ ≤ 1 := by rw [show (2:ℂ)-1 = 1 by norm_num,norm_one]
  have hv := h.swap.relative_error h'.swap hr hL hd hQ hP hQ' hP' hPreal hP'real
    hS hR hS' hR' ht hp le_rfl (by norm_num) he
  norm_num at hv
  have hl := zero_le_one.trans hL
  have hv' := R'.val_distance R (two_mem_disk hr') (by positivity) hv (hR.norm_two hr').le
  rw [mul_one] at hv'
  rw [add_mul,one_mul]
  exact field_estimate hr' hP'real hR (hp _ (he.trans (by norm_num))) hv'

end Frame
namespace Boundary

variable {n i j k l : ℕ} (D D' : Boundary n) (C : Clifford n)

/-- Different meshes and different target vertices may be compared
directly, without assuming the existence of a limiting factorization. -/
theorem compare (hr : 10 < r) (hL : 1 ≤ L) (hd : 0 ≤ δ)
    (ha : D.a.ShortTo r i) (hb : D.b.ShortTo r j)
    (ha' : D'.a.ShortTo r k) (hb' : D'.b.ShortTo r l)
    (hstart : D'.a.x 0 = D.a.x 0)
    (hP : (D.a.walk C i ha).BoundedBy 10 L) (hQ : (D.b.walk C j hb).BoundedBy 10 L)
    (hP' : (D'.a.walk C k ha').BoundedBy 10 L) (hQ' : (D'.b.walk C l hb').BoundedBy 10 L)
    (hp : (D'.a.walk C k ha').Within (D.a.walk C i ha) 2 δ)
    (ht : (D'.b.walk C l hb').Within (D.b.walk C j hb) 2 δ) :
    dist (D'.grid k l) (D.grid i j) ≤ (8*L^5+1)*δ := by
  have he := (D.exchange C ha hb).field_lipschitz (D'.exchange C ha' hb')
    hr hL hd hP hQ hP' hQ' (D.a.walk_real C _) (D'.a.walk_real C _)
    ((D.col i).walk_real C _) ((D.row j).walk_real C _)
    ((D'.col k).walk_real C _) ((D'.row l).walk_real C _) hp ht
  rw [← C.isometry.dist_eq,dist_eq_norm,D'.output C ha' hb',D.output C ha hb,hstart,← sub_mul]
  exact (norm_mul_le _ _).trans (by rwa [C.G_norm,D.a.unit,mul_one])

end Boundary

end Kpz.Profile.Sphere
