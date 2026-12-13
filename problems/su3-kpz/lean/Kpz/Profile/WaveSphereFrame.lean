module

public import Kpz.Profile.WaveSphereFactor
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Uniqueness and stability of normalized holomorphic matrix factors

The error between two decompositions can be measured using a relative
matrix on each side. Their difference is a product containing the error
between the two prescribed matrix functions. Estimates on two circles
control these relative errors on smaller disks, with constants depending
only on the first decomposition.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {r ρ σ δ L : ℝ} {q z : ℂ}

/-- A pair of holomorphic functions that are inverse to one another on
the spectral disk. The forward function is normalized at zero. -/
structure Frame (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) where
  val : ℂ → Mat ι
  rev : ℂ → Mat ι
  hol : Hol r val
  hol_rev : Hol r rev
  base : val 0 = 1
  left : ∀ q ∈ disk r, rev q * val q = 1

namespace Frame

variable (A B : Frame ι r)

lemma right (hq : q ∈ disk r) : A.val q * A.rev q = 1 :=
  mul_eq_one_comm.mp (A.left q hq)

lemma inverse (hq : q ∈ disk r) : (A.val q)⁻¹ = A.rev q :=
  Matrix.inv_eq_left_inv (A.left q hq)

lemma rev_base (hr : 1 < r) : A.rev 0 = 1 := by
  simpa only [A.base,mul_one] using A.left _ (zero_mem_disk hr)

def trivial (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) : Frame ι r where
  val _ := 1
  rev _ := 1
  hol _ _ := differentiableAt_const _
  hol_rev _ _ := differentiableAt_const _
  base := rfl
  left _ _ := one_mul _

def product : Frame ι r where
  val q := A.val q * B.val q
  rev q := B.rev q * A.rev q
  hol _ h := (A.hol _ h).mul (B.hol _ h)
  hol_rev _ h := (B.hol_rev _ h).mul (A.hol_rev _ h)
  base := by rw [A.base,B.base,one_mul]
  left q h := by rw [mul_assoc,← mul_assoc (A.rev q),A.left q h,one_mul,B.left q h]

def RealForm := ∀ q ∈ disk r, (A.val (conj q))ᴴ = A.rev q

def Special := ∀ q ∈ disk r, (A.val q).det = 1

lemma real_product (hA : A.RealForm) (hB : B.RealForm) : (A.product B).RealForm := by
  intro q hq
  change (A.val (conj q) * B.val (conj q))ᴴ = B.rev q * A.rev q
  rw [conjTranspose_mul,hA _ hq,hB _ hq]

lemma special_product (hA : A.Special) (hB : B.Special) : (A.product B).Special := by
  intro q hq
  change (A.val q * B.val q).det = 1
  rw [det_mul,hA _ hq,hB _ hq,one_mul]

/-- Ordered product of inverse exterior factor and interior factor. -/
def symbol (q z : ℂ) := A.rev z * B.val q

def relative (q : ℂ) := A.val q * B.rev q

lemma hol_relative : Hol r (A.relative B) :=
  fun _ h => (A.hol _ h).mul (B.hol_rev _ h)

lemma relative_base (hr : 1 < r) : A.relative B 0 = 1 := by
  rw [relative,A.base,B.rev_base hr,one_mul]

lemma relative_mul (hq : q ∈ disk r) : A.relative B q * B.val q = A.val q := by
  rw [relative,mul_assoc,B.left _ hq,mul_one]

variable {R S R' S' : Frame ι r}

lemma symbol_sub (hq : q ∈ disk r) (hz : z ∈ disk r) :
    S'.relative S q - R'.relative R z =
      R'.val z * (R'.symbol S' q z - R.symbol S q z) * S.rev q := by
  rw [symbol,symbol,mul_sub,sub_mul,← mul_assoc,R'.right hz,one_mul,
    mul_assoc, mul_assoc (R.rev z),S.right hq,mul_one,relative,relative]

lemma relative_eq (hq : q ∈ disk r) (hz : z ∈ disk r)
    (h : R'.symbol S' q z = R.symbol S q z) :
    S'.relative S q = R'.relative R z := by
  rw [← sub_eq_zero,symbol_sub hq hz,h,sub_self,mul_zero,zero_mul]

/-- The reciprocal symbol is obtained by exchanging both factors and
spectral parameters. -/
lemma symbol_swap (hq : q ∈ disk r) (hz : z ∈ disk r) :
    (A.symbol B q z)⁻¹ = B.symbol A z q := by
  apply Matrix.inv_eq_left_inv
  rw [symbol,symbol,mul_assoc,← mul_assoc (A.val z),A.right hz,one_mul,B.left _ hq]

lemma eq_of_relative (hq : q ∈ disk r) (h : A.relative B q = 1) :
    A.val q = B.val q := by
  rw [← A.relative_mul B hq,h,one_mul]

/-- A normalized decomposition on the overlap is uniquely determined. -/
theorem unique (hr : 1 < r)
    (h : ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z →
      R'.symbol S' q z = R.symbol S q z) :
    EqOn R'.val R.val (disk r) ∧ EqOn S'.val S.val (disk r) := by
  have he : ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z →
      S'.relative S q = R'.relative R z :=
    fun _ _ hq hz hqz => relative_eq hq hz (h _ _ hq hz hqz)
  constructor
  · intro z hz
    exact R'.eq_of_relative R hz ((constant_of_glue hr (R'.hol_relative R)
      (S'.hol_relative S) (fun z q hz hq hqz =>
        (he _ _ hq hz (by rw [mul_comm,add_comm,hqz])).symm) hz).trans (R'.relative_base R hr))
  intro q hq
  exact S'.eq_of_relative S hq ((constant_of_glue hr (S'.hol_relative S)
    (R'.hol_relative R) he hq).trans (S'.relative_base S hr))

/-- Uniform bounds on a smaller closed disk. -/
def BoundedBy (ρ L : ℝ) :=
  ∀ q : ℂ, ‖q-1‖ ≤ ρ → ‖A.val q‖ ≤ L ∧ ‖A.rev q‖ ≤ L

lemma bounded (hr : ρ < r) : ∃ L : ℝ, 1 ≤ L ∧ A.BoundedBy ρ L := by
  have hsub : Metric.closedBall (1:ℂ) ρ ⊆ disk r := Metric.closedBall_subset_ball hr
  obtain ⟨L,hL⟩ := (isCompact_closedBall (1:ℂ) ρ).bddAbove_image
    (((A.hol.continuousOn.mono hsub).norm).sup (A.hol_rev.continuousOn.mono hsub).norm)
  refine ⟨max 1 L,le_max_left _ _,fun q hq => ?_⟩
  have hh : max ‖A.val q‖ ‖A.rev q‖ ≤ L :=
    hL ⟨q,by rwa [Metric.mem_closedBall,dist_eq_norm],rfl⟩
  exact max_le_iff.mp (hh.trans (le_max_right _ _))

lemma BoundedBy.mono {A : Frame ι r} {L' : ℝ} (h : A.BoundedBy ρ L)
    (hl : L ≤ L') : A.BoundedBy ρ L' :=
  fun q hq => ⟨(h q hq).1.trans hl,(h q hq).2.trans hl⟩

lemma norm_relative (hρ : 1 < ρ) (hr : ρ < r) (hd : 0 ≤ δ) (hL : 0 ≤ L)
    (hR : R.BoundedBy ρ L) (hS : S.BoundedBy ρ L)
    (h : reciprocal ρ q z)
    (he : ‖R'.symbol S' q z - R.symbol S q z‖ ≤ δ) :
    ‖S'.relative S q - R'.relative R z‖ ≤ δ * L^2 * ‖R'.relative R z‖ := by
  have hx : ‖z-1‖ ≤ ρ := by
    rw [h.2.2]
    exact ((inv_lt_one_of_one_lt₀ hρ).trans hρ).le
  have hh : ‖R'.val z‖ ≤ ‖R'.relative R z‖ * L := by
    rw [← R'.relative_mul R (h.right hρ hr)]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hR _ hx).1 (norm_nonneg _))
  rw [symbol_sub (h.left hr) (h.right hρ hr)]
  refine (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hh he (norm_nonneg _) (by positivity)))
    (hS q h.2.1.le).2 (norm_nonneg _) (by positivity) |>.trans ?_)
  exact le_of_eq (by ring)

lemma val_distance (hq : q ∈ disk r) (hd : 0 ≤ δ) (h : ‖A.relative B q - 1‖ ≤ δ)
    (hb : ‖B.val q‖ ≤ L) : ‖A.val q - B.val q‖ ≤ δ * L := by
  rw [← show (A.relative B q - 1) * B.val q = A.val q - B.val q by
    rw [sub_mul,A.relative_mul B hq,one_mul]]
  exact (norm_mul_le _ _).trans (mul_le_mul h hb (norm_nonneg _) hd)

def mirror (hr : 1 < r) : Frame ι r where
  val q := (A.rev (conj q))ᴴ
  rev q := (A.val (conj q))ᴴ
  hol _ h := differentiableAt_star_conj_iff.mpr (A.hol_rev _ (conj_mem_disk h))
  hol_rev _ h := differentiableAt_star_conj_iff.mpr (A.hol _ (conj_mem_disk h))
  base := by rw [map_zero,A.rev_base hr,conjTranspose_one]
  left _ h := by rw [← conjTranspose_mul,A.left _ (conj_mem_disk h),conjTranspose_one]

lemma symbol_reverse (hA : A.RealForm) (hB : B.RealForm) (hq : q ∈ disk r) (hz : z ∈ disk r) :
    B.symbol A z q = (A.symbol B (conj q) (conj z))ᴴ := by
  rw [symbol,symbol,conjTranspose_mul,hB _ hq,← hA _ (conj_mem_disk hz)]
  simp

lemma real_of_mirror (hr : 1 < r) (h : EqOn (A.mirror hr).val A.val (disk r)) : A.RealForm := by
  intro q hq
  have he : (A.rev (conj (conj q)))ᴴ = A.val (conj q) := h (conj_mem_disk hq)
  rw [← he]
  simp

/-- The reality identity for the prescribed symbol forces the same
identity on both normalized factors. -/
theorem real_of_symbol (hr : 1 < r)
    (h : ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z →
      (R.symbol S (conj q) (conj z))ᴴ * R.symbol S q z = 1) : R.RealForm ∧ S.RealForm := by
  have he : ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z →
      (R.mirror hr).symbol (S.mirror hr) q z = R.symbol S q z := by
    intro q z hq hz hqz
    have he := h (conj q) (conj z) (conj_mem_disk hq) (conj_mem_disk hz)
      (by rw [← map_mul,← map_add,hqz])
    simp only [starRingEnd_apply,star_star] at he
    have hf : (R.symbol S (conj q) (conj z))⁻¹ = (R.symbol S q z)ᴴ :=
      Matrix.inv_eq_left_inv he
    rw [R.symbol_swap S (conj_mem_disk hq) (conj_mem_disk hz)] at hf
    change (R.val (conj z))ᴴ * (S.rev (conj q))ᴴ = R.symbol S q z
    rw [← conjTranspose_mul,← symbol,hf,conjTranspose_conjTranspose]
  obtain ⟨hR,hS⟩ := unique hr he
  exact ⟨R.real_of_mirror hr hR,S.real_of_mirror hr hS⟩

lemma hol_det : Hol r (fun q => (A.val q).det) := by
  intro q hq
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro p _
  refine (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd ?_)
  intro i _
  exact (Matrix.entryLinearMap ℂ ℂ (p i) i).toContinuousLinearMap.differentiableAt.comp
    q (A.hol q hq)

/-- Unimodularity is also inherited by the factors. -/
theorem special_of_symbol (hr : 1 < r)
    (h : ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z →
      (R.symbol S q z).det = 1) : R.Special ∧ S.Special := by
  have he : ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z →
      (R.val z).det = (S.val q).det := by
    intro q z hq hz hqz
    calc
      _ = (R.val z).det * (R.symbol S q z).det := by rw [h q z hq hz hqz,mul_one]
      _ = _ := by rw [← det_mul,symbol,← mul_assoc,R.right hz,one_mul]
  constructor
  · intro z hz
    have hh := constant_of_glue hr R.hol_det S.hol_det
      (fun z q hz hq hqz => he _ _ hq hz (by rw [mul_comm,add_comm,hqz])) hz
    simpa only [R.base,det_one] using hh
  intro q hq
  have hh := constant_of_glue hr S.hol_det R.hol_det
    (fun q z hq hz hqz => (he _ _ hq hz hqz).symm) hq
  simpa only [S.base,det_one] using hh

variable [Nonempty ι]

/-- Two decompositions close on reciprocal circles are close throughout
both smaller disks. No bound on the perturbed factors is assumed. -/
theorem stability (hσ : 1 ≤ σ) (hρ : σ < ρ) (hr : ρ < r)
    (hd : 0 ≤ δ) (hL : 0 ≤ L) (hs : 4 * (ρ / (ρ-σ)) * (δ * L^2) ≤ 1)
    (hR : R.BoundedBy ρ L) (hS : S.BoundedBy ρ L)
    (h₁ : ∀ q z, reciprocal ρ q z → ‖R'.symbol S' q z - R.symbol S q z‖ ≤ δ)
    (h₂ : ∀ z q, reciprocal ρ z q → ‖S'.symbol R' z q - S.symbol R z q‖ ≤ δ)
    (hq : ‖q-1‖ ≤ σ) :
    ‖R'.val q-R.val q‖ ≤ 4 * (ρ / (ρ-σ)) * δ * L^3 ∧
    ‖S'.val q-S.val q‖ ≤ 4 * (ρ / (ρ-σ)) * δ * L^3 := by
  have hp := hσ.trans_lt hρ
  have hr' := hp.trans hr
  obtain ⟨hU,hV⟩ := split_bound hσ hρ hr (S'.hol_relative S) (R'.hol_relative R)
    (S'.relative_base S hr') (R'.relative_base R hr') (by positivity) hs
    (fun q z h => norm_relative hp hr hd hL hR hS h (h₁ q z h))
    (fun z q h => norm_relative hp hr hd hL hS hR h (h₂ z q h)) hq
  have hq' : q ∈ disk r := mem_disk.mpr ((hq.trans_lt hρ).trans hr)
  have ht : 0 ≤ 4 * (ρ / (ρ-σ)) * (δ * L^2) := by
    have := sub_pos.mpr hρ
    have : 0 < ρ := by linarith
    positivity
  rw [show 4 * (ρ / (ρ-σ)) * δ * L^3 = 4 * (ρ / (ρ-σ)) * (δ * L^2) * L by ring]
  exact ⟨R'.val_distance R hq' ht hV (hR _ (hq.trans hρ.le)).1,
    S'.val_distance S hq' ht hU (hS _ (hq.trans hρ.le)).1⟩

/-- Equality of the two ways of multiplying along a rectangle. -/
def Exchange (P Q R S : Frame ι r) :=
  ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z →
    R.val z * P.val q = S.val q * Q.val z

variable {P Q P' Q' : Frame ι r}

omit [Nonempty ι] in
lemma Exchange.swap (h : Exchange P Q R S) : Exchange Q P S R :=
  fun q z hq hz hqz => (h _ _ hz hq (by rw [mul_comm,add_comm,hqz])).symm

omit [Nonempty ι] in
lemma Exchange.symbol_eq (h : Exchange P Q R S) (hq : q ∈ disk r)
    (hz : z ∈ disk r) (he : q*z = q+z) :
    R.symbol S q z = P.val q * Q.rev z := by
  have ht := congrArg (fun X => R.rev z * X * Q.rev z) (h q z hq hz he)
  rw [← mul_assoc,R.left z hz,one_mul,mul_assoc,mul_assoc,Q.right hz,mul_one] at ht
  exact ht.symm

omit [Nonempty ι] in
theorem Exchange.unique (h : Exchange P Q R S) (h' : Exchange P Q R' S') (hr : 1 < r) :
    EqOn R'.val R.val (disk r) ∧ EqOn S'.val S.val (disk r) :=
  Frame.unique hr fun _ _ hq hz he =>
    (h'.symbol_eq hq hz he).trans (h.symbol_eq hq hz he).symm

def Within (ρ ε : ℝ) := ∀ q : ℂ, ‖q-1‖ ≤ ρ → ‖A.val q-B.val q‖ ≤ ε

omit [Nonempty ι] in
lemma Within.rev {A B : Frame ι r} (h : A.Within B ρ δ) (hA : A.RealForm) (hB : B.RealForm)
    (hr : ρ < r) (hq : ‖q-1‖ ≤ ρ) : ‖A.rev q-B.rev q‖ ≤ δ := by
  have he := mem_disk.mpr (hq.trans_lt hr)
  have hc : ‖conj q-1‖ ≤ ρ := by simpa only [map_sub,map_one,Complex.norm_conj] using
    (show ‖conj (q-1)‖ ≤ ρ by rwa [Complex.norm_conj])
  rw [← hA _ he,← hB _ he,← conjTranspose_sub,← Matrix.star_eq_conjTranspose,norm_star]
  exact h _ hc

omit [Nonempty ι] in
lemma mul_gap {A B A' B' : Mat ι} {a b ε η : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B'‖ ≤ b) (he : ‖A'-A‖ ≤ ε) (hh : ‖B'-B‖ ≤ η) :
    ‖A' * B' - A * B‖ ≤ ε * b + a * η := by
  rw [show A' * B' - A * B = (A'-A) * B' + A * (B'-B) by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul he hb (norm_nonneg _) ((norm_nonneg _).trans he)))
    ((norm_mul_le _ _).trans (mul_le_mul ha hh (norm_nonneg _) ((norm_nonneg _).trans ha))))

omit [Nonempty ι] in
private lemma Exchange.jump (h : Exchange P Q R S) (h' : Exchange P' Q' R' S')
    (hρ : 1 < ρ) (hr : ρ < r) (hd' : δ ≤ 1) (hL : 1 ≤ L)
    (hP : P.BoundedBy ρ L) (hQ : Q.BoundedBy ρ L)
    (hrQ : Q.RealForm) (hrQ' : Q'.RealForm)
    (hp : P'.Within P ρ δ) (ht : Q'.Within Q ρ δ) (he : reciprocal ρ q z) :
    ‖R'.symbol S' q z - R.symbol S q z‖ ≤ 3 * L * δ := by
  have hq := he.left hr
  have hz := he.right hρ hr
  have hm : ‖z-1‖ ≤ ρ := by
    rw [he.2.2]
    exact ((inv_lt_one_of_one_lt₀ hρ).trans hρ).le
  have hn := ht.rev hrQ' hrQ hr hm
  have hv : ‖Q'.rev z‖ ≤ 2 * L := by
    linarith [norm_sub_norm_le (Q'.rev z) (Q.rev z),(hQ z hm).2]
  rw [h'.symbol_eq hq hz he.1,h.symbol_eq hq hz he.1]
  exact (mul_gap (hP _ he.2.1.le).1 hv (hp _ he.2.1.le) hn).trans (le_of_eq (by ring))

/-- Uniform perturbations of the two incoming paths control the outgoing
paths on a smaller spectral disk. The input inverses are controlled
by the same error through reality. -/
theorem Exchange.stability (h : Exchange P Q R S) (h' : Exchange P' Q' R' S')
    (hσ : 1 ≤ σ) (hρ : σ < ρ) (hr : ρ < r) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hL : 1 ≤ L) (hs : 12 * (ρ / (ρ-σ)) * L^3 * δ ≤ 1)
    (hP : P.BoundedBy ρ L) (hQ : Q.BoundedBy ρ L)
    (hR : R.BoundedBy ρ L) (hS : S.BoundedBy ρ L)
    (hrP : P.RealForm) (hrQ : Q.RealForm) (hrP' : P'.RealForm) (hrQ' : Q'.RealForm)
    (hp : P'.Within P ρ δ) (ht : Q'.Within Q ρ δ) :
    R'.Within R σ (12 * (ρ / (ρ-σ)) * L^4 * δ) ∧
      S'.Within S σ (12 * (ρ / (ρ-σ)) * L^4 * δ) := by
  have hs' : 4 * (ρ / (ρ-σ)) * (3*L*δ * L^2) ≤ 1 := by
    convert hs using 1
    ring
  have hh := fun (q : ℂ) (hq : ‖q-1‖ ≤ σ) =>
    Frame.stability hσ hρ hr (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hL)) hd)
      (zero_le_one.trans hL) hs' hR hS
      (fun _ _ he => h.jump h' (hσ.trans_lt hρ) hr hd' hL hP hQ hrQ hrQ' hp ht he)
      (fun _ _ he => h.swap.jump h'.swap (hσ.trans_lt hρ) hr hd' hL hQ hP hrP hrP' ht hp he)
      hq
  rw [show 12 * (ρ / (ρ-σ)) * L^4 * δ = 4 * (ρ / (ρ-σ)) * (3 * L * δ) * L^3 by ring]
  exact ⟨fun q hq => (hh q hq).1,fun q hq => (hh q hq).2⟩

theorem RealForm.norm_real {A : Frame ι r} (ha : A.RealForm) (hq : q ∈ disk r)
    (hi : q.im = 0) : ‖A.val q‖ = 1 := by
  have he := ha q hq
  rw [Complex.conj_eq_iff_im.mpr hi] at he
  have hn := CStarRing.norm_star_mul_self (x := A.val q)
  rw [Matrix.star_eq_conjTranspose,he,A.left _ hq,norm_one,← sq] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [← hn,one_pow])

theorem RealForm.norm_two {A : Frame ι r} (ha : A.RealForm) (hr : 1 < r) :
    ‖A.val 2‖ = 1 :=
  ha.norm_real (two_mem_disk hr) (by norm_num)

def field (P R : Frame ι r) := R.val 2 * P.val 2

theorem field_estimate (hr : 1 < r) (hP' : P'.RealForm) (hR : R.RealForm)
    (hp : ‖P'.val 2 - P.val 2‖ ≤ δ) (ht : ‖R'.val 2 - R.val 2‖ ≤ L) :
    ‖field P' R' - field P R‖ ≤ L + δ := by
  simpa only [field,mul_one,one_mul] using
    mul_gap (hR.norm_two hr).le (hP'.norm_two hr).le ht hp

end Frame
end Kpz.Profile.Sphere
