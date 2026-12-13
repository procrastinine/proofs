import Gacs.ScoreTree
import Gacs.Diagonal

/-!
# Passing a diagonal exponential bound through a circuit

At a cut, each leaf has a real score on the basis labels. At an operation,
clearing the affected tests leaves a quantity conserved by every matrix entry.
The operation's reference never increases a score. We propagate a bound using
a charge on each leaf for this operation.
-/

open Real Gacs.Hybrid

noncomputable section

namespace Gacs.Smooth

variable {ι κ : Type*}

namespace Form

variable (f : Form ι)

def potential (s : ℝ) (z : ι → ℝ) := exp (s * f.val z)

def price (s : ℝ) (z : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  (f.potential s z * s) • f.slope z

theorem lower {s : ℝ} (hs : 0 < s) (z y : ι → ℝ) :
    f.price s z (y-z) ≤ f.potential s y - f.potential s z := by
  have ha := mul_le_mul_of_nonneg_left (f.tangent z y) hs.le
  have hb := mul_le_mul_of_nonneg_left
    (show 1 + s*f.slope z (y-z) ≤ exp (s*(f.val y - f.val z)) by
      linarith [Real.add_one_le_exp (s*(f.val y-f.val z))]) (exp_pos (s*f.val z)).le
  rw [← exp_add, show s*f.val z+s*(f.val y-f.val z) = s*f.val y by ring] at hb
  simp only [price, LinearMap.smul_apply, smul_eq_mul, potential]
  linarith

theorem Pays.reduce {f : Form ι} {t s : ℝ} (hs : 0 < s) (ht : s ≤ t)
    {d D : ι → ℝ} (h : f.Pays t d D) : f.Pays s d D := by
  intro z
  have ht' := hs.trans_le ht
  have hv := (div_le_one ht').mpr ht
  have hr := convexOn_exp.2 (Set.mem_univ (t * (f.val (z+d) - f.val z)))
    (Set.mem_univ 0) (div_nonneg hs.le ht'.le) (sub_nonneg.mpr hv)
    (show s/t + (1-s/t) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hr
  rw [← mul_assoc, div_mul_cancel₀ _ ht'.ne'] at hr
  have hi := mul_le_mul_of_nonneg_left (h z) (div_nonneg hs.le ht'.le)
  rw [mul_add, ← mul_assoc (s/t) t, div_mul_cancel₀ _ ht'.ne'] at hi
  linarith

theorem upper {s : ℝ} {d D : ι → ℝ} (h : f.Pays s d D) (z : ι → ℝ) :
    f.potential s (z+d) - f.potential s z ≤ f.price s z D := by
  have hh := mul_le_mul_of_nonneg_left (h z) (exp_pos (s*f.val z)).le
  rw [← exp_add, show s*f.val z+s*(f.val (z+d)-f.val z) = s*f.val (z+d) by ring] at hh
  simp only [price, LinearMap.smul_apply, smul_eq_mul, potential]
  linarith

theorem Local.price_mono {f : Form ι} {F : Finset ι} (hl : f.Local F)
    {s : ℝ} (hs : 0 < s) (z d a : ι → ℝ) (h : ∀ i ∈ F, d i ≤ a i) :
    f.price s z d ≤ f.price s z a := by
  simp only [price, LinearMap.smul_apply, smul_eq_mul, potential]
  exact mul_le_mul_of_nonneg_left (hl.mono z d a h) (by positivity)

theorem Local.increasing {f : Form ι} {F : Finset ι} (hl : f.Local F)
    {s : ℝ} (hs : 0 < s) {z y : ι → ℝ} (h : ∀ i ∈ F, z i ≤ y i) :
    f.potential s z ≤ f.potential s y := by
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hs.le
  exact sub_nonpos.mp (hl.inc y z 0 fun i hi => sub_nonpos.mpr (h i hi))

theorem Local.clearing {f : Form ι} {F : Finset ι} (hl : f.Local F)
    {s : ℝ} (hs : 0 < s) {z m d : ι → ℝ} (h : ∀ i ∈ F, z i - m i ≤ d i) :
    f.potential s z - f.potential s m ≤ f.price s z d := by
  have ha := f.lower hs z m
  have hb := hl.price_mono hs z (z-m) d h
  rw [map_sub] at ha hb
  linarith

end Form

/-- The two scores differ by what is cleared on the support of the current gate. -/
def Gap (F : Finset ι) (d z m : ι → ℝ) :=
  ∀ i ∈ F, m i ≤ z i ∧ z i - m i ≤ d i

theorem Gap.offset {F : Finset ι} {d z m : ι → ℝ} (h : Gap F d z m) (v : ι → ℝ) :
    Gap F d (z+v) (m+v) := by
  intro i hi
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  exact ⟨add_le_add_left (h i hi).1 _, (h i hi).2⟩

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Charge for one gate. -/
def payment (d D : ι → ℝ) (u w : ℝ) : ι → ℝ := u • d + w • (d+D)

theorem one_gate (c : Circuit (Ket Ω)) (o : ℕ) (v : Ket Ω)
    (f : Form ι) (F : Finset ι) (hl : f.Local F) {s : ℝ} (hs : 0 < s)
    (d D : ι → ℝ) (hD : f.Pays s d D)
    (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : (c.cost o:ℝ)^2 * (1+u) ≤ w*u)
    (x y a b : Ω → ι → ℝ)
    (hx : ∀ i, Gap F d (x i) (a i)) (hy : ∀ j, Gap F d (y j) (b j))
    (ha : ∀ i j, Entry (c.actual o) i j → b j = a i)
    (hb : ∀ i j, Entry (c.ideal o) i j → b j = a i ∧ ∀ k ∈ F, y j k ≤ x i k) :
    score (c.actual o v) (fun j => f.potential s (y j)) ≤
      score v (fun i => f.potential s (x i + payment d D u w)) := by
  let M := fun i => f.potential s (x i + d)
  let m := fun i => f.potential s (a i)
  have hm (i) : m i ≤ f.potential s (x i) :=
    hl.increasing hs fun k hk => (hx i k hk).1
  have hp (i) : f.potential s (x i) ≤ M i := by
    apply hl.increasing hs
    intro k hk
    have h₀ := hx i k hk
    simp only [Pi.add_apply]
    linarith [h₀.1, h₀.2]
  have hq (i j) (e : b j = a i) : f.potential s (y j) - f.potential s (b j) ≤ M i - m i := by
    rw [e]
    refine sub_le_sub ?_ le_rfl
    apply hl.increasing hs
    intro k hk
    have h₁ := (hy j k hk).2
    rw [e] at h₁
    simp only [Pi.add_apply]
    linarith [(hx i k hk).1]
  refine (c.compare o v (fun i => f.potential s (x i)) (fun j => f.potential s (y j)) m
    (fun j => f.potential s (b j)) (fun i => M i - m i)
    (fun _ => (exp_pos _).le) hm
    (fun j => hl.increasing hs fun k hk => (hy j k hk).1)
    (fun i => sub_nonneg.mpr ((hm i).trans (hp i)))
    (fun i j h => ⟨by rw [ha i j h], hq i j (ha i j h)⟩)
    (fun i j h => ⟨by rw [(hb i j h).1], hl.increasing hs (hb i j h).2,
      hq i j (hb i j h).1⟩)
    u w hu hw huw).trans (score_mono ?_)
  intro i
  have hh : f.potential s (x i) - m i ≤ f.price s (x i) d :=
    hl.clearing hs fun k hk => (hx i k hk).2
  have hg : M i - m i ≤ f.price s (x i) (d+D) := by
    rw [map_add]
    unfold M
    linarith [f.upper hD (x i)]
  have he := f.lower hs (x i) (x i + payment d D u w)
  rw [add_sub_cancel_left, payment, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  unfold payment
  linarith [mul_le_mul_of_nonneg_left hh hu, mul_le_mul_of_nonneg_left hg hw]

end Gacs.Smooth
