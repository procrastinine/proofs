import Kpz.Profile.ScatterRatioLipschitz

/-!
# Divided differences of rational kernels

If a numerator and denominator have degree at most `n`, taking the
divided difference at a fixed point does not increase that bound.
Applying the polynomial estimate a second time controls the error of
interpolating a matrix coefficient between two nearby shifts.
-/

noncomputable section

open Set Polynomial

namespace Kpz.Profile.Scatter.LocalRatio

variable {I : Set ℝ} {m n : ℕ} {ε x y z B : ℝ} {f g : ℝ → ℂ}

lemma congr (h : LocalRatio I ε n f) (he : EqOn f g I) : LocalRatio I ε n g := by
  obtain ⟨D,P,hD,hP,hp⟩ := h
  exact ⟨D,P,hD,hP,fun t ht => by rw [← he ht,hp t ht]⟩

lemma sub (h : LocalRatio I ε m f) (k : LocalRatio I ε n g) :
    LocalRatio I ε (m+n) (fun t => f t-g t) := by
  obtain ⟨D,P,hD,hP,hp⟩ := h
  obtain ⟨E,Q,hE,hQ,hq⟩ := k
  exact ⟨_,_,hD.mul hE,(hP.mul hE.poly).sub (hD.poly.mul hQ),
    fun t ht => by simp only [hp t ht,hq t ht]; ring⟩

lemma const_mul (h : LocalRatio I ε n f) (c : ℂ) :
    LocalRatio I ε n (fun t => c*f t) := by
  obtain ⟨D,P,hD,hP,hp⟩ := h
  exact ⟨_,_,hD,hP.const_mul c,fun t ht => by simp only [hp t ht]; ring⟩

lemma divided (h : LocalRatio I ε n f) (hx : x ∈ I) :
    ∃ g, LocalRatio I ε n g ∧ ∀ t ∈ I, ((t-x:ℝ):ℂ)*g t = f t-f x := by
  obtain ⟨D,P,hD,hP,hp⟩ := h
  obtain ⟨p,hn,he⟩ := hP.sub (hD.poly.mul_const (f x))
  dsimp only at he
  have hr : p.IsRoot (x:ℂ) := by
    rw [IsRoot.def, he, hp x hx, sub_self]
  obtain ⟨q,hq,hdeg⟩ : ∃ q : ℂ[X], p = (X-C (x:ℂ))*q ∧ q.natDegree ≤ n := by
    by_cases h0 : p = 0
    · exact ⟨0,by simp [h0],by simp⟩
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hr
    exact ⟨q,hq,(natDegree_le_of_dvd ⟨_,hq.trans (mul_comm _ _)⟩ h0).trans hn⟩
  refine ⟨fun t => q.eval (t:ℂ)/D t, ⟨D,fun t => q.eval (t:ℂ),hD,⟨q,hdeg,fun _ => rfl⟩,?_⟩,?_⟩
  · exact fun t ht => (mul_div_cancel₀ _ (hD.ne t ht)).symm
  intro t ht
  have hh := he t
  rw [hq,eval_mul,eval_sub,eval_X,eval_C,hp t ht] at hh
  dsimp only
  rw [Complex.ofReal_sub,← mul_div_assoc,hh]
  exact (div_eq_iff (hD.ne t ht)).mpr (by ring)

theorem secant (h : LocalRatio (Ioo (-1) 1) ε n f) (hu : ε ≤ 1)
    (hb : ∀ t ∈ Ioo (-1:ℝ) 1, ‖f t‖ ≤ B) (hx : x ∈ Ico (0:ℝ) 1)
    (hw : x+2*window n ε < 1) (hy : x < y) (hz : y ≤ z) (hs : z-x ≤ window n ε) :
    ‖f y-f x-(((y-x)/(z-x):ℝ):ℂ)*(f z-f x)‖ ≤
      1156*B*((n:ℝ)+1)^8*(y-x)*(z-x)/ε^2 := by
  have hε : 0 < ε := by
    obtain ⟨_,_,hD,_,_⟩ := h
    exact hD.pos
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb x hx')
  obtain ⟨g,hg,he⟩ := h.divided hx'
  have hY : y ∈ Icc y (y+window n ε) := ⟨le_rfl,by linarith⟩
  have hZ : z ∈ Icc y (y+window n ε) := ⟨hz,by linarith⟩
  have hI : Icc y (y+window n ε) ⊆ Ioo (-1:ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.1,hx.1],by linarith [ht.2]⟩
  have hBound (t : ℝ) (ht : t ∈ Icc y (y+window n ε)) :
      ‖g t‖ ≤ 34*B*((n:ℝ)+1)^4/ε := by
    have ht' : t ∈ Ico (0:ℝ) 1 := ⟨by linarith [hx.1,ht.1],(hI ht).2⟩
    have htx : 0 < t-x := by linarith [ht.1]
    apply le_of_mul_le_mul_left _ htx
    have hL := h.lipschitz hu hb ht' hx
    rw [← he t (hI ht),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos htx] at hL
    exact hL.trans_eq (by ring)
  have hL := hg.short_on hI (by ring) hBound hY hZ
  have hzx : ((z-x:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show z-x ≠ 0 by linarith)
  have hxy : 0 < y-x := by linarith
  have hs' : f y-f x-(((y-x)/(z-x):ℝ):ℂ)*(f z-f x) = ((y-x:ℝ):ℂ)*(g y-g z) := by
    rw [← he y (hI hY),← he z (hI hZ),Complex.ofReal_div]
    field_simp
  rw [hs',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxy]
  calc
    _ ≤ (y-x) * (34*(34*B*((n:ℝ)+1)^4/ε)*((n:ℝ)+1)^4*|y-z|/ε) :=
      mul_le_mul_of_nonneg_left hL hxy.le
    _ = 1156*B*((n:ℝ)+1)^8*(y-x)*|y-z|/ε^2 := by ring
    _ ≤ _ := by
      have hs'' : |y-z| ≤ z-x := by rw [abs_le]; constructor <;> linarith
      gcongr

end Kpz.Profile.Scatter.LocalRatio
