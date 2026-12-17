import Kpz.Yangian.TripleSimple

/-!
# Three distinct velocities with a common shift

For all but finitely many common scales, a product of three monic
quadratic rows has scalar commutant on the registers, provided the
separate rows have this property jointly. This also allows a velocity
of zero.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

open Kpz.Profile.Cut


namespace Triple

section Curves

variable {f : ℝ → Mat α}

lemma curve_left (h : QuadCurve f) (C : Mat α) : QuadCurve (fun u => C * f u) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨C*a,C*b,fun u => by
    dsimp only
    rw [he u,mul_add,mul_add,mul_smul_comm,mul_smul_comm]⟩

lemma curve_right (h : QuadCurve f) (C : Mat α) : QuadCurve (fun u => f u * C) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨a*C,b*C,fun u => by
    dsimp only
    rw [he u,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc]⟩

def far (f : ℝ → Mat α) (x v u : ℝ) :=
  if u = 0 then 1 else ((u / v : ℝ) : ℂ)^2 • f (x + v*u⁻¹)

omit [Fintype α] in
lemma far_curve (h : Monic f) (x : ℝ) {v : ℝ} (hv : v ≠ 0) : QuadCurve (far f x v) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨(v:ℂ)⁻¹ • (P + (2*(x:ℂ)) • 1), ((v:ℂ)⁻¹)^2 • f x, fun t => ?_⟩
  by_cases ht : t = 0
  · simp [ht]
  rw [far,ite_eq_right ht,far,ite_eq_left rfl]
  rw [show v*t⁻¹ = (t/v)⁻¹ by rw [inv_div,div_eq_mul_inv]]
  have he (y : ℝ) : f y = Coeff.evaluate (f 0) P y := hP y
  rw [he (x+_), ← Coeff.far_shift _ _ _ _ (div_ne_zero ht hv),Coeff.far,
    ← he x,Complex.ofReal_div,div_eq_mul_inv,mul_pow,smul_smul,smul_smul]

def centers (A B C : ℝ → Mat α) (r s t p q : ℝ) : ℝ ⊕ ℝ ⊕ ℝ → Mat α
  | .inl x => A x * far B x (s-r) p * far C x (t-r) q
  | .inr (.inl x) => far A x (r-s) p * B x * far C x (t-s) q
  | .inr (.inr x) => far A x (r-t) p * far B x (s-t) q * C x

variable {A B C : ℝ → Mat α} {r s t : ℝ}

lemma second_curve (hb : Monic B) (hc : Monic C) (hrt : r ≠ t) (hst : s ≠ t)
    (i) (p : ℝ) : QuadCurve (fun q => centers A B C r s t p q i) := by
  rcases i with x|x|x
  · exact curve_left (far_curve hc x (sub_ne_zero.mpr hrt.symm)) _
  · exact curve_left (far_curve hc x (sub_ne_zero.mpr hst.symm)) _
  · exact curve_right (curve_left (far_curve hb x (sub_ne_zero.mpr hst)) _) _

lemma first_curve (ha : Monic A) (hb : Monic B) (hrs : r ≠ s) (hrt : r ≠ t)
    (i) (q : ℝ) : QuadCurve (fun p => centers A B C r s t p q i) := by
  rcases i with x|x|x
  · exact curve_right (curve_left (far_curve hb x (sub_ne_zero.mpr hrs.symm)) _) _
  · exact curve_right (curve_right (far_curve ha x (sub_ne_zero.mpr hrs)) _) _
  · exact curve_right (curve_right (far_curve ha x (sub_ne_zero.mpr hrt)) _) _

lemma centers_comm {u : ℝ} (hu : u ≠ 0) {X : Mat α}
    (h : ∀ z, Commute X (A (u*r+z) * B (u*s+z) * C (u*t+z))) :
    ∀ i, Commute X (centers A B C r s t u⁻¹ u⁻¹ i) := by
  have hn := inv_ne_zero hu
  have hd (v w x : ℝ) : x + (v-w) * u = u*v + (x-u*w) := by ring
  have he (v x : ℝ) : u*v + (x-u*v) = x := by ring
  rintro (x|x|x)
  · specialize h (x-u*r)
    rw [he] at h
    simp only [centers,far,ite_eq_right hn,inv_inv,hd,mul_smul_comm,smul_mul_assoc]
    exact (h.smul_right _).smul_right _
  · specialize h (x-u*s)
    rw [he] at h
    simp only [centers,far,ite_eq_right hn,inv_inv,hd,mul_smul_comm,smul_mul_assoc]
    exact (h.smul_right _).smul_right _
  · specialize h (x-u*t)
    rw [he] at h
    simp only [centers,far,ite_eq_right hn,inv_inv,hd,mul_smul_comm,smul_mul_assoc]
    exact (h.smul_right _).smul_right _

end Curves

variable [Nonempty α] {A B C : ℝ → PairM α δ} {r s t : ℝ}

theorem scalar (ha : Monic A) (hb : Monic B) (hc : Monic C)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hs : ∀ X : Mat α, (∀ i, Commute (auxHom α δ X) (A i)) →
      (∀ i, Commute (auxHom α δ X) (B i)) →
      (∀ i, Commute (auxHom α δ X) (C i)) → ∃ z : ℂ, X = z • 1) :
    ∀ᶠ u : ℝ in cofinite, ∀ X : Mat α,
      (∀ z, Commute (auxHom α δ X) (A (u*r+z) * B (u*s+z) * C (u*t+z))) →
      ∃ z : ℂ, X = z • 1 := by
  have hg := generic (D:=centers A B C r s t)
    (second_curve hb hc hrt hst) (first_curve ha hb hrs hrt) (by
      intro X h
      apply hs
      · exact fun x => by simpa [centers,far] using h (.inl x)
      · exact fun x => by simpa [centers,far] using h (.inr (.inl x))
      · exact fun x => by simpa [centers,far] using h (.inr (.inr x)))
  have hn : ∀ᶠ u : ℝ in cofinite, u ≠ 0 := by
    apply mem_cofinite.mpr
    simp
  filter_upwards [hn,(show Function.Injective (fun u : ℝ => u⁻¹) from inv_injective).tendsto_cofinite.eventually hg]
    with u hu h
  exact fun X hx => h X (centers_comm hu hx)

end Triple
end Kpz.Yangian.Mixed
