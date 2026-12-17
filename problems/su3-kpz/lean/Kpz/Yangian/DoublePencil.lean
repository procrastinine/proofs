import Kpz.Yangian.QuadraticPencil

/-!
# A pair of quadratic parameters on the diagonal

When two rapidity differences grow in a fixed ratio, two quadratic
rows occur simultaneously. Introducing two extra unknowns keeps the
linear equations quadratic, even if there are infinitely many tests.
-/

noncomputable section

open Filter LinearMap

namespace Kpz.Yangian

variable {E F G : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]

def QuadCurve (f : ℝ → F) : Prop :=
  ∃ a b, ∀ t : ℝ, f t = f 0 + (t:ℂ) • a + (t:ℂ)^2 • b

namespace QuadCurve

variable {f : ℝ → F}

lemma eval (h : QuadCurve f) (t : ℝ) :
    f t = f 0 + (t:ℂ) • ((2:ℂ)⁻¹ • (f 1 - f (-1))) +
    (t:ℂ)^2 • ((2:ℂ)⁻¹ • (f 1 + f (-1)) - f 0) := by
  obtain ⟨a,b,he⟩ := h
  rw [he t, he 1, he (-1)]
  simp only [Complex.ofReal_one,Complex.ofReal_neg]
  module

lemma map (h : QuadCurve f) (L : F →ₗ[ℂ] G) :
    QuadCurve (fun t => L (f t)) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨L a,L b,fun t => by dsimp only; rw [he t,map_add,map_add,map_smul,map_smul]⟩

lemma const (c : F) : QuadCurve (fun _ => c) := ⟨0,0,by intros; simp⟩

lemma prod {g : ℝ → G} (h : QuadCurve f) (k : QuadCurve g) :
    QuadCurve (fun t => (f t,g t)) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  exact ⟨(a,c),(b,d),fun t => Prod.ext (ha t) (hc t)⟩

lemma pi {ι : Type*} {g : ℝ → ι → F} (h : ∀ i, QuadCurve (fun t => g t i)) :
    QuadCurve g := by
  unfold QuadCurve at h
  choose a b h using h
  exact ⟨a,b,fun t => funext fun i => h i t⟩

lemma of_apply {D : ℝ → E →ₗ[ℂ] F} (h : ∀ x, QuadCurve (fun t => D t x)) :
    QuadraticFamily D := by
  refine ⟨(2:ℂ)⁻¹ • (D 1-D (-1)),(2:ℂ)⁻¹ • (D 1+D (-1))-D 0,fun t x => ?_⟩
  exact (h x).eval t

end QuadCurve

namespace QuadraticFamily

variable {D : ℝ → E →ₗ[ℂ] F}

lemma apply (h : QuadraticFamily D) (x : E) : QuadCurve (fun t => D t x) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨a x,b x,fun t => he t x⟩

lemma add {D' : ℝ → E →ₗ[ℂ] F} (h : QuadraticFamily D) (h' : QuadraticFamily D') :
    QuadraticFamily (fun t => D t + D' t) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨u,v,hf⟩ := h'
  refine ⟨a+u,b+v,fun t x => ?_⟩
  simp only [LinearMap.add_apply,he t,hf t,smul_add]
  abel

lemma scale (h : QuadraticFamily D) (c : ℂ) :
    QuadraticFamily (fun t => c • D t) := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨c • a,c • b,fun t x => ?_⟩
  simp only [LinearMap.smul_apply,he t]
  module

private def block (A B C : ℝ → E →ₗ[ℂ] F) (t : ℝ) :
    (E × E × E) →ₗ[ℂ] (F × E × E) :=
  let x := LinearMap.fst ℂ E (E × E)
  let y := (LinearMap.fst ℂ E E).comp (LinearMap.snd ℂ E (E × E))
  let z := (LinearMap.snd ℂ E E).comp (LinearMap.snd ℂ E (E × E))
  ((A t).comp x + (B t).comp y + (C t).comp z).prod
    ((y - (t:ℂ) • x).prod (z - (t:ℂ)^2 • x))

private lemma block_family {A B C : ℝ → E →ₗ[ℂ] F} (a : QuadraticFamily A)
    (b : QuadraticFamily B) (c : QuadraticFamily C) : QuadraticFamily (block A B C) := by
  unfold block
  dsimp only
  refine (((a.precomp _).add (b.precomp _)).add (c.precomp _)).prod (prod ?_ ?_)
  · refine ⟨-(LinearMap.fst ℂ E (E × E)),0,fun t x => ?_⟩
    simp [sub_eq_add_neg]
  · refine ⟨0,-(LinearMap.fst ℂ E (E × E)),fun t x => ?_⟩
    simp [sub_eq_add_neg]

private lemma block_injective (A B C : ℝ → E →ₗ[ℂ] F) (t : ℝ) :
    Function.Injective (block A B C t) ↔
    Function.Injective (A t + (t:ℂ) • B t + (t:ℂ)^2 • C t) := by
  rw [← ker_eq_bot, ← ker_eq_bot,ker_eq_bot',ker_eq_bot']
  constructor
  · intro h x hx
    have he := h (x,(t:ℂ) • x,(t:ℂ)^2 • x)
    refine congrArg Prod.fst (he (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · change A t x + B t ((t:ℂ) • x) + C t ((t:ℂ)^2 • x) = 0
      rw [map_smul,map_smul]
      exact hx
    · exact sub_self _
    · exact sub_self _
  · rintro h ⟨x,y,z⟩ he
    have h₁ : A t x + B t y + C t z = 0 := congrArg Prod.fst he
    have h₂ : y = (t:ℂ) • x := sub_eq_zero.mp (congrArg (fun r => r.2.1) he)
    have h₃ : z = (t:ℂ)^2 • x := sub_eq_zero.mp (congrArg (fun r => r.2.2) he)
    subst y z
    rw [map_smul,map_smul] at h₁
    have hx := h x h₁
    rw [hx,smul_zero,smul_zero]
    rfl

theorem diagonal [FiniteDimensional ℂ E] {U : ℝ → ℝ → E →ₗ[ℂ] F}
    (h : ∀ p, QuadraticFamily (U p)) (k : ∀ q, QuadraticFamily (fun p => U p q))
    (hi : Function.Injective (U 0 0)) :
    ∀ᶠ t : ℝ in cofinite, Function.Injective (U t t) := by
  let A := fun t => U t 0
  let B := fun t => (2:ℂ)⁻¹ • (U t 1-U t (-1))
  let C := fun t => (2:ℂ)⁻¹ • (U t 1+U t (-1))-U t 0
  have hb : QuadraticFamily B := by
    simpa only [B,sub_eq_add_neg,neg_one_smul] using
      ((k 1).add ((k (-1)).scale (-1))).scale ((2:ℂ)⁻¹)
  have hc : QuadraticFamily C := by
    simpa only [C,sub_eq_add_neg,neg_one_smul] using
      (((k 1).add (k (-1))).scale ((2:ℂ)⁻¹)).add ((k 0).scale (-1))
  have he (t : ℝ) : U t t = A t + (t:ℂ) • B t + (t:ℂ)^2 • C t :=
    LinearMap.ext fun x => ((h t).apply x).eval t
  have e := he 0
  rw [e] at hi
  have hL := (block_injective A B C 0).mpr hi
  filter_upwards [(block_family (k 0) hb hc).cofinite_injective 0 hL] with t ht
  rw [he]
  exact (block_injective A B C t).mp ht

end QuadraticFamily
end Kpz.Yangian
