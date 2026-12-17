import Kpz.Yangian.RangeLimit
import Kpz.Yangian.MixedSlope

/-!
# Three coefficients for two distant spectral parameters

Use an inverse separation t. A quadratic row at x+1/t, multiplied
by t squared, tends to the identity. In an exchange the two highest
powers of x cancel. Its values at the two centers and its linear
coefficient at the first determine the resulting quadratic without
any division by t. The formula also applies to the adjoint equation.
-/

noncomputable section

open Filter Topology

open Kpz.LaxFamily

namespace Kpz.Yangian.Mixed

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

abbrev Coeff (F : Type*) := F × F × F

namespace Coeff

def atA (t x : ℝ) (c : Coeff F) :=
  c.1 + (x:ℂ) • c.2.2 + (x:ℂ)^2 • ((t:ℂ) • c.2.2 + (t:ℂ)^2 • (c.2.1 - c.1))

def atB (t x : ℝ) (c : Coeff F) :=
  c.2.1 + (x:ℂ) • (-c.2.2 - (2*(t:ℂ)) • (c.2.1 - c.1)) +
    (x:ℂ)^2 • ((t:ℂ) • c.2.2 + (t:ℂ)^2 • (c.2.1 - c.1))

lemma zero_A (x : ℝ) (c : Coeff F) : atA 0 x c = c.1 + (x:ℂ) • c.2.2 := by simp [atA]
lemma zero_B (x : ℝ) (c : Coeff F) : atB 0 x c = c.2.1 - (x:ℂ) • c.2.2 := by
  simp [atB,sub_eq_add_neg]
lemma nil_A (t x : ℝ) : atA t x (0 : Coeff F) = 0 := by simp [atA]
lemma nil_B (t x : ℝ) : atB t x (0 : Coeff F) = 0 := by simp [atB]

lemma ext {c d : Coeff F} (h : ∀ x, atA 0 x c = atA 0 x d)
    (g : ∀ x, atB 0 x c = atB 0 x d) : c = d := by
  have ha : c.1 = d.1 := by simpa only [zero_A,Complex.ofReal_zero,zero_smul,add_zero] using h 0
  have hb : c.2.1 = d.2.1 := by simpa only [zero_B,Complex.ofReal_zero,zero_smul,sub_zero] using g 0
  have hl : c.2.2 = d.2.2 := by
    simpa only [zero_A,Complex.ofReal_one,one_smul,ha,add_right_inj] using h 1
  exact Prod.ext ha (Prod.ext hb hl)

variable {α : Type}

lemma affine_A (c : Coeff (Mat α)) : Affine (fun x => atA 0 x c) := by
  intro x
  simp [zero_A]

lemma affine_B (c : Coeff (Mat α)) : Affine (fun x => atB 0 x c) := by
  intro x
  simp [zero_B,sub_eq_add_neg]

lemma opposed (c : Coeff F) :
    atA 0 1 c - atA 0 0 c + (atB 0 1 c - atB 0 0 c) = 0 := by
  simp [zero_A,zero_B,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]

section Limit

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {t : ℕ → ℝ} {z : ℕ → Coeff H} {c : Coeff H}

lemma limit_A (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun n => atA (t n) x (z n)) atTop (𝓝 (atA 0 x c)) :=
  (show Continuous (fun y : ℝ × Coeff H => atA y.1 x y.2) by unfold atA; fun_prop).continuousAt.tendsto.comp
    (ht.prodMk_nhds hz)

lemma limit_B (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun n => atB (t n) x (z n)) atTop (𝓝 (atB 0 x c)) :=
  (show Continuous (fun y : ℝ × Coeff H => atB y.1 x y.2) by unfold atB; fun_prop).continuousAt.tendsto.comp
    (ht.prodMk_nhds hz)

end Limit

variable {α : Type} [DecidableEq α] (A P B Q : Mat α)

def form (f : Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] F) (t : ℝ) : Coeff F :=
  (f A (1 + (t:ℂ) • Q + (t:ℂ)^2 • B),
   f (1 - (t:ℂ) • P + (t:ℂ)^2 • A) B,
   f P (1 + (t:ℂ) • Q + (t:ℂ)^2 • B) + f A ((2*(t:ℂ)) • 1 + (t:ℂ)^2 • Q))

def evaluate (x : ℝ) := A + (x:ℂ) • P + (x:ℂ)^2 • (1 : Mat α)

def far (t x : ℝ) :=
  (1 : Mat α) + (t:ℂ) • (P + (2*(x:ℂ)) • 1) + (t:ℂ)^2 • evaluate A P x

lemma far_shift (t x : ℝ) (ht : t ≠ 0) :
    far A P t x = (t:ℂ)^2 • evaluate A P (x+t⁻¹) := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  unfold far evaluate
  push_cast
  match_scalars <;> field_simp <;> ring

lemma formula_A (f : Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] F)
    (h₀ : f 1 1 = 0) (h₁ : f P 1 + f 1 Q = 0) (t x : ℝ) :
    atA t x (form A P B Q f t) = f (evaluate A P x) (far B Q t x) := by
  simp only [atA,form,evaluate,far,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,h₀,eq_neg_of_add_eq_zero_left h₁]
  module

lemma formula_B (f : Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] F)
    (h₀ : f 1 1 = 0) (h₁ : f P 1 + f 1 Q = 0) (t x : ℝ) :
    atB t x (form A P B Q f t) = f (far A P (-t) x) (evaluate B Q x) := by
  simp only [atB,form,evaluate,far,Complex.ofReal_neg,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,h₀,eq_neg_of_add_eq_zero_left h₁]
  module

def equations (f : E →ₗ[ℂ] Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] F) (t : ℝ) : E →ₗ[ℂ] Coeff F where
  toFun X := form A P B Q (f X) t
  map_add' X Y := by
    rw [map_add]
    simp only [form,LinearMap.add_apply,Prod.mk_add_mk]
    exact Prod.ext rfl (Prod.ext rfl (add_add_add_comm _ _ _ _))
  map_smul' c X := by
    simp only [form,map_smul,LinearMap.smul_apply,RingHom.id_apply,Prod.smul_mk,smul_add]

lemma polynomial (f : E →ₗ[ℂ] Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] F) :
    QuadraticFamily (equations A P B Q f) := by
  let L := equations A P B Q f
  refine ⟨(1/2:ℂ) • (L 1 - L (-1)),(1/2:ℂ) • (L 1 + L (-1)) - L 0,fun t X => ?_⟩
  apply Prod.ext
  · simp only [L,equations,form,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      LinearMap.sub_apply,LinearMap.add_apply,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,
      map_add,map_smul,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero]
    module
  apply Prod.ext <;>
    simp only [L,equations,form,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      LinearMap.sub_apply,LinearMap.add_apply,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,
      Prod.snd_add,Prod.smul_snd,Prod.snd_sub,map_add,map_sub,map_smul,
      Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero] <;> module

end Coeff
end Kpz.Yangian.Mixed
