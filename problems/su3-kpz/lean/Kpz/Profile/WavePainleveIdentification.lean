module

public import Kpz.Profile.WavePainleveDeterminant
public import Kpz.Profile.WavePainleveIntegral

/-!
# Uniqueness of the normalized heights for both reference laws
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve


lemma normalized_primitive {u v w : ℝ → ℝ} {l : Filter ℝ} [NeBot l] {c : ℝ}
    (hu : ∀ x, HasDerivAt u (w x) x) (hv : ∀ x, HasDerivAt v (w x) x)
    (h : Tendsto u l (𝓝 c)) (k : Tendsto v l (𝓝 c)) : u = v := by
  have he (x : ℝ) : HasDerivAt (fun t => u t-v t) 0 x := by
    exact ((hu x).sub (hv x)).congr_deriv (sub_self _)
  funext x
  have ht := h.sub k
  rw [sub_self] at ht
  rw [← sub_eq_zero]
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (.of_forall (flat he x))) ht

theorem Lax.unique {U V S T q v : ℝ → ℝ} {y : ℝ}
    (h : Lax q y U V) (k : Lax q y S T) (hq : HastingsMcLeod q v) : U = S ∧ V = T := by
  have hd (x : ℝ) : HasDerivAt (fun u => (U u*V u)/(S u*T u)) 0 x := by
    refine ((h.product x).div (k.product x) (k.product_pos hq x).ne').congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    linear_combination q x*(U x*S x-V x*T x) * h.determinant k hq x
  have hp (s : ℝ) : U s*V s = S s*T s := by
    have ht := h.normal.div k.normal one_ne_zero
    rw [div_one] at ht
    exact (div_eq_one_iff_eq (k.product_pos hq s).ne').mp (tendsto_nhds_unique
      (tendsto_const_nhds.congr' (.of_forall (flat hd s))) ht)
  have hu (s : ℝ) : U s = S s := by
    have hT := pos_of_mul_pos_right (k.product_pos hq s) (k.left s)
    apply (sq_eq_sq₀ (h.left s) (k.left s)).mp
    apply mul_right_cancel₀ hT.ne'
    linear_combination U s * h.determinant k hq s + S s * hp s
  refine ⟨funext hu,funext fun s => ?_⟩
  apply mul_left_cancel₀ (pos_of_mul_pos_left (h.product_pos hq s) (h.right s)).ne'
  rw [hp,hu]

theorem Weight.unique {H F K P q : ℝ → ℝ} {b : ℝ}
    (h : Weight q b H F) (k : Weight q b K P) : H = K ∧ F = P := by
  have he := normalized_primitive (w:=fun s => -b*q s^2) h.first k.first
    h.logLimit k.logLimit
  subst K
  refine ⟨rfl,funext (fun x => ?_)⟩
  have ht := ((h.normal.sub k.normal).pow 2)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0)] at ht
  have hp : (F x-P x)^2 ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop x] with t hu
    apply growing (f:=fun s => (F s-P s)^2) hu
    intro y _
    have hd : HasDerivAt (fun s => (F s-P s)^2) (2*H y*(F y-P y)^2) y := by
      refine (((h.second y).sub (k.second y)).pow 2).congr_deriv ?_
      norm_num
      ring
    have hh := h.positive y
    exact ⟨_,hd,by positivity⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hp.antisymm (sq_nonneg _)))

/-- For fixed weight and offset the boundary conditions determine the
value of the integral, including the two normalizations at infinity. -/
theorem ReferenceIntegral.unique {b y a c : ℝ}
    (h : ReferenceIntegral b y a) (k : ReferenceIntegral b y c) : a = c := by
  obtain ⟨q,v,H,F,U,V,G,I,hq,hw,hl,hg,hi⟩ := h
  obtain ⟨r,w,K,P,S,T,M,N,hr,hp,hs,hm,hn⟩ := k
  obtain rfl := hq.unique hr
  obtain ⟨rfl,rfl⟩ := hw.unique hp
  obtain ⟨rfl,rfl⟩ := hl.unique hs hq
  obtain rfl := normalized_primitive (w:=fun s => U s*V s) hg.first hm.first hg.left hm.left
  obtain rfl := normalized_primitive (w:=fun s => F s*G s) hi.first hn.first hi.left hn.left
  exact tendsto_nhds_unique hi.right hn.right

end Kpz.Profile.Painleve

