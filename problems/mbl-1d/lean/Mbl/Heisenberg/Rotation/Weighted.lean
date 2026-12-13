module

public import Mbl.Heisenberg.Rotation.Positions
public import Mbl.Intervals.Weights

/-!
# Weighted secants

A change in the input fields is measured with exponentially decreasing
weights in the direction of the list. At a maximally displaced row the
bare gap sees only earlier pivots besides its own. Shorter diagonal
corrections can also see later pivots, but their Lipschitz constants
decay faster than the weights.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals Real

private lemma sum_dist {α : Type*} {s : Finset α} {f : α → ℝ}
    (a : α → ℕ) (ha : ∀ i ∈ s, 1 ≤ a i) (hi : Set.InjOn a s)
    {u : ℝ} (hu : 0 ≤ u) (hf : ∀ i ∈ s, f i ≤ exp (-(a i : ℝ))*u) :
    ∑ i ∈ s, f i ≤ u := by
  have hz : 0 ∉ s.image a := by
    intro h
    obtain ⟨i,hm,he⟩ := mem_image.mp h
    have := ha i hm
    omega
  have hsum : ∑ k ∈ s.image a, exp (-(k : ℝ)) ≤ 1 := by
    simpa using unit_sum (B := 1) le_rfl _ hz
  rw [sum_image hi] at hsum
  exact (sum_le_sum hf).trans (by rw [← sum_mul]; exact mul_le_of_le_one_left hu hsum)

private lemma sum_pairs {α : Type*} {s : Finset α} {f : α → ℝ}
    (a c : α → ℕ) (ha : ∀ i ∈ s, 1 ≤ a i) (hc : ∀ i ∈ s, 1 ≤ c i)
    (hi : Set.InjOn (fun i => (a i,c i)) s)
    {u : ℝ} (hu : 0 ≤ u) (hf : ∀ i ∈ s, f i ≤ exp (-(a i : ℝ))*exp (-(c i : ℝ))*u) :
    ∑ i ∈ s, f i ≤ u := by
  let g (z : ℕ × ℕ) := exp (-(z.1 : ℝ))*exp (-(z.2 : ℝ))*u
  have hs : (s.image fun i => (a i,c i)) ⊆ s.image a ×ˢ s.image c := by
    intro z hz
    obtain ⟨i,hm,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hm,mem_image_of_mem _ hm⟩
  refine (sum_le_sum_of_injOn (g := g) _ hi hs hf (fun z _ _ => by unfold g; positivity)).trans ?_
  rw [sum_product]
  have help (d : α → ℕ) (hd : ∀ i ∈ s, 1 ≤ d i) : ∑ k ∈ s.image d, exp (-(k : ℝ)) ≤ 1 := by
    have hz : 0 ∉ s.image d := by
      intro h
      obtain ⟨i,hm,he⟩ := mem_image.mp h
      have := hd i hm
      omega
    simpa using unit_sum (B := 1) le_rfl _ hz
  unfold g
  simp only [← sum_mul,← sum_mul_sum]
  exact mul_le_of_le_one_left hu ((mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    (exp_pos _).le) (help a ha)).trans (help c hc))

variable {b : Grid} {u : List (Key b)} {d : Data b} {F : Corrections b} {K : ℝ}
  {p : Positions u} {ϖ : Fin u.length → ℤ} {t : Finset (Fin u.length)}
  {i : Fin u.length} {x y : Sample}

namespace Positions

def weight (p : Positions u) (K : ℝ) (i : Fin u.length) := exp (-8*K*p.pos i)

lemma weight_pos (p : Positions u) (K : ℝ) (i : Fin u.length) : 0 < p.weight K i := exp_pos _

/-- This row has largest weighted field displacement. -/
def Maximal (p : Positions u) (K : ℝ) (ϖ : Fin u.length → ℤ) (t : Finset (Fin u.length))
    (x y : Sample) (i : Fin u.length) : Prop :=
  ∀ j ∈ t, p.weight K j * |x (ϖ j)-y (ϖ j)| ≤ p.weight K i * |x (ϖ i)-y (ϖ i)|

lemma Maximal.bound (hm : p.Maximal K ϖ t x y i) {j : Fin u.length} (hj : j ∈ t) :
    |x (ϖ j)-y (ϖ j)| ≤ exp (8*K*((p.pos j:ℝ)-p.pos i)) * |x (ϖ i)-y (ϖ i)| := by
  apply (mul_le_mul_iff_right₀ (p.weight_pos K j)).mp
  rw [← mul_assoc,weight,← exp_add,show -8*K*p.pos j+8*K*((p.pos j:ℝ)-p.pos i) =
    -8*K*p.pos i by ring]
  exact hm j hj

lemma Maximal.bare (hm : p.Maximal K ϖ t x y i) (hk : 1 ≤ K) (hn : p.Near ϖ t)
    (he : Pivots.agree ϖ t x y) :
    exp K * ∑ q ∈ (b.span ((u.get i).span.lo-2*R) ((u.get i).span.hi+2*R)).erase (ϖ i),
      |x q-y q| ≤ exp (-6*K) * |x (ϖ i)-y (ϖ i)| := by
  let U := (b.span ((u.get i).span.lo-2*R) ((u.get i).span.hi+2*R)).erase (ϖ i)
  let s := t.filter fun j => j < i
  let V := s.image ϖ
  have hsub : ∑ q ∈ U, |x q-y q| ≤ ∑ q ∈ V, |x q-y q| := by
    have hh : ∑ q ∈ U ∩ V, |x q-y q| = ∑ q ∈ U, |x q-y q| := by
      refine sum_subset inter_subset_left ?_
      intro q hq hz
      have hnone : q ∉ t.image ϖ := by
        intro hh
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
        exact hz (mem_inter.mpr ⟨hq,mem_image_of_mem _ (mem_filter.mpr ⟨hj,hn.earlier hj hq⟩)⟩)
      rw [he q hnone,sub_self,abs_zero]
    rw [← hh]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hsub (exp_pos K).le).trans ?_
  unfold V
  rw [sum_image (hn.injective.mono (filter_subset _ _)),mul_sum]
  let a (j : Fin u.length) := (p.pos i-p.pos j).toNat
  have hlt (j : Fin u.length) (hj : j ∈ s) := p.strict (mem_filter.mp hj).2
  have ha (j : Fin u.length) (hj : j ∈ s) : 1 ≤ a j := by
    have := hlt j hj
    unfold a
    omega
  have hi : Set.InjOn a s := by
    intro j hj k hk heq
    have h₁ := hlt j hj
    have h₂ := hlt k hk
    apply p.strict.injective
    unfold a at heq
    omega
  refine sum_dist a ha hi (by positivity) ?_
  intro j hj
  refine (mul_le_mul_of_nonneg_left (hm.bound (mem_filter.mp hj).1) (exp_pos K).le).trans ?_
  rw [← mul_assoc,← exp_add,← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hd : (a j : ℝ) = (p.pos i : ℝ)-p.pos j := by
    have h : (a j : ℤ) = p.pos i - p.pos j := Int.toNat_of_nonneg (sub_nonneg.mpr (hlt j hj).le)
    exact_mod_cast h
  have h₁ : (1:ℝ) ≤ a j := by exact_mod_cast ha j hj
  rw [exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h₁)]

lemma Maximal.local_bound (hm : p.Maximal K ϖ t x y i) (hk : 1 ≤ K) (hn : p.Near ϖ t)
    (he : Pivots.agree ϖ t x y) (J : Span) :
    ∀ z ∈ J.sites b, |x z-y z| ≤
      exp (8*K*((finish p.dir J : ℝ)+R-p.pos i)) * |x (ϖ i)-y (ϖ i)| := by
  intro z hz
  by_cases h : z ∈ t.image ϖ
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have h₁ := (start_finish (Span.mem_cells.mpr (Span.mem_sites.mp hz).2) p.dir).2
    have h₂ := (hn.bounds hj).1
    have h₃ : (p.pos j : ℝ) ≤ (finish p.dir J : ℝ) + R := by
      exact_mod_cast (show p.pos j ≤ finish p.dir J + R by omega)
    exact (hm.bound hj).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub h₃ le_rfl)
        (by linarith))) (abs_nonneg _))
  rw [he z h,sub_self,abs_zero]
  positivity

lemma Maximal.corrections (hm : p.Maximal K ϖ t x y i) (hk : 1 ≤ K) (hn : p.Near ϖ t)
    (he : Pivots.agree ϖ t x y) (hf : F.Local)
    (hr : ∀ J ∈ Span.shorter b (u.get i).span (u.get i).r, F.Regular K J x y) :
    |∑ J ∈ Span.shorter b (u.get i).span (u.get i).r,
      ((u.get i).delta F J x - (u.get i).delta F J y)| ≤
      2 * exp (-6*K) * |x (ϖ i)-y (ϖ i)| := by
  let v := Span.shorter b (u.get i).span (u.get i).r
  let s := v.filter fun J => start p.dir J ≤ p.pos i
  let f (J : Span) := (u.get i).delta F J x - (u.get i).delta F J y
  have hs : ∑ J ∈ s, f J = ∑ J ∈ v, f J := by
    refine sum_subset (filter_subset _ _) ?_
    intro J hJ hj
    have hv := (Span.mem_shorter.mp hJ).1
    have hz : ∀ k ∈ (u.get i).change, k ∉ J.cells := by
      intro k hk h
      exact hj (mem_filter.mpr ⟨hJ,(start_finish h p.dir).1.trans (p.last i k hk)⟩)
    unfold f
    rw [Key.delta_zero hf hv hz,Key.delta_zero hf hv hz,sub_self]
  change |∑ J ∈ v, f J| ≤ _
  rw [← hs]
  let a (J : Span) := (p.pos i-start p.dir J+1).toNat
  have hv (J : Span) (hJ : J ∈ s) := (Span.mem_shorter.mp (mem_filter.mp hJ).1).1
  have hl (J : Span) (hJ : J ∈ s) := (mem_filter.mp hJ).2
  have ha (J : Span) (hJ : J ∈ s) : 1 ≤ a J := by
    have := hl J hJ
    unfold a
    omega
  have hi : Set.InjOn (fun J => (J.len,a J)) s := by
    intro J hJ L hL heq
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj heq
    have h₁ := hl J hJ
    have h₂ := hl L hL
    have h₃ := start_len (hv J hJ) p.dir
    have h₄ := start_len (hv L hL) p.dir
    unfold a at he₂
    have hs₁ : start p.dir J = start p.dir L := by omega
    have hf₁ : finish p.dir J = finish p.dir L := by omega
    cases h : p.dir <;> simp [h,start,finish] at hs₁ hf₁ <;> ext <;> omega
  refine (abs_sum_le_sum_abs _ _).trans (sum_pairs Span.len a
    (fun J hJ => (hv J hJ).len_pos) ha hi (by positivity) ?_)
  intro J hJ
  let vJ := exp (8*K*((finish p.dir J : ℝ)+R-p.pos i)) * |x (ϖ i)-y (ϖ i)|
  have hbound := hr J (mem_filter.mp hJ).1 vJ (by unfold vJ; positivity)
    (hm.local_bound hk hn he J)
  have he₁ : f J = (F J x (u.get i).s - F J y (u.get i).s) -
      (F J x (u.get i).t - F J y (u.get i).t) := by unfold f Key.delta; ring
  rw [he₁]
  refine (abs_sub _ _).trans ((add_le_add (hbound _) (hbound _)).trans ?_)
  have hd : (a J : ℤ) = p.pos i-start p.dir J+1 :=
    Int.toNat_of_nonneg (by have := hl J hJ; omega)
  have hd' : (finish p.dir J : ℝ)+R-p.pos i = J.len+(R:ℝ)-a J := by
    have := start_len (hv J hJ) p.dir
    exact_mod_cast (show finish p.dir J + R - p.pos i = (J.len:ℤ)+R-a J by omega)
  have hJ₁ : (1:ℝ) ≤ J.len := by exact_mod_cast (hv J hJ).len_pos
  have hJ₂ : (1:ℝ) ≤ a J := by exact_mod_cast ha J hJ
  have hpow : exp (-400*K*J.len) * exp (8*K*((finish p.dir J : ℝ)+R-p.pos i)) ≤
      exp (-(J.len:ℝ))* exp (-(a J:ℝ)) * exp (-6*K) := by
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp,hd']
    norm_num [R]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hJ₁),
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hJ₂)]
  unfold vJ
  linarith [mul_le_mul_of_nonneg_right hpow (abs_nonneg (x (ϖ i)-y (ϖ i)))]

/-- Input from the local preparation after a chart has been fixed. -/
def Secant (d : Data b) (g : Key b) (K : ℝ) (z : ℤ) (x y : Sample) : Prop :=
  exp (-K) * |x z-y z| ≤ |d.gap g.s g.t x - d.gap g.s g.t y| +
    exp K * ∑ q ∈ (b.span (g.span.lo-2*R) (g.span.hi+2*R)).erase z, |x q-y q|

lemma Maximal.inverse (hm : p.Maximal K ϖ t x y i) (hk : 1 ≤ K) (hn : p.Near ϖ t)
    (he : Pivots.agree ϖ t x y) (hf : F.Local)
    (hr : ∀ J ∈ Span.shorter b (u.get i).span (u.get i).r, F.Regular K J x y)
    (hs : Secant d (u.get i) K (ϖ i) x y) :
    |x (ϖ i)-y (ϖ i)| ≤ 2*exp K * |(u.get i).value d F x - (u.get i).value d F y| := by
  let g := u.get i
  let c := ∑ J ∈ Span.shorter b g.span g.r, (g.delta F J x - g.delta F J y)
  have hc : |c| ≤ 2 * exp (-6*K) * |x (ϖ i)-y (ϖ i)| := hm.corrections hk hn he hf hr
  have hh : exp (-K) * |x (ϖ i)-y (ϖ i)| ≤
      |d.gap g.s g.t x - d.gap g.s g.t y| + exp (-6*K) * |x (ϖ i)-y (ϖ i)| :=
    hs.trans (add_le_add_right (hm.bare hk hn he) _)
  have ht : |d.gap g.s g.t x - d.gap g.s g.t y| ≤
      |g.value d F x - g.value d F y| + |c| := by
    refine le_trans (le_of_eq ?_) (abs_sub _ _)
    unfold Key.value c
    rw [sum_sub_distrib]
    congr 1
    ring
  have hsmall : 6*exp (-6*K) ≤ exp (-K) := by
    calc
      _ ≤ exp (5*K) * exp (-6*K) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (5*K)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hh' : exp (-K) * |x (ϖ i)-y (ϖ i)| ≤ 2 * |g.value d F x - g.value d F y| := by
    linarith [mul_le_mul_of_nonneg_right hsmall (abs_nonneg (x (ϖ i)-y (ϖ i)))]
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos K)] at hh'
  exact hh'.trans_eq (by unfold g; ring)

theorem inverse {s : Finset (Fin u.length)} {D : Set Sample}
    (hk : 1 ≤ K) (hn : p.Near ϖ s) (hf : F.Local)
    (hD : ∀ x ∈ D, ∀ y ∈ D, Pivots.agree ϖ s x y → ∀ i ∈ s,
      Secant d (u.get i) K (ϖ i) x y ∧
        ∀ J ∈ Span.shorter b (u.get i).span (u.get i).r, F.Regular K J x y) :
    Pivots.InverseOn ϖ (p.weight K) (fun i => (u.get i).value d F) (2 * exp K) s D := by
  intro t ht x hx y hy he i hi
  obtain ⟨j,hj,hmax⟩ := t.exists_max_image (fun k =>
    p.weight K k * |x (ϖ k) - y (ϖ k)|) ⟨i,hi⟩
  have ham : Pivots.agree ϖ s x y := fun q hq => he q fun h => hq (image_subset_image ht h)
  obtain ⟨hsec,hreg⟩ := hD x hx y hy ham j (ht hj)
  have hstep := Maximal.inverse hmax hk (fun k h => hn k (ht h)) he hf hreg hsec
  refine ⟨j,hj,(hmax i hi).trans ?_⟩
  rw [mul_left_comm (2 * exp K)]
  exact mul_le_mul_of_nonneg_left hstep (p.weight_pos K j).le

end Positions

end Mbl.Heisenberg.Rotation
