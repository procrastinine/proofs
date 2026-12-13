module

public import Squeezing.WaveLocalizationVolterra

@[expose] public section

/-!
# Summable influence and the commutator error of a field
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

open DiffuseSpin (Schur)
variable {ι : Type*} [Fintype ι]
variable {G D H : ℝ → ι → ι → ℝ}
variable {B M K P T t : ℝ}

theorem schur_add {A B : ι → ι → ℝ} (h : Schur A M) (g : Schur B P) :
    Schur (fun i j => A i j+B i j) (M+P) := by
  refine ⟨add_nonneg h.positive g.positive,fun i j => add_nonneg (h.nonneg i j) (g.nonneg i j),
    ?_,?_⟩
  · intro i
    rw [sum_add_distrib]
    exact add_le_add (h.row _) (g.row _)
  intro j
  rw [sum_add_distrib]
  exact add_le_add (h.column _) (g.column _)

theorem schur_mul {A : ι → ι → ℝ} (h : Schur A M) (hc : 0 ≤ K) :
    Schur (fun i j => K*A i j) (K*M) :=
  schur_bound h hc (fun i j => mul_nonneg hc (h.nonneg i j)) (fun _ _ => le_rfl)

theorem schur_smaller {A B : ι → ι → ℝ} (h : Schur A M)
    (hn : ∀ i j, 0 ≤ B i j) (he : ∀ i j, B i j ≤ A i j) : Schur B M :=
  ⟨h.positive,hn,fun i => (sum_le_sum (fun j _ => he i j)).trans (h.row i),
    fun j => (sum_le_sum (fun i _ => he i j)).trans (h.column j)⟩

theorem schur_absorb (hd : regular D) (hn : ∀ u ∈ Set.Icc 0 T, ∀ i j, 0 ≤ D u i j)
    (hb : 0 ≤ B) (hstep : ∀ b, 0 ≤ b → (∀ u ∈ Set.Icc 0 T, Schur (D u) b) →
      ∀ u ∈ Set.Icc 0 T, Schur (D u) (B+b/2)) :
    ∀ u ∈ Set.Icc 0 T, Schur (D u) (2*B) := by
  let f (u : ℝ) (i : ι) := max (∑ j, D u i j) (∑ j, D u j i)
  let h (p : Set.Icc (0:ℝ) T × ι) := f p.1 p.2
  have hf (i) : Continuous (fun u => f u i) :=
    (continuous_finsetSum _ (fun j _ => hd i j)).max (continuous_finsetSum _ (fun j _ => hd j i))
  have hp (p) : 0 ≤ h p :=
    le_max_of_le_left (sum_nonneg fun j _ => hn _ p.1.property p.2 j)
  have hc (b) (hpos : 0 ≤ b) (hall : ∀ p, h p ≤ b) (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      Schur (D u) b :=
    ⟨hpos,hn u hu,fun i => (max_le_iff.mp (hall (⟨u,hu⟩,i))).1,
      fun i => (max_le_iff.mp (hall (⟨u,hu⟩,i))).2⟩
  apply hc _ (mul_nonneg (by norm_num) hb)
  apply absorb h hp (finite_bound f hf T)
  intro b hpos hall p
  have ht := hstep b hpos (hc b hpos hall) _ p.1.property
  exact max_le (ht.row p.2) (ht.column p.2)

theorem schur_response (hg : regular G) (hd : regular D)
    (hp : 0 ≤ P) (hb : 0 ≤ B) (hk : 0 ≤ K) (hsmall : K*T*P ≤ 1/2)
    (hn : ∀ u ∈ Set.Icc 0 T, ∀ i j, 0 ≤ D u i j)
    (hG : ∀ u ∈ Set.Icc 0 T, Schur (G u) P)
    (hH : ∀ u ∈ Set.Icc 0 T, Schur (H u) B)
    (h : ∀ u ∈ Set.Icc 0 T, ∀ i j, D u i j ≤ H u i j+K*accumulate G D u i j) :
    ∀ u ∈ Set.Icc 0 T, Schur (D u) (2*B) := by
  apply schur_absorb hd hn hb
  intro b hb' hall u hu
  have hh := schur_accumulate hg hd hu hp hb' hG hall
  apply (schur_smaller (schur_add (hH u hu) (schur_mul hh hk)) (hn u hu) (h u hu)).grow
  linarith only [mul_le_mul_of_nonneg_right hsmall hb']

/-- The field variation is controlled by the free propagator and a
single time convolution against the incident kernel. Its error includes
a direct perturbation of the observable at the final time. -/
theorem influence {A : ℝ → ι → ι → ℝ} {F : ι → ι → ℝ}
    (hg : regular G) (hd : regular D) (hp : 0 ≤ P) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hF : Schur F M) (hsmall : K*T*(P*M) ≤ 1/2)
    (hn : ∀ u ∈ Set.Icc 0 T, ∀ i j, 0 ≤ D u i j)
    (hG : ∀ u ∈ Set.Icc 0 T, Schur (G u) P)
    (h : ∀ u ∈ Set.Icc 0 T, ∀ i j,
      D u i j ≤ B*G u i j+K*accumulate (fun s => conv (G s) F) D u i j)
    (ha : ∀ u ∈ Set.Icc 0 T, ∀ i j,
      |A u i j| ≤ K*D u i j+K*accumulate (fun s => conv (G s) F) D u i j) :
    (∀ u ∈ Set.Icc 0 T, Schur (D u) (2*B*P)) ∧
    (∀ u ∈ Set.Icc 0 T, Schur (fun i j => |A u i j|) (2*B*K*P*(1+T*P*M))) := by
  have hgf (u) (hu : u ∈ Set.Icc 0 T) := schur_conv (hG u hu) hF
  have hc := mul_nonneg hp hF.positive
  have hw := schur_response (hg.fixed F) hd hc (mul_nonneg hb hp) hk hsmall hn hgf
    (H:=fun u i j => B*G u i j) (fun u hu => schur_mul (hG u hu) hb) h
  refine ⟨by simpa only [mul_assoc] using hw,?_⟩
  intro u hu
  have hh := schur_accumulate (hg.fixed F) hd hu hc (hw u hu).positive hgf hw
  apply (schur_smaller (schur_add (schur_mul (hw u hu) hk) (schur_mul hh hk))
    (fun _ _ => abs_nonneg _) (ha u hu)).grow
  exact le_of_eq (by ring)

end Squeezing.WaveLocalization
