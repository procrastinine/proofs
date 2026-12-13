module

public import Mbl.Heisenberg.Rotation.Bound

/-!
# Secants of the inverse coefficients

Only the terms that see a changed spin contribute to the bare energy
difference. Their field support is inside the tested rectangle. All
the remaining contributions to a denominator have strictly smaller
scales, so an induction on the scale supplies their regularity.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real

variable {b : Grid} {I J : Span} {d : Data b} {F : Corrections b}
  {q N : ℕ} {A : Family b q} {W T K Q h : ℝ} {x y : Sample} {g : Key b}

/-- The two samples used in the secant of a diagonal correction. -/
structure Comparison (A : Family b q) (d : Data b) (F : Corrections b) (K : ℝ)
    (I : Span) (x y : Sample) (h : ℝ) : Prop where
  first : Success A d F K I x
  second : Success A d F K I y
  chart : d.same x y
  nonneg : 0 ≤ h
  close : ∀ z ∈ I.sites b, |x z-y z| ≤ h
  shorter : ∀ J, J.Valid b → J.Within I → J.len < I.len → F.Regular K J x y

lemma Span.Valid.subset (hv : I.Valid b) : I.cells ⊆ b.cells :=
  Icc_subset_Icc hv.1 hv.2.2

lemma Span.shorter_card (b : Grid) (I : Span) (r : ℕ) :
    (shorter b I r).card ≤ I.len * I.len := by
  have he : Set.MapsTo (fun J : Span => (J.lo,J.hi)) (shorter b I r) ↑(I.cells ×ˢ I.cells) := by
    intro J hJ
    obtain ⟨hv,_,hw⟩ := mem_shorter.mp hJ
    change (J.lo,J.hi) ∈ I.cells ×ˢ I.cells
    exact mem_product.mpr ⟨hw.cells_subset (mem_cells.mpr ⟨le_rfl,hv.2.1⟩),
      hw.cells_subset (mem_cells.mpr ⟨hv.2.1,le_rfl⟩)⟩
  simpa only [card_product,cells_card] using card_le_card_of_injOn (fun J : Span => (J.lo,J.hi)) he
    (fun _ _ _ _ hh => Span.ext (congrArg Prod.fst hh) (congrArg Prod.snd hh))

lemma Key.Valid.seen (hg : g.Valid) {k : ℤ} (hk : k ∈ b.cells)
    (hh : ∃ i : ↥b.volume, g.s i ≠ g.t i ∧ i.val ∈ b.around k R) :
    k ∈ g.span.cells := by
  obtain ⟨I,_,_,hs,_,ha⟩ := hg.shape
  obtain ⟨i,hc,hi⟩ := hh
  have h₁ := Span.mem_cells.mp (ha (Key.mem_change.mpr ⟨i,hc,rfl⟩))
  have h₂ := b.mem_around.mp hi
  have h₃ := b.mem_cells.mp hk
  simp only [Span.Within,Span.base,Span.expand] at hs
  exact Span.mem_cells.mpr (by omega)

namespace Comparison

variable (hp : Comparison A d F K I x y h)

include hp in
lemma fault_free {k : ℤ} (hk : k ∈ b.cells) (hi : k ∈ I.cells) :
    x ∉ d.fault k ∧ y ∉ d.fault k := by
  have hx := Span.mem_cells.mp hi
  exact ⟨hp.first.clear k hk (by omega) (by omega),hp.second.clear k hk (by omega) (by omega)⟩

include hp in
lemma bare (hd : Prepared d W T K Q) (hg : g.Valid) (hw : g.span.Within I) :
    |d.gap g.s g.t x - d.gap g.s g.t y| ≤ g.span.len * (2*exp K*h) := by
  let f k := d.E k x g.s - d.E k x g.t - (d.E k y g.s - d.E k y g.t)
  have hz (k : ℤ) (hk : k ∈ b.cells)
      (hh : ¬∃ i : ↥b.volume, g.s i ≠ g.t i ∧ i.val ∈ b.around k R) : f k = 0 := by
    have he (ω : Sample) : d.E k ω g.s = d.E k ω g.t :=
      reads_diagonal (hd.E_support k hk ω) _ _ fun i hi => by_contra fun hn => hh ⟨i,hn,hi⟩
    simp only [f,he,sub_self]
  have he : ∑ k ∈ g.span.cells, f k = d.gap g.s g.t x - d.gap g.s g.t y := by
    refine Eq.trans (sum_subset hg.interval.subset fun k hk hi =>
      hz k hk (fun hh => hi (hg.seen hk hh))) ?_
    simp only [f,Data.gap,Data.diagonal,sum_sub_distrib]
  rw [← he]
  have hh := hp.nonneg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum (k : ℤ) (hk : k ∈ g.span.cells) : |f k| ≤ 2*exp K*h := by
    have hb := hg.interval.subset hk
    by_cases hhit : ∃ i : ↥b.volume, g.s i ≠ g.t i ∧ i.val ∈ b.around k R
    · have hs := (hg.relevant hhit).trans (hw.sites_subset b)
      obtain ⟨h₁,h₂⟩ := hp.fault_free hb (hw.cells_subset hk)
      have hr := (hd.regularity k hb x y h₁ h₂ hp.chart h hh
        (fun z h => hp.close z (hs h))).1
      have hf : f k = (d.E k x g.s - d.E k y g.s) - (d.E k x g.t - d.E k y g.t) := by
        unfold f
        ring
      rw [hf]
      exact (abs_sub _ _).trans ((add_le_add (hr _) (hr _)).trans_eq (by ring))
    rw [hz k hb hhit,abs_zero]
    positivity
  simpa only [sum_const,nsmul_eq_mul,Span.cells_card] using sum_le_sum hsum

include hp in
lemma shorter_sum (hk : 1 ≤ K) (hg : g.Valid) (hw : g.span.Within I) :
    |∑ J ∈ Span.shorter b g.span g.r, (g.delta F J x - g.delta F J y)| ≤
      (g.span.len:ℝ)^2*(2*h) := by
  have hh := hp.nonneg
  have hterm (J : Span) (hJ : J ∈ Span.shorter b g.span g.r) :
      |g.delta F J x - g.delta F J y| ≤ 2*h := by
    obtain ⟨hv,hl,hi⟩ := Span.mem_shorter.mp hJ
    have hr := hp.shorter J hv (hi.trans hw)
      (hl.trans_le (hg.scale.trans hw.length)) h hh
      (fun z h => hp.close z (((hi.trans hw).sites_subset b) h))
    have hd := mul_le_of_le_one_left hh
      (exp_le_one_iff.mpr (show -400*K*J.len ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (Nat.cast_nonneg _)))
    rw [Key.delta,Key.delta,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add ((hr _).trans hd)
      ((hr _).trans hd)).trans_eq (by ring))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Span.shorter_card b g.span g.r)
    (by positivity)

private lemma scalar_bound {m : ℕ} (hk : 1 ≤ K) (hn : 1 ≤ N) (hm : m ≤ (6*R+1)*N) :
    m * (2*exp K) + (m:ℝ)^2*2 ≤ exp (250*K*N) := by
  have hm' : (m:ℝ) ≤ exp m := by linarith [Real.add_one_le_exp m]
  have he : 1 ≤ exp K := one_le_exp_iff.mpr (by linarith)
  have he' : 1 ≤ exp m := one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have h₁ : (m:ℝ) ≤ (exp m)^2 :=
    hm'.trans (by rw [sq]; exact le_mul_of_one_le_right (exp_pos _).le he')
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2
  have h₃ : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  calc
    _ ≤ 4*exp K*(exp m)^2 := by
      linarith [mul_le_mul_of_nonneg_right h₁ (exp_pos K).le,
        h₂.trans (le_mul_of_one_le_left (sq_nonneg _) he)]
    _ ≤ exp 3*exp K*(exp m)^2 := by gcongr
    _ ≤ _ := by
      rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
      have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
      have hM : (m : ℝ) ≤ 121*N := by exact_mod_cast hm
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hN)]

include hp in
lemma value (hd : Prepared d W T K Q) (hk : 1 ≤ K) (hg : g.Valid) (hw : g.span.Within I)
    (hn : 1 ≤ N) (hm : g.span.len ≤ (6*R+1)*N) :
    |g.value d F x - g.value d F y| ≤ exp (250*K*N)*h := by
  rw [Key.value,Key.value,add_sub_add_comm,← sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (hp.bare hd hg hw)
    (hp.shorter_sum hk hg hw)).trans ?_)
  rw [← mul_assoc _ _ h,← mul_assoc _ 2 h,← add_mul]
  exact mul_le_mul_of_nonneg_right (scalar_bound hk hn hm) hp.nonneg

open Mbl.Heisenberg.Rotation.Tree

include hp in
lemma mult (hd : Prepared d W T K Q) (hk : 1 ≤ K) {X : Tree b} {l r : Bool}
    (hx : X.Valid) (hm : X.Main J l r) (hw : J.Within I)
    (hn : 1 ≤ N) (hl : J.len ≤ (6*R+1)*N) (m : Mode) (s : Config b.volume) :
    Bound h (3*exp (250*K*N)) (3*X.peak (jointLoss d F x y) J s+1)
      (X.mult d F J m x s : ℂ) (X.mult d F J m y s : ℂ) := by
  have hnneg : 0 ≤ X.peak (jointLoss d F x y) J s := jointLoss_nonneg _ _ _ _ _
  refine Bound.kernel_bound m hp.nonneg hnneg (exp_pos _).le ?_
  intro c
  let g := X.cornerKey J s c
  let U := X.peak (jointLoss d F x y) J s
  have hc : loss d F x g + loss d F y g ≤ U := X.le_peak (jointLoss d F x y) J s c
  have hg : g.Valid := hm.corner_key hx s c
  have hj : g.span.Within J := J.corner_within _ _
  have hv := hp.value hd hk hg (hj.trans hw) hn (hj.length.trans hl)
  refine Bound.reciprocal (hp.first.nonzero hg (hj.trans hw))
    (hp.second.nonzero hg (hj.trans hw)) hv ?_ ?_ ?_
  · exact (inverse_le_loss g).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_right (loss_nonneg d F y g)).trans hc))
  · exact (inverse_le_loss g).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_left (loss_nonneg d F x g)).trans hc))
  · refine (mul_le_mul (inverse_le_loss g) (inverse_le_loss g)
      (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr hc

end Comparison

end Mbl.Heisenberg.Rotation
