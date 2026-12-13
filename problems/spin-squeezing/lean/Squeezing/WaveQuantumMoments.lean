module

public import Squeezing.WaveQuantumWords

@[expose] public section

/-!
# Propagation of high moments in the interaction picture
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


variable {T : Type*} [Ring T] {ι : Type*} {X Y B t u : ℝ} {k : ℕ}

theorem binomial_small (hx : 0 ≤ X) (hy : 0 < Y) (hk : (k:ℝ)*X ≤ Y/2) :
    (X+Y)^k-Y^k ≤ Y^k := by
  have hp : k*(X/Y:ℝ) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_iff₀ hy]
    linarith only [hk]
  have he : (X/Y+1)^k ≤ 2 := by
    apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (X/Y)) k).trans
    rw [←Real.exp_nat_mul]
    apply (Real.exp_le_exp.mpr hp).trans
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  rw [sub_le_iff_le_add,←two_mul,show X+Y=(X/Y+1)*Y by field_simp,mul_pow]
  exact mul_le_mul_of_nonneg_right he (pow_nonneg hy.le _)

omit [Ring T] in
theorem list_range {a : ι → T} (xs : List T) (h : ∀ v ∈ xs, v ∈ Set.range a) :
    ∃ ys : List ι, ys.map a = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨i,rfl⟩ := h x (by simp)
    obtain ⟨ys,rfl⟩ := ih (fun v hv => h v (by simp [hv]))
    exact ⟨i::ys,rfl⟩

theorem moment_derivative {a : ι → T} {p : T → ℝ} {V : T} (xs : List ι)
    (h0 : p 0=0) (hp : ∀ f g, p (f+g) ≤ p f+p g)
    (hn : ∀ us vs : List ι, 0 < us.length → us.length+vs.length = xs.length →
      p (nested (us.map a) V*(vs.map a).prod) ≤ B*X^us.length*p (vs.map a).prod)
    (hm : ∀ ys : List ι, ys.length < xs.length → p (ys.map a).prod ≤ Y^ys.length)
    (hb : 0 ≤ B) (hx : 0 ≤ X) (hy : 0 < Y) (hk : (xs.length:ℝ)*X ≤ Y/2) :
    p (bracket (xs.map a).prod V) ≤ B*Y^xs.length := by
  have hg (f : T) (hf : f ∈ xs.map a) : f ∈ Set.range a := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨_,rfl⟩
  apply (commutator_word (B:=B) (X:=X) (Y:=Y) h0 hp (xs.map a) hg _).trans
  · rw [List.length_map]
    exact mul_le_mul_of_nonneg_left (binomial_small hx hy hk) hb
  intro us vs hlen huv hu hv
  obtain ⟨is,rfl⟩ := list_range _ hu
  obtain ⟨js,rfl⟩ := list_range _ hv
  simp only [List.length_map] at hlen huv ⊢
  exact (hn is js hlen huv).trans (mul_le_mul_of_nonneg_left (hm js (by omega)) (by positivity))

/-- The perturbation need only be bounded after the first commutator.
The condition on transport is a one-dimensional derivative estimate
for an arbitrary word in the interaction picture. -/
theorem moments (p : ℝ → T → ℝ) (a : ℝ → ι → T) (V : ℝ → T)
    (hb : 0 ≤ B) (hx : 0 ≤ X) (hy : 0 < Y)
    (hk : (k:ℝ)*X ≤ Y/2) (hsmall : t*B ≤ 1/2)
    (h0 : ∀ u, p u 0=0) (hp : ∀ u f g, p u (f+g) ≤ p u f+p u g)
    (hinit : ∀ xs : List ι, xs.length ≤ k → p 0 (xs.map (a 0)).prod ≤ (Y/2)^xs.length)
    (hn : ∀ u ∈ Set.Icc 0 t, ∀ us vs : List ι,
      0 < us.length → us.length+vs.length ≤ k →
      p u (nested (us.map (a u)) (V u)*(vs.map (a u)).prod) ≤
        B*X^us.length*p u (vs.map (a u)).prod)
    (htransport : ∀ xs : List ι, xs.length ≤ k → ∀ u ∈ Set.Icc 0 t, ∀ M : ℝ,
      (∀ w ∈ Set.Icc 0 u, p w (bracket (xs.map (a w)).prod (V w)) ≤ M) →
      p u (xs.map (a u)).prod ≤ p 0 (xs.map (a 0)).prod+u*M)
    (hnorm : ∀ u ∈ Set.Icc 0 t, p u 1 ≤ 1) :
    ∀ xs : List ι, xs.length ≤ k → ∀ u ∈ Set.Icc 0 t, p u (xs.map (a u)).prod ≤ Y^xs.length := by
  intro xs
  induction xs using WellFounded.induction (measure (List.length (α:=ι))).wf with
  | h xs ih =>
    intro hlen u hu
    by_cases hz : xs = []
    · subst xs
      simpa using hnorm u hu
    have hl : 0 < xs.length := List.length_pos_of_ne_nil hz
    have hc := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hlen : (xs.length:ℝ) ≤ k) hx).trans hk
    have hd (w : ℝ) (hw : w ∈ Set.Icc 0 u) :
        p w (bracket (xs.map (a w)).prod (V w)) ≤ B*Y^xs.length := by
      have hw' : w ∈ Set.Icc 0 t := ⟨hw.1,hw.2.trans hu.2⟩
      exact moment_derivative xs (h0 w) (hp w)
        (fun is js hi hs => hn w hw' is js hi (hs.le.trans hlen))
        (fun ys hys => ih ys hys (hys.le.trans hlen) w hw') hb hx hy hc
    apply (htransport xs hlen u hu _ hd).trans
    apply (add_le_add (hinit xs hlen)
      (mul_le_mul_of_nonneg_right hu.2 (by positivity : 0 ≤ B*Y^xs.length))).trans
    have he : (Y/2)^xs.length ≤ Y^xs.length/2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (le_self_pow₀ (by norm_num) (by omega))
    linarith only [he,mul_le_mul_of_nonneg_right hsmall (pow_nonneg hy.le xs.length)]

end Squeezing.WaveQuantum
