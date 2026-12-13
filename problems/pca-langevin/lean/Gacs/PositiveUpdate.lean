import Gacs.IncidenceCoins

/-!
# Entropy contraction for positive parallel updates

The minorization at each output allocates a fixed part of its law
to a draw independent of the input. An incidence coin forces such
a draw. The original kernel is recovered exactly after averaging
the conditional laws over the coins.
-/

noncomputable section
namespace Gacs.Erasure.Incidence
open Finset

variable {I D A : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A]

def silent (D : Type*) [Fintype D] (r : ℝ) := (1-r)^Fintype.card D

def residual (b p f : ℝ) := (p - (1-b)*f)/b

def adjusted (r p f : ℝ) (v : D → Bool) :=
  if v = fun _ => false then residual (silent D r) p f else f

theorem adjust_mean {r : ℝ} (h : r < 1) (p f : ℝ) :
    ∑ v : D → Bool, row r v * adjusted r p f v = p := by
  let z : D → Bool := fun _ => false
  have hn : 0 < silent D r := pow_pos (sub_pos.mpr h) _
  calc
    _ = ∑ v : D → Bool, ((if v = z then row r v else 0) * residual (silent D r) p f +
        (if v ≠ z then row r v else 0) * f) := by
      refine sum_congr rfl ?_
      intro v _
      by_cases hv : v = z <;> simp [adjusted, show (fun _ : D => false) = z by rfl,hv]
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,Fintype.sum_ite_eq',row_other]
      have e : row r z = silent D r := row_const r false
      rw [e,residual,mul_div_cancel₀ _ hn.ne']
      ring

def parallel (P : (I → A) → I → A → ℝ) (x z : I → A) := ∏ i, P x i (z i)

structure Local (σ : D → Equiv.Perm I) (P : (I → A) → I → A → ℝ)
    (fresh : I → A → ℝ) (r : ℝ) : Prop where
  normalized : ∀ x, Stochastic (P x)
  forced : Stochastic fresh
  reads : ∀ x y i, (∀ d, x (σ d i) = y (σ d i)) → P x i = P y i
  minor : ∀ x i a, (1-silent D r)*fresh i a ≤ P x i a

variable {σ : D → Equiv.Perm I} {P : (I → A) → I → A → ℝ}
  {fresh : I → A → ℝ} {r : ℝ}

def conditional (σ : D → Equiv.Perm I) (P : (I → A) → I → A → ℝ)
    (fresh : I → A → ℝ) (r : ℝ) (c : I → D → Bool) (x z : I → A) :=
  ∏ i, adjusted r (P x i (z i)) (fresh i (z i)) (gather σ c i)

omit [DecidableEq D] [DecidableEq A] in
theorem Local.kernel (h : Local σ P fresh r) (hr : r < 1) (c : I → D → Bool) :
    Stochastic (conditional σ P fresh r c) := by
  have hn : 0 < silent D r := pow_pos (sub_pos.mpr hr) _
  constructor
  · intro x z
    refine prod_nonneg fun i _ => ?_
    unfold adjusted
    split
    · exact div_nonneg (sub_nonneg.mpr (h.minor x i (z i))) hn.le
    · exact h.forced.nonneg _ _
  · intro x
    unfold conditional
    rw [← Fintype.prod_sum (fun i a => adjusted r (P x i a) (fresh i a) (gather σ c i))]
    refine prod_eq_one fun i _ => ?_
    by_cases he : gather σ c i = fun _ => false
    · simp only [adjusted,he,ite_true,residual,← sum_div,sum_sub_distrib,
        ← mul_sum,(h.normalized x).total,h.forced.total]
      field_simp
      ring
    · simp only [adjusted,ite_eq_right he,h.forced.total]

omit [DecidableEq I] [DecidableEq D] [DecidableEq A] in
theorem Local.ignores (h : Local σ P fresh r) (c : I → D → Bool) :
    Ignores (conditional σ P fresh r c) (keep c) := by
  intro x y hxy
  funext z
  refine prod_congr rfl fun i _ => ?_
  by_cases he : gather σ c i = fun _ => false
  · have eq : P x i = P y i := by
      apply h.reads
      intro d
      apply hxy
      rw [keep,mem_filter]
      refine ⟨mem_univ _,?_⟩
      intro hc
      have h1 : c (σ d i) d = false := congrFun he d
      simp [hc] at h1
    rw [eq]
  · simp [adjusted,he]

omit [Fintype A] [DecidableEq A] in
theorem reconstruct (σ : D → Equiv.Perm I) (P : (I → A) → I → A → ℝ)
    (fresh : I → A → ℝ) (hr : r < 1) (x z : I → A) :
    ∑ c, law r c * conditional σ P fresh r c x z = parallel P x z := by
  let w (i : I) (v : D → Bool) := row r v * adjusted r (P x i (z i)) (fresh i (z i)) v
  calc
    _ = ∑ c, ∏ i, w i (gather σ c i) := by
      apply sum_congr rfl
      intro c _
      rw [← preserved σ r c]
      simp only [law,conditional,w,prod_mul_distrib]
    _ = ∑ c : I → D → Bool, ∏ i, w i (c i) :=
      Equiv.sum_comp (gather σ) (fun c => ∏ i, w i (c i))
    _ = _ := by
      rw [← Fintype.prod_sum w]
      exact prod_congr rfl fun i _ => adjust_mean hr (P x i (z i)) (fresh i (z i))

omit [DecidableEq A] in
theorem average_output (σ : D → Equiv.Perm I) (P : (I → A) → I → A → ℝ)
    (fresh : I → A → ℝ) (hr : r < 1) (p : (I → A) → ℝ) (z : I → A) :
    ∑ c, law r c * mix p (conditional σ P fresh r c) z = mix p (parallel P) z := by
  simp only [mix,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  simp_rw [mul_left_comm (law r _) (p x)]
  rw [← mul_sum,reconstruct σ P fresh hr]

theorem contract [Nonempty I] (H : Local σ P fresh r) (hr : 0 ≤ r) (hr' : r < 1)
    {p q : (I → A) → ℝ} (h : Valid p q)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (z : A)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (atp : Factors univ (info z p q) a) :
    kl (mix p (parallel P)) (mix q (parallel P)) ≤
      (1 - a*r^Fintype.card D)*kl p q := by
  have hb : r^Fintype.card D ≤ 1 := pow_le_one₀ hr hr'.le
  have hh := kernel_bound h hp hq z ha ha' (pow_nonneg hr _) hb atp
    (law_nonneg hr hr'.le) (retained r) (H.kernel hr') H.ignores
  simpa only [average_output σ P fresh hr'] using hh

end Gacs.Erasure.Incidence
