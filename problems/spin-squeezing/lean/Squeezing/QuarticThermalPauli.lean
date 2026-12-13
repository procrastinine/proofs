module

public import Squeezing.QuarticThermalSpectatorSpin

@[expose] public section

/-!
# Interaction order in the full qubit algebra

We measure interaction order by the complex span of products of at most
a fixed number of single-site Pauli operators. Products may involve the
same site more than once, so a bound on the length also bounds the number
of sites in each term.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators SpinTraces CollectiveTraces HybridCasimir HybridCap OAT
open scoped InnerProductSpace

inductive PauliAxis
  | first
  | second
  | third

def pauli : PauliAxis → Single
  | .first => X
  | .second => Y
  | .third => Z

variable {N : ℕ}

def word (w : List (Fin N × PauliAxis)) : Op N :=
  (w.map (fun p => localOp (pauli p.2) p.1)).prod

def Order (d : ℕ) (A : Op N) : Prop :=
  A ∈ Submodule.span ℂ {T : Op N | ∃ w : List (Fin N × PauliAxis), w.length ≤ d ∧ word w = T}

namespace Order

variable {d e : ℕ} {A B : Op N}

theorem mono (ha : Order d A) (h : d ≤ e) : Order e A := by
  apply (Submodule.span_mono (R := ℂ) _ : Submodule.span ℂ
    {T : Op N | ∃ w : List (Fin N × PauliAxis), w.length ≤ d ∧ word w = T} ≤
    Submodule.span ℂ {T : Op N | ∃ w : List (Fin N × PauliAxis), w.length ≤ e ∧ word w = T}) ha
  rintro T ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

theorem term (w : List (Fin N × PauliAxis)) (h : w.length ≤ d) : Order d (word w) :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem one (N d : ℕ) : Order d (1 : Op N) := term [] (Nat.zero_le d)

theorem site (i : Fin N) (p : PauliAxis) : Order 1 (localOp (pauli p) i) := by
  simpa only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    term [(i,p)] (le_refl 1)

theorem add (ha : Order d A) (hb : Order d B) : Order d (A+B) :=
  Submodule.add_mem _ ha hb

theorem sub (ha : Order d A) (hb : Order d B) : Order d (A-B) :=
  Submodule.sub_mem _ ha hb

theorem scalar (ha : Order d A) (c : ℂ) : Order d (c • A) :=
  Submodule.smul_mem _ _ ha

theorem sum {ι : Type*} [Fintype ι] (f : ι → Op N) (h : ∀ i, Order d (f i)) :
    Order d (∑ i, f i) :=
  Submodule.sum_mem _ (fun i _ => h i)

theorem zero (N d : ℕ) : Order d (0 : Op N) := Submodule.zero_mem _

theorem mul (ha : Order d A) (hb : Order e B) : Order (d+e) (A*B) := by
  unfold Order at ha hb
  induction ha using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero _ _
  | add _ _ _ _ hx hy => rw [add_mul]; exact hx.add hy
  | smul c x _ hx =>
    rw [show (c • x)*B = c • (x*B) by rfl]
    exact hx.scalar c
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero _ _
    | add _ _ _ _ hx hy => rw [mul_add]; exact hx.add hy
    | smul c y _ hx =>
      have he : word v * (c • y) = c • (word v*y) := by
        apply ContinuousLinearMap.ext
        intro u
        exact map_smul (word v) c (y u)
      rw [he]
      exact hx.scalar c
    | mem y hy =>
      obtain ⟨w,hw,rfl⟩ := hy
      have he : word v * word w = word (v++w) := by
        simp only [word,List.map_append,List.prod_append]
      rw [he]
      exact term _ (List.length_append.le.trans (Nat.add_le_add hv hw))

theorem pow (ha : Order d A) (k : ℕ) : Order (d*k) (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one _ _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul ha

theorem total (N : ℕ) (p : PauliAxis) : Order 1 (halfSpin N (pauli p)) :=
  (sum _ (fun i => site i p)).scalar _

theorem dot (i j : Fin N) : Order 2 (dotOp i j) :=
  (((site i .first).mul (site j .first)).add ((site i .second).mul (site j .second))).add
    ((site i .third).mul (site j .third))

theorem swap (i j : Fin N) : Order 2 (Spectator.pair i j) := by
  have he : Spectator.pair i j = (1/2:ℂ) •
      ((1+if i=j then 2 else 0:ℂ) • (1 : Op N) - dotOp i j) := by
    rw [Spectator.dot_identity]
    module
  rw [he]
  exact (((one N 2).scalar _).sub (dot i j)).scalar _

theorem between {a m : ℕ} (f : Fin a → Fin N) (g : Fin m → Fin N) :
    Order 2 (Spectator.between f g) :=
  sum _ (fun i => sum _ (fun j => swap (f i) (g j)))

theorem block {m : ℕ} (f : Fin m → Fin N) : Order 2 (Spectator.blockSpin f) :=
  ((one N 2).scalar _).sub ((between f f).scalar _)

theorem casimir_order (N : ℕ) : Order 2 (casimir N) := by
  rw [Spectator.casimir_identity]
  exact block _

theorem exchange {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ) :
    Order 2 (HybridQuench.exchange l r J) :=
  sum _ (fun i => (swap (l i) (r i)).scalar (J i:ℂ))

theorem base_order {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ) :
    Order 2 (base l r J) :=
  (exchange _ _ _).add ((casimir_order N).scalar _)

theorem charge (N : ℕ) : Order 1 (jz N) := by
  rw [z_halfSpin]
  exact total N .third

end Order
end Squeezing.QuarticThermal
