import Kpz.Lax.AuxRep

/-!
# The degree filtration and the Casimir (lem:degree, the bound `𝒞 ≤ c(D)` on `𝒟_D`)

`deg L D` is the span of products `G_{a₁b₁} ⋯ G_{a_jb_j} B` with `j ≤ D` and `B` commuting with
all generators (the definition before lem:degree: `𝒟_D` = span of products of at most `D` generators; here tensored with
the commutant, i.e. operators on `Aux ⊗ 𝒮` whose auxiliary factor lies in `𝒟_D`).

Main result (`cas_deg_succ`): `(𝒞 - c(D+1)) 𝒟_{D+1} ⊆ 𝒟_D`, `𝒞 𝒟_0 = 0`, with
`c(D) = D(D+d-1)`. With self-adjointness (`Kpz/Lax/HS.lean`) this gives `0 ≤ 𝒞 ≤ c(D)` on
`𝒟_D` without the external input ext:endsym.
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Finset

namespace Kpz.Lax

namespace GlRel

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} (L : GlRel A d s)

/-- The commutant of the generators. -/
def cent : Submodule ℂ A where
  carrier := {B | ∀ a b, L.g a b * B = B * L.g a b}
  add_mem' := by
    intro x y hx hy a b
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [mul_add, add_mul, hx, hy]
  zero_mem' := by intro a b; simp
  smul_mem' := by
    intro c x hx a b
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [mul_smul_comm, smul_mul_assoc, hx]

/-- The degree filtration `𝒟_D` (tensored with the commutant). -/
def deg : ℕ → Submodule ℂ A
  | 0 => L.cent
  | D + 1 => Submodule.span ℂ ((deg D : Set A) ∪ {x | ∃ a b, ∃ y ∈ deg D, x = L.g a b * y})

/-- Linear combinations of the generators and `1`. -/
def lin1 : Submodule ℂ A :=
  Submodule.span ℂ (Set.range (fun p : Fin d × Fin d => L.g p.1 p.2) ∪ {1})

variable {L}

lemma deg_succ_induction {D : ℕ} {P : A → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x)) (hD : ∀ x ∈ L.deg D, P x)
    (hg : ∀ a b, ∀ x ∈ L.deg D, P (L.g a b * x)) : ∀ y ∈ L.deg (D + 1), P y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, b, z, hz, rfl⟩
    · exact hD x hx
    · exact hg a b z hz
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

lemma deg_le_succ (D : ℕ) : L.deg D ≤ L.deg (D + 1) := by
  intro x hx
  exact Submodule.subset_span (Or.inl hx)

lemma deg_mono {D D' : ℕ} (h : D ≤ D') : L.deg D ≤ L.deg D' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (deg_le_succ _)

lemma g_mul_mem {D : ℕ} (a b : Fin d) {x : A} (hx : x ∈ L.deg D) : L.g a b * x ∈ L.deg (D + 1) :=
  Submodule.subset_span (Or.inr ⟨a, b, x, hx, rfl⟩)

lemma one_mem_cent : (1 : A) ∈ L.cent := by intro a b; simp

lemma lin1_mul {D : ℕ} {l x : A} (hl : l ∈ L.lin1) (hx : x ∈ L.deg D) : l * x ∈ L.deg (D + 1) := by
  induction hl using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨p, rfl⟩ | hy
    · exact g_mul_mem _ _ hx
    · rw [Set.mem_singleton_iff] at hy; rw [hy, one_mul]; exact deg_le_succ D hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

lemma g_mem_lin1 (a b : Fin d) : L.g a b ∈ L.lin1 :=
  Submodule.subset_span (Or.inl ⟨(a, b), rfl⟩)

lemma one_mem_lin1 : (1 : A) ∈ L.lin1 := Submodule.subset_span (Or.inr rfl)

lemma ite_g_mem_lin1 (p : Prop) [Decidable p] (a b : Fin d) :
    (if p then L.g a b else 0) ∈ L.lin1 := by
  split_ifs
  · exact g_mem_lin1 a b
  · exact Submodule.zero_mem _

lemma comm_mem_lin1 (a b c e : Fin d) : L.g a b * L.g c e - L.g c e * L.g a b ∈ L.lin1 := by
  rw [L.comm]
  exact Submodule.sub_mem _ (ite_g_mem_lin1 _ _ _) (ite_g_mem_lin1 _ _ _)

/-- `[ℓ, G_ce] ∈ lin1` for `ℓ ∈ lin1`. -/
lemma lin1_comm_g {l : A} (hl : l ∈ L.lin1) (c e : Fin d) : l * L.g c e - L.g c e * l ∈ L.lin1 := by
  induction hl using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨p, rfl⟩ | hy
    · exact comm_mem_lin1 _ _ _ _
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; simp
  | zero => simp
  | add y z _ _ hy hz =>
    have : (y + z) * L.g c e - L.g c e * (y + z) = (y * L.g c e - L.g c e * y)
        + (z * L.g c e - L.g c e * z) := by noncomm_ring
    rw [this]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ a hy

/-- `[G_ab, x] ∈ 𝒟_D` for `x ∈ 𝒟_D`. -/
lemma comm_mem_deg (a b : Fin d) : ∀ (D : ℕ) {x : A}, x ∈ L.deg D →
    L.g a b * x - x * L.g a b ∈ L.deg D := by
  intro D
  induction D with
  | zero =>
    intro x hx
    have : L.g a b * x - x * L.g a b = 0 := by rw [hx a b, sub_self]
    rw [this]; exact Submodule.zero_mem _
  | succ D ih =>
    intro x hx
    refine deg_succ_induction (P := fun x => L.g a b * x - x * L.g a b ∈ L.deg (D + 1))
      (by simp) ?_ ?_ ?_ ?_ x hx
    · intro x y hx hy
      have : L.g a b * (x + y) - (x + y) * L.g a b
          = (L.g a b * x - x * L.g a b) + (L.g a b * y - y * L.g a b) := by noncomm_ring
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x hx
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx
    · intro x hx; exact deg_le_succ D (ih hx)
    · intro c e y hy
      have : L.g a b * (L.g c e * y) - L.g c e * y * L.g a b
          = (L.g a b * L.g c e - L.g c e * L.g a b) * y
            + L.g c e * (L.g a b * y - y * L.g a b) := by noncomm_ring
      rw [this]
      exact Submodule.add_mem _ (lin1_mul (comm_mem_lin1 _ _ _ _) hy) (g_mul_mem _ _ (ih hy))

/-- `𝒞` preserves each `𝒟_D`. -/
lemma cas_mem_deg {D : ℕ} {x : A} (hx : x ∈ L.deg D) : L.cas x ∈ L.deg D := by
  unfold cas
  apply Submodule.smul_mem
  apply Submodule.sum_mem; intro e _
  apply Submodule.sum_mem; intro f _
  exact comm_mem_deg e f D (comm_mem_deg f e D hx)

variable (L)

/-- `K(x, y) = Σ_{ef} [G_ef, x][G_fe, y]`. -/
def casK (x y : A) : A :=
  ∑ e, ∑ f, (L.g e f * x - x * L.g e f) * (L.g f e * y - y * L.g f e)

variable {L}

/-- `𝒞(xy) = 𝒞(x) y + x 𝒞(y) + K(x, y)`. -/
lemma cas_mul (x y : A) : L.cas (x * y) = L.cas x * y + x * L.cas y + L.casK x y := by
  unfold cas casK
  have h : ∀ e f, L.g e f * (L.g f e * (x * y) - x * y * L.g f e)
      - (L.g f e * (x * y) - x * y * L.g f e) * L.g e f
      = (L.g e f * (L.g f e * x - x * L.g f e) - (L.g f e * x - x * L.g f e) * L.g e f) * y
        + x * (L.g e f * (L.g f e * y - y * L.g f e) - (L.g f e * y - y * L.g f e) * L.g e f)
        + ((L.g f e * x - x * L.g f e) * (L.g e f * y - y * L.g e f)
          + (L.g e f * x - x * L.g e f) * (L.g f e * y - y * L.g f e)) := by
    intro e f; noncomm_ring
  simp_rw [h, Finset.sum_add_distrib, smul_add]
  simp_rw [smul_mul_assoc, Finset.sum_mul, mul_smul_comm, Finset.mul_sum]
  congr 1
  have hP : ∑ e, ∑ f, (L.g f e * x - x * L.g f e) * (L.g e f * y - y * L.g e f)
      = ∑ e, ∑ f, (L.g e f * x - x * L.g e f) * (L.g f e * y - y * L.g f e) := Finset.sum_comm
  rw [hP, ← two_smul ℂ, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

lemma casK_add_right (x y z : A) : L.casK x (y + z) = L.casK x y + L.casK x z := by
  unfold casK
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro f _
  noncomm_ring

lemma casK_smul_right (x : A) (c : ℂ) (y : A) : L.casK x (c • y) = c • L.casK x y := by
  unfold casK
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm]

lemma casK_g_g (a b c e : Fin d) :
    L.casK (L.g a b) (L.g c e) - (2 : ℂ) • (L.g a b * L.g c e) ∈ L.lin1 := by
  have hK : L.casK (L.g a b) (L.g c e)
      = L.g c b * L.g a e + L.g a e * L.g c b
        - (if e = a then ∑ x, L.g x b * L.g c x else 0)
        - (if b = c then ∑ x, L.g a x * L.g x e else 0) := by
    unfold casK
    have h : ∀ x y, (L.g x y * L.g a b - L.g a b * L.g x y) * (L.g y x * L.g c e - L.g c e * L.g y x)
        = ((if y = a then L.g x b else 0) - (if b = x then L.g a y else 0))
          * ((if x = c then L.g y e else 0) - (if e = y then L.g c x else 0)) := by
      intro x y; rw [L.comm, L.comm]
    simp_rw [h, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have t1 : ∑ x, ∑ y, (if y = a then L.g x b else 0) * (if x = c then L.g y e else 0)
        = L.g c b * L.g a e := by
      rw [Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
      rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
      simp
    have t2 : ∑ x, ∑ y, (if y = a then L.g x b else 0) * (if e = y then L.g c x else 0)
        = if e = a then ∑ x, L.g x b * L.g c x else 0 := by
      split_ifs with hea
      · subst hea
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single e (fun y _ hy => by simp [hy]) (by simp)]
        simp
      · apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        by_cases hy : y = a
        · subst hy; simp [hea]
        · simp [hy]
    have t3 : ∑ x, ∑ y, (if b = x then L.g a y else 0) * (if x = c then L.g y e else 0)
        = if b = c then ∑ x, L.g a x * L.g x e else 0 := by
      rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      simp only [if_true]
      by_cases hbc : b = c
      · subst hbc; simp
      · simp [hbc]
    have t4 : ∑ x, ∑ y, (if b = x then L.g a y else 0) * (if e = y then L.g c x else 0)
        = L.g a e * L.g c b := by
      rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      rw [Finset.sum_eq_single e (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp
    rw [t1, t2, t3, t4]
    abel
  rw [hK]
  have e1 : L.g c b * L.g a e - L.g a b * L.g c e
      = (L.g c b * L.g a e - L.g c e * L.g a b) - (L.g a b * L.g c e - L.g c e * L.g a b) := by
    abel
  have e2 : L.g a e * L.g c b - L.g a b * L.g c e = -(L.g a b * L.g c e - L.g a e * L.g c b) := by
    abel
  have hsum : L.g c b * L.g a e + L.g a e * L.g c b
      - (if e = a then ∑ x, L.g x b * L.g c x else 0)
      - (if b = c then ∑ x, L.g a x * L.g x e else 0) - (2 : ℂ) • (L.g a b * L.g c e)
      = (L.g c b * L.g a e - L.g a b * L.g c e) + (L.g a e * L.g c b - L.g a b * L.g c e)
        - (if e = a then ∑ x, L.g x b * L.g c x else 0)
        - (if b = c then ∑ x, L.g a x * L.g x e else 0) := by
    rw [two_smul]; abel
  rw [hsum, e1, e2, L.rank1, L.rank1, L.comm]
  have hq : ∀ (p : Prop) [Decidable p] (x : A), x ∈ L.lin1 → (if p then x else 0) ∈ L.lin1 := by
    intro p _ x hx; split_ifs
    · exact hx
    · exact Submodule.zero_mem _
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.sub_mem _ (Submodule.sub_mem _ (ite_g_mem_lin1 _ _ _) (ite_g_mem_lin1 _ _ _))
      (Submodule.sub_mem _ (ite_g_mem_lin1 _ _ _) (ite_g_mem_lin1 _ _ _))
  · exact Submodule.neg_mem _ (Submodule.sub_mem _ (ite_g_mem_lin1 _ _ _) (ite_g_mem_lin1 _ _ _))
  · apply hq
    rw [L.sum_g_g]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (g_mem_lin1 _ _)) ?_
    exact hq _ _ (Submodule.smul_mem _ _ one_mem_lin1)
  · apply hq
    rw [L.quad]
    exact Submodule.smul_mem _ _ (g_mem_lin1 _ _)

/-- `K(G_ab, y) ≡ 2D G_ab y (mod 𝒟_D)` for `y ∈ 𝒟_D`. -/
lemma casK_mem (a b : Fin d) : ∀ (D : ℕ) {y : A}, y ∈ L.deg D →
    L.casK (L.g a b) y - ((2 * D : ℕ) : ℂ) • (L.g a b * y) ∈ L.deg D := by
  intro D
  induction D with
  | zero =>
    intro y hy
    have : L.casK (L.g a b) y = 0 := by
      unfold casK
      apply Finset.sum_eq_zero; intro e _
      apply Finset.sum_eq_zero; intro f _
      rw [hy f e, sub_self, mul_zero]
    rw [this]; simp
  | succ D ih =>
    intro y hy
    refine deg_succ_induction
      (P := fun y => L.casK (L.g a b) y - ((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * y) ∈ L.deg (D + 1))
      ?_ ?_ ?_ ?_ ?_ y hy
    · have : L.casK (L.g a b) 0 = 0 := by unfold casK; simp
      simp [this]
    · intro x y hx hy
      rw [casK_add_right, mul_add (L.g a b), smul_add]
      have : L.casK (L.g a b) x + L.casK (L.g a b) y
          - (((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * x) + ((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * y))
          = (L.casK (L.g a b) x - ((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * x))
            + (L.casK (L.g a b) y - ((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * y)) := by abel
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x hx
      rw [casK_smul_right, mul_smul_comm, smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ c hx
    · intro x hx
      have h1 := deg_le_succ D (ih hx)
      have h2 : L.g a b * x ∈ L.deg (D + 1) := g_mul_mem a b hx
      have : L.casK (L.g a b) x - ((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * x)
          = (L.casK (L.g a b) x - ((2 * D : ℕ) : ℂ) • (L.g a b * x)) - (2 : ℂ) • (L.g a b * x) := by
        rw [sub_sub, ← add_smul]; push_cast; ring_nf
      rw [this]
      exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)
    · intro c e y hy
      -- `K(G_ab, G_ce y) = K(G_ab, G_ce) y + G_ce K(G_ab, y) + Σ [[G_ef, G_ab], G_ce][G_fe, y]`
      have hsplit : L.casK (L.g a b) (L.g c e * y)
          = L.casK (L.g a b) (L.g c e) * y + L.g c e * L.casK (L.g a b) y
            + ∑ x, ∑ z, ((L.g x z * L.g a b - L.g a b * L.g x z) * L.g c e
                - L.g c e * (L.g x z * L.g a b - L.g a b * L.g x z))
                * (L.g z x * y - y * L.g z x) := by
        unfold casK
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro z _
        noncomm_ring
      rw [hsplit]
      have hrest : ∑ x, ∑ z, ((L.g x z * L.g a b - L.g a b * L.g x z) * L.g c e
                - L.g c e * (L.g x z * L.g a b - L.g a b * L.g x z))
                * (L.g z x * y - y * L.g z x) ∈ L.deg (D + 1) := by
        apply Submodule.sum_mem; intro x _
        apply Submodule.sum_mem; intro z _
        exact lin1_mul (lin1_comm_g (comm_mem_lin1 _ _ _ _) c e) (comm_mem_deg z x D hy)
      have h1 := lin1_mul (casK_g_g a b c e) hy
      have h2 := g_mul_mem c e (ih hy)
      have h3 := lin1_mul (comm_mem_lin1 c e a b) hy
      have key : L.casK (L.g a b) (L.g c e) * y + L.g c e * L.casK (L.g a b) y
            + ∑ x, ∑ z, ((L.g x z * L.g a b - L.g a b * L.g x z) * L.g c e
                - L.g c e * (L.g x z * L.g a b - L.g a b * L.g x z))
                * (L.g z x * y - y * L.g z x)
            - ((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * (L.g c e * y))
          = (L.casK (L.g a b) (L.g c e) - (2 : ℂ) • (L.g a b * L.g c e)) * y
            + L.g c e * (L.casK (L.g a b) y - ((2 * D : ℕ) : ℂ) • (L.g a b * y))
            + ((2 * D : ℕ) : ℂ) • ((L.g c e * L.g a b - L.g a b * L.g c e) * y)
            + ∑ x, ∑ z, ((L.g x z * L.g a b - L.g a b * L.g x z) * L.g c e
                - L.g c e * (L.g x z * L.g a b - L.g a b * L.g x z))
                * (L.g z x * y - y * L.g z x) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub]
        push_cast
        rw [show (2 : ℂ) * (D + 1) = 2 + 2 * D by ring, add_smul]
        abel
      rw [key]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2)
        (Submodule.smul_mem _ _ h3)) hrest

/-- `c(D) = D(D+d-1)`. -/
def cD (d D : ℕ) : ℕ := D * (D + d - 1)

lemma cas_deg_zero {y : A} (hy : y ∈ L.deg 0) : L.cas y = 0 := by
  unfold cas
  have : ∀ e f, L.g e f * (L.g f e * y - y * L.g f e) - (L.g f e * y - y * L.g f e) * L.g e f
      = 0 := by
    intro e f; rw [hy f e, sub_self, mul_zero, zero_mul, sub_self]
  simp [this]

/-- `(𝒞 - c(D+1)) 𝒟_{D+1} ⊆ 𝒟_D`. -/
theorem cas_deg_succ [NeZero d] : ∀ (D : ℕ) {y : A}, y ∈ L.deg (D + 1) →
    L.cas y - ((cD d (D + 1) : ℕ) : ℂ) • y ∈ L.deg D := by
  intro D
  induction D with
  | zero =>
    intro y hy
    refine deg_succ_induction (D := 0)
      (P := fun y => L.cas y - ((cD d (0 + 1) : ℕ) : ℂ) • y ∈ L.deg 0) ?_ ?_ ?_ ?_ ?_ y hy
    · simp [L.cas_add, show L.cas 0 = 0 from by unfold cas; simp]
    · intro x y hx hy
      rw [L.cas_add, smul_add]
      have : L.cas x + L.cas y - (((cD d (0 + 1) : ℕ) : ℂ) • x + ((cD d (0 + 1) : ℕ) : ℂ) • y)
          = (L.cas x - ((cD d (0 + 1) : ℕ) : ℂ) • x) + (L.cas y - ((cD d (0 + 1) : ℕ) : ℂ) • y) := by
        abel
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x hx
      rw [L.cas_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ c hx
    · intro x hx
      rw [cas_deg_zero hx, zero_sub]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hx)
    · intro a b x hx
      rw [cas_mul, L.cas_g, cas_deg_zero hx, mul_zero, add_zero]
      have hK : L.casK (L.g a b) x = 0 := by
        unfold casK
        apply Finset.sum_eq_zero; intro e _
        apply Finset.sum_eq_zero; intro f _
        rw [hx f e, sub_self, mul_zero]
      rw [hK, add_zero]
      have hc : ((cD d (0 + 1) : ℕ) : ℂ) = d := by
        unfold cD; congr 1; omega
      rw [hc, sub_mul, smul_mul_assoc, sub_sub_cancel_left]
      apply Submodule.neg_mem
      split_ifs
      · rw [smul_mul_assoc, one_mul]; exact Submodule.smul_mem _ _ hx
      · rw [zero_mul]; exact Submodule.zero_mem _
  | succ D ih =>
    intro y hy
    refine deg_succ_induction (D := D + 1)
      (P := fun y => L.cas y - ((cD d (D + 1 + 1) : ℕ) : ℂ) • y ∈ L.deg (D + 1)) ?_ ?_ ?_ ?_ ?_ y hy
    · simp [show L.cas 0 = 0 from by unfold cas; simp]
    · intro x y hx hy
      rw [L.cas_add, smul_add]
      have : L.cas x + L.cas y
            - (((cD d (D + 1 + 1) : ℕ) : ℂ) • x + ((cD d (D + 1 + 1) : ℕ) : ℂ) • y)
          = (L.cas x - ((cD d (D + 1 + 1) : ℕ) : ℂ) • x)
            + (L.cas y - ((cD d (D + 1 + 1) : ℕ) : ℂ) • y) := by abel
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x hx
      rw [L.cas_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ c hx
    · intro x hx
      have h1 := deg_le_succ D (ih hx)
      have : L.cas x - ((cD d (D + 1 + 1) : ℕ) : ℂ) • x
          = (L.cas x - ((cD d (D + 1) : ℕ) : ℂ) • x)
            - (((cD d (D + 1 + 1) : ℕ) : ℂ) - ((cD d (D + 1) : ℕ) : ℂ)) • x := by
        rw [sub_smul]; abel
      rw [this]
      exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ hx)
    · intro a b x hx
      -- `x ∈ 𝒟_{D+1}`: `𝒞(G_ab x) = 𝒞(G_ab)x + G_ab 𝒞x + K(G_ab, x)`
      rw [cas_mul, L.cas_g]
      have h1 := g_mul_mem a b (ih hx)
      have h2 := casK_mem a b (D + 1) hx
      have h3 : (if a = b then (s : ℂ) • (1 : A) else 0) * x ∈ L.deg (D + 1) := by
        split_ifs
        · rw [smul_mul_assoc, one_mul]; exact Submodule.smul_mem _ _ hx
        · rw [zero_mul]; exact Submodule.zero_mem _
      have hc : ((cD d (D + 1 + 1) : ℕ) : ℂ)
          = (d : ℂ) + ((cD d (D + 1) : ℕ) : ℂ) + ((2 * (D + 1) : ℕ) : ℂ) := by
        unfold cD
        have : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
        have e1 : D + 1 + 1 + d - 1 = D + 1 + d := by omega
        have e2 : D + 1 + d - 1 = D + d := by omega
        rw [e1, e2]; push_cast; ring
      have key : ((d : ℂ) • L.g a b - if a = b then (s : ℂ) • (1 : A) else 0) * x
            + L.g a b * L.cas x + L.casK (L.g a b) x
            - ((cD d (D + 1 + 1) : ℕ) : ℂ) • (L.g a b * x)
          = L.g a b * (L.cas x - ((cD d (D + 1) : ℕ) : ℂ) • x)
            + (L.casK (L.g a b) x - ((2 * (D + 1) : ℕ) : ℂ) • (L.g a b * x))
            - (if a = b then (s : ℂ) • (1 : A) else 0) * x := by
        rw [hc, add_smul, add_smul, sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm]
        abel
      rw [key]
      exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3

end GlRel

end Kpz.Lax
