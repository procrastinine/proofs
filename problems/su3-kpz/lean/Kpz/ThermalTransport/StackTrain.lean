import Kpz.ThermalTransport.StackEnds

/-!
# Boundary costs add under stacking

Two exact train relations compose. Conjugating one boundary interaction
by a single vertex preserves its norm and its support. A stack of n
identical rows therefore has perturbations of size at most n times the
single-row bound, even acting on the full space of registers.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.ThermalState Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n : ℕ} [NeZero d] {i : Fin (n+1)}
    {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {X Y U : Joint α d (n+1)} {B D : ℝ}

namespace Auxiliary

omit [NeZero d] in
theorem Perturbation.add (h : Perturbation i X B) (h' : Perturbation i Y D) :
    Perturbation i (X+Y) (B+D) where
  site M hM := (h.site M hM).add_left (h'.site M hM)
  herm := by rw [conjTranspose_add,h.herm,h'.herm]
  bound := (norm_add_le ..).trans (add_le_add h.bound h'.bound)

theorem Perturbation.conjugate [Nonempty α] (h : Perturbation i X B)
    (hu : Uᴴ * U = 1) (h₁ : OnSite i U) (h₂ : OnSite i Uᴴ) :
    Perturbation i (Uᴴ * X * U) B where
  site M hM := ((h₂ M hM).mul_left (h.site M hM)).mul_left (h₁ M hM)
  herm := by rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.herm,
    Matrix.mul_assoc]
  bound := (sweep_norm hu X).trans h.bound

omit [NeZero d] in
theorem gate_site (R : Gate α d) (i : Fin (n+1)) :
    OnSite i (R.Rg i) ∧ OnSite i (R.Rg i)ᴴ :=
  ⟨fun M hM => (R.commute_siteHom_Rg (j := i) (Y := M) (fun a b => hM a b)).1.symm,
   fun M hM => (R.commute_siteHom_Rg (j := i) (Y := M) (fun a b => hM a b)).2.symm⟩

end Auxiliary

namespace Train

variable {η : Bond d} {R : Gate α d} {S : Gate γ d} [Nonempty α] [Nonempty γ]

def combine (T : Train η R) (T' : Train η S) : Train η (R.stack S) where
  B := T.B + T'.B
  C n b := if b then
      eB2 α (S.Rg (endSite true n)) * eA2 γ (T.C n true) * (eB2 α (S.Rg (endSite true n)))ᴴ
        + eB2 α (T'.C n true)
    else
      eA2 γ (T.C n false) +
        (eA2 γ (R.Rg (endSite false n)))ᴴ * eB2 α (T'.C n false) * eA2 γ (R.Rg (endSite false n))
  local_term n b := by
    cases b
    · refine ((T.local_term n false).left γ).add
        (((T'.local_term n false).right α).conjugate ?_ ((gate_site R _).1.left γ) ?_)
      · rw [← eA2_conjTranspose,← map_mul,(R.Rg_unitary _).1,map_one]
      · rw [← eA2_conjTranspose]
        exact (gate_site R _).2.left γ
    · have h := ((T.local_term n true).left γ).conjugate
        (U := (eB2 α (S.Rg (endSite true n)))ᴴ)
      rw [conjTranspose_conjTranspose] at h
      refine (h ?_ ?_ ((gate_site S _).1.right α)).add ((T'.local_term n true).right α)
      · rw [← eB2_conjTranspose,← map_mul,(S.Rg_unitary _).2,map_one]
      · rw [← eB2_conjTranspose]
        exact (gate_site S _).2.right α
  slide n := by
    have h₁ := ((T.slide n).map (eA2 γ)).add_right ((T'.local_term n false).site.first R)
    have h₂ := ((T'.slide n).map (eB2 α)).add_right ((T.local_term n true).site.last S)
    simp only [map_add,free,eA2_site,eB2_site,add_assoc] at h₁ h₂
    rw [add_comm (eB2 α (T'.C n false)),add_comm (eB2 α (T'.C n true))] at h₂
    rw [Gate.stack_Ug]
    exact h₂.mul_left h₁

def unit (η : Bond d) : Train η (Gate.unitGate d) where
  B := 0
  C _ _ := 0
  local_term _ _ := ⟨zero_onSite _,conjTranspose_zero,le_of_eq norm_zero⟩
  slide n := by rw [Gate.unitGate_Ug]; exact Commute.one_left _

def stackTrain (T : Train η R) : (n : ℕ) → Train η (R.pow n)
  | 0 => unit η
  | n+1 => T.combine (stackTrain T n)

theorem stackTrain_cost (T : Train η R) (n : ℕ) :
    (T.stackTrain n).B = (n:ℝ)*T.B := by
  induction n with
  | zero => simp [stackTrain,unit]
  | succ n ih =>
    change T.B + (T.stackTrain n).B = _
    rw [ih,Nat.cast_add,Nat.cast_one]
    ring

end Train
end Kpz.ThermalTransport
