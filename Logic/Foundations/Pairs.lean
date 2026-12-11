namespace Logic

namespace Foundations

/- Definitions -/
inductive Pair (α β : Type) where
  | mk : α → β → Pair α β

def Pair.first {α β : Type} : Pair α β → α
  | Pair.mk a _b => a

def Pair.second {α β : Type} : Pair α β → β
  | Pair.mk _a b => b

/- Theorems -/

theorem pair_eq_iff {α β : Type} {a c : α} {b d : β} :
    Pair.mk a b = Pair.mk c d ↔ a = c ∧ b = d := by
  have eq_imp_pair : a = c ∧ b = d → Pair.mk a b = Pair.mk c d := by
    intro h
    rcases h with ⟨ac, bd⟩
    rw [ac, bd]
  exact Iff.intro Pair.mk.inj eq_imp_pair

theorem pair_first {α β : Type} {a : α} {b : β} :
    (Pair.mk a b).first = a := rfl

theorem pair_second {α β : Type} {a : α} {b : β} :
    (Pair.mk a b).second = b := rfl

theorem pair_ext {α β : Type} {p q : Pair α β} :
    p = q ↔ p.first = q.first ∧ p.second = q.second := by
  have himp : p = q → p.first = q.first ∧ p.second = q.second := by
    intro h
    exact ⟨congrArg Pair.first h, congrArg Pair.second h⟩
  have hpmi : p.first = q.first ∧ p.second = q.second → p = q := by
    intro h
    rcases h with ⟨f, s⟩
    cases p with
    | mk a b =>
      cases q with
      | mk c d =>
        dsimp [Pair.first] at f
        dsimp [Pair.second] at s
        exact pair_eq_iff.mpr ⟨f, s⟩
  exact ⟨himp, hpmi⟩

/-
Alternate proof using term based construction

theorem pair_ext' {α β : Type} {p q : Pair α β} :
    p = q ↔ p.first = q.first ∧ p.second = q.second :=
  Iff.intro
    (fun h => And.intro
      (congrArg Pair.first h)
      (congrArg Pair.second h))
    (Pair.rec
      (motive := fun p : Pair α β =>
        ∀ q : Pair α β, p.first = q.first ∧ p.second = q.second → p = q)
      (fun a b q h =>
        Pair.rec
          (motive := fun q : Pair α β =>
            a = q.first ∧ b = q.second → Pair.mk a b = q)
          (fun _c _d h => pair_eq_iff.mpr h)
          q h)
      p q)
-/

theorem pair_reconstr {α β : Type} {p : Pair α β} :
    p = Pair.mk p.first p.second := by
  have hpf : p.first = (Pair.mk p.first p.second).first := rfl
  have hps : p.second = (Pair.mk p.first p.second).second := rfl
  exact pair_ext.mpr ⟨hpf, hps⟩

end Foundations

end Logic
