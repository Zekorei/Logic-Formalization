import Logic.Foundations.Equality

namespace Logic

namespace Foundations

/- Definitions -/
inductive DepPair (α : Type) (β : α → Type) where
  | mk : (a : α) → β a → DepPair α β

def DepPair.first {α : Type} {β : α → Type}
    (p : DepPair α β) : α :=
  match p with
  | DepPair.mk a _b => a

def DepPair.second {α : Type} {β : α → Type}
    (p : DepPair α β) : β p.first :=
  match p with
  | DepPair.mk _a b => b

inductive Pair (α β : Type) where
  | mk : α → β → Pair α β

def Pair.first {α β : Type} : Pair α β → α
  | Pair.mk a _b => a

def Pair.second {α β : Type} : Pair α β → β
  | Pair.mk _a b => b

def Pair.toDepPair {α β : Type} :
    Pair α β → DepPair α (fun _ => β)
  | Pair.mk a b => DepPair.mk a b

def DepPair.toPair {α β : Type} :
    DepPair α (fun _ => β) → Pair α β
  | DepPair.mk a b => Pair.mk a b

/- Theorems -/
theorem deppair_eq_iff {α : Type} {β : α → Type}
    {a c : α} {b : β a} {d : β c} :
    DepPair.mk a b = DepPair.mk c d ↔ ∃ h : a = c, h ▸ b = d := by
  constructor
  . intro hp
    have hf : a = c := by simpa [DepPair.first] using congrArg DepPair.first hp
    have hf' := hf
    cases hf
    have hs := congrArgDep DepPair.second hp
    dsimp [DepPair.second] at hs
    have hs := eq_of_heq hs
    exact ⟨hf', hs⟩
  . intro hq
    obtain ⟨hf, hr⟩ := hq
    cases hf
    dsimp at hr
    exact congrArg (DepPair.mk a) hr

theorem deppair_first {α : Type} {β : α → Type} {a : α} {b : β a} :
    (DepPair.mk a b).first = a := rfl

theorem deppair_second {α : Type} {β : α → Type} {a : α} {b : β a} :
    (DepPair.mk a b).second = b := rfl

theorem deppair_ext {α : Type} {β : α → Type} {p q : DepPair α β} :
    p = q ↔ ∃ h : p.first = q.first, h ▸ p.second = q.second := by
  constructor
  . intro hp
    have hf := congrArg DepPair.first hp
    have hs := congrArgDep DepPair.second hp
    subst hp
    exact ⟨hf, eq_of_heq hs⟩
  . intro hq
    obtain ⟨hf, hs⟩ := hq
    cases p with
    | mk a b =>
      cases q with
      | mk c d =>
        dsimp [DepPair.first] at hf
        dsimp [DepPair.second] at hs
        subst hf
        exact congrArg (DepPair.mk a) hs

theorem deppair_reconstr {α : Type} {β : α → Type} {p : DepPair α β} :
    p = DepPair.mk p.first p.second := by
  have hpf : p.first = (DepPair.mk p.first p.second).first := rfl
  have hps : p.second = (DepPair.mk p.first p.second).second := rfl
  exact deppair_ext.mpr ⟨hpf, hps⟩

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

/- Pair-Dependent Pair equivalences when second component is independent -/
theorem pair_to_deppair_to_pair {α β : Type} {p : Pair α β} :
    p = DepPair.toPair (Pair.toDepPair p) := rfl

theorem deppair_to_pair_to_deppair {α β : Type} {p : DepPair α (fun _ => β)} :
    p = Pair.toDepPair (DepPair.toPair p) := rfl

end Foundations

end Logic
