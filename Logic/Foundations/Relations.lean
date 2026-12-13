import Logic.Foundations.Pairs

namespace Logic

namespace Foundations

/- Definitions -/
def Relation (α β : Type) := α → β → Prop

def IsReflexive {α : Type} (R : Relation α α) :=
  ∀ x : α, R x x

def IsSymmetric {α : Type} (R : Relation α α) :=
  ∀ x y : α, R x y → R y x

def IsTransitive {α : Type} (R : Relation α α) :=
  ∀ x y z : α, R x y → R y z → R x z

def IsAntisymmetric {α : Type} (R : Relation α α) :=
  ∀ x y : α, R x y → R y x → x = y

def IsIrreflexive {α : Type} (R : Relation α α) :=
  ∀ x : α, ¬R x x

def IsAsymmetric {α : Type} (R : Relation α α) :=
  ∀ x y : α, R x y → ¬R y x

def IsTrichotomy {α : Type} (R : Relation α α) :=
  ∀ x y : α, R x y ∨ x = y ∨ R y x

def IsTotal {α : Type} (R : Relation α α) :=
  ∀ x y : α, R x y ∨ R y x


--
def IsEquivalence {α : Type} (R : Relation α α) :=
  IsReflexive R ∧ IsSymmetric R ∧ IsTransitive R

def IsPartialOrder {α : Type} (R : Relation α α) :=
  IsReflexive R ∧ IsTransitive R ∧ IsAntisymmetric R

def IsTotalOrder {α : Type} (R : Relation α α) :=
  IsPartialOrder R ∧ IsTotal R

def IsStrictPartialOrder {α : Type} (R : Relation α α) :=
  IsTransitive R ∧ IsIrreflexive R

def IsStrictTotalOrder {α : Type} (R : Relation α α) :=
  IsStrictPartialOrder R ∧ IsTrichotomy R

/- Theorems -/
theorem assym_to_irrefl {α : Type} (R : Relation α α) :
    IsAsymmetric R → IsIrreflexive R := by
  intro h
  unfold IsAsymmetric at h
  intro x hxx
  exact (h x x) hxx hxx

theorem trans_irrefl_to_asymm {α : Type} (R : Relation α α) :
    IsTransitive R → IsIrreflexive R → IsAsymmetric R := by
  intro ht hir
  unfold IsTransitive at ht
  unfold IsIrreflexive at hir
  intro x y h nh
  exact hir _ ((ht _ _ _) h nh)

/- Relations are pairs -/
def Relation.toPair {α β : Type} (R : Relation α β) :
  Pair α β → Prop := fun p => R p.first p.second

def Relation.fromPair {α β : Type} (P : Pair α β → Prop) :
  Relation α β := fun a b => P (Pair.mk a b)

theorem toPair_fromPair {α β : Type} (R : Relation α β) :
    Relation.fromPair (Relation.toPair R) = R := rfl

theorem fromPair_toPair {α β : Type} (P : Pair α β → Prop) :
    Relation.toPair (Relation.fromPair P) = P := rfl

end Foundations

end Logic
