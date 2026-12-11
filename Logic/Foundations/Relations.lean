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

def IsEquivalence {α : Type} (R : Relation α α) :=
  IsReflexive R ∧ IsSymmetric R ∧ IsTransitive R

end Foundations

end Logic
