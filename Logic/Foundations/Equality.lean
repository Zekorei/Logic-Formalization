universe u v w

namespace Logic

namespace Foundations

theorem congrArg₂
    {α : Sort u} {β : Sort v} {γ : Sort w}
    (f : α → β → γ)
    {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') :
    f a b = f a' b' :=
  congr (congrArg f ha) hb

theorem congrArgDep
    {α : Sort u} {γ : α → Sort v}
    (f : (x : α) → γ x)
    {a c : α}
    (h : a = c) :
    f a ≍ f c := by
  cases h
  rfl

end Foundations

end Logic
