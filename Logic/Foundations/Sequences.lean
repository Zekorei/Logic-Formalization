import logic.Foundations.Equality
import Logic.Foundations.NaturalNumbers

namespace Logic

namespace Foundations

/- Definitions -/
inductive Sequence (α : Type) where
  | nil : Sequence α
  | cons : α → Sequence α → Sequence α

def len {α : Type} : Sequence α → Nat
  | Sequence.nil => Z
  | Sequence.cons _a s => S (len s)

def index {α : Type}
    (s : Sequence α) (i : Nat)
    (h : lt i (len s)) : α :=
  match s with
  | Sequence.nil => by
      exfalso
      unfold lt at h
      unfold le at h
      obtain ⟨c, hc⟩ := h
      have hs : S (i +ₙ c) = Z := hc
      exact zero_is_not_a_succ (Eq.symm hs)
  | Sequence.cons a tail =>
    match i with
    | Z => a
    | S j => index tail j (by
      dsimp [len] at h
      exact lt_cancel_succ h)

/- Theorems -/

theorem zero_valid_index {α : Type}
    {a : α} {s : Sequence α} :
    Z <ₙ len (Sequence.cons a s) := zero_lt_succ

theorem index_zero {α : Type}
    (a : α) (s : Sequence α) :
    index (Sequence.cons a s) Z zero_valid_index = a := rfl

theorem succ_valid_index {α : Type}
    {a : α} {s : Sequence α} {i : Nat}
    (h : S i <ₙ len (Sequence.cons a s)) :
    i <ₙ len s := lt_cancel_succ h

theorem succ_index {α : Type}
    {a : α} {s : Sequence α} {i : Nat}
    (h : S i <ₙ len (Sequence.cons a s)) :
    index (Sequence.cons a s) (S i) h = index s i (succ_valid_index h) := rfl

theorem len_cons {α : Type} {s : Sequence α} :
    ∀ a, len (Sequence.cons a s) = S (len s) := fun _ => rfl

theorem nil_seq_is_len_zero {α : Type} (s : Sequence α) :
    s = Sequence.nil → len s = Z := congrArg len

theorem len_zero_is_nil_seq {α : Type} (s : Sequence α) :
    len s = Z → s = Sequence.nil := by
  induction s with
  | nil => exact fun _ => rfl
  | cons a xs =>
    intro h
    exfalso
    rw [len] at h
    exact zero_is_not_a_succ (Eq.symm h)

theorem nil_seq_iff_len_zero {α : Type} (s : Sequence α) :
    s = Sequence.nil ↔ len s = Z :=
  ⟨nil_seq_is_len_zero s, len_zero_is_nil_seq s⟩

/- Sequences which agree on every element are equal -/
theorem sequence_ext {α : Type}
    {s t : Sequence α}
    (hlen : len s = len t)
    (hidx : ∀ (i : Nat) (hs : i <ₙ len s) (ht : i <ₙ len t),
      (index s i hs = index t i ht)) :
    s = t := by
  revert t
  induction s with
  | nil =>
    intro t hlen _hidx
    exact Eq.symm (len_zero_is_nil_seq t (Eq.symm hlen))
  | cons a xs ih =>
    intro t
    cases t with
    | nil =>
      intro hlen hidx
      exfalso
      unfold len at hlen
      exact zero_is_not_a_succ (Eq.symm hlen)
    | cons b ys =>
      intro hlen hidx
      unfold len at hlen
      have ab : a = b := by
        have g := hidx Z zero_lt_succ zero_lt_succ
        dsimp [index] at g
        exact g
      have xsys : xs = ys := by
        apply ih
        exact succ_inj hlen
        intro i hs ht
        rw [lt_iff_succ] at ht hs
        rw [Eq.symm (len_cons a)] at ht
        rw [Eq.symm (len_cons b)] at hs
        exact hidx S i hs ht
      exact congrArg₂ Sequence.cons ab xsys

end Foundations

end Logic
