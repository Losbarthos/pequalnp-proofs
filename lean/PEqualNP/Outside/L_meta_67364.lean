import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67364
open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.or, [9, 10]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [14, 17]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.and, [2, 16]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.and, [4, 19]⟩,
    ⟨.and, [5, 20]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [27, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩,
    ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_67364

open PEqualNP.Outside.L_meta_67364 PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_67364 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18415064824 (6 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro x hx
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have checked : ∀ j : Fin 20, ((gateAt circuit j.val).inputs.all
        (fun i => decide (i < 12 + j.val))) = true := by decide +kernel
    intro j hj i hi
    exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)
