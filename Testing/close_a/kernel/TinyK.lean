prelude
def T : Sort 2 := Sort 1
theorem idP : (p : Sort 0) → p → p := fun _ h => h
def K : Sort 1 → Sort 1 → Sort 1 := fun a _ => a
