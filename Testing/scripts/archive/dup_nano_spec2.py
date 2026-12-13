# second run of dup_unify.py (after dup_nano_spec.py): two def pairs and the RISC-V alignment lemmas
P = "Nano/Parser/"
GROUPS = [
    ("ParInv.v9w", P + "ParRep.lean", [P + "ParInvPair.lean:ParInv.v9w", P + "ParInvFlatM.lean:ParInv.cwC"]),
    ("ParRun.Frame.isFlat", P + "ParRun.lean", [P + "ParInvBuild.lean:ParRun.Frame.isFlat", P + "ParRunCInv.lean:ParRun.Frame.isFl"]),
    ("Proven.aligned_v", "Nano/Base/Riscv/Steps/Step.lean", ["Nano/Base/Riscv/Steps/GenMem.lean:Proven.G.aligned_v4'"]),
    ("Proven.aligned_p", "Nano/Base/Riscv/Steps/Step.lean", ["Nano/Base/Riscv/Steps/GenMem.lean:Proven.G.aligned_p4'"]),
]
