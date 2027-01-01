-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
import X86Run.Boot.Main
/-! Starts a machine of the x86 model of github.com/anthropics/rattle, from reset. Nothing but a call: their own `x86-run --boot` does the same, but is linked to their model of Linux, which our version of Lean does not compile -/
def main : List String → IO Unit := X86.Boot.main
