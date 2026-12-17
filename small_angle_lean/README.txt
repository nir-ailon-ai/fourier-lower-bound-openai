A Lower Bound for Small Fourier Components in Orthogonal Computation
Lean source distribution

The entry point is FourierLowerBound/Main.lean, theorem
FourierLowerBound.V2.physical_one_twelfth. STATUS.txt describes the
proof and its scope. AlternateOuter.txt explains the main difference
from the manuscript. The code proves the full 1/12 theorem.

Install Git, Bash, and Elan, then run these commands from this directory.

    lake exe cache get
    bash check.sh --replay

The first command downloads the pinned dependencies and the mathlib
binary cache. A first build needs network access. The package uses
Lean 4.36.0. This archive contains the checked project sources, with
the workspace's local mathlib path replaced by the same pinned Git
revision for portability. Toolchain binaries and dependencies are
excluded. The included build.log was generated in the original workspace.

The build prints the exact theorem and the list of axioms used. The
expected list is propext, Classical.choice and Quot.sound. A successful
replay exits with status zero. The main proof has no additional
spectral assumptions.
