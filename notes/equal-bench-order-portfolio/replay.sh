#!/usr/bin/env bash
set -euo pipefail

study=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
source_dir=${1:-"$study/../../lean"}
source_dir=$(cd -- "$source_dir" && pwd)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
library_path=${2:-$(cd -- "$source_dir" && env -u LEAN_PATH lake env printenv LEAN_PATH)}
work=$(mktemp -d "${TMPDIR:-/tmp}/pnp-order-lean.XXXXXXXX")
mkdir -p "$work/PEqualNP/Defs" "$work/PEqualNP/Outside"

# Replay against the published template semantics and the unmodified soundness source.
test "$(git hash-object "$source_dir/PEqualNP/Defs/UniformTemplate.lean")" = 2ff1e2e0e20e270070e80b8ab5e9918b8a5e88c7
test "$(git hash-object "$source_dir/PEqualNP/Outside/L_lib_7508.lean")" = c98ca70e9120eb88af2ab7fd0d5e0ac5c5f93905
cp "$source_dir/PEqualNP/Defs/UniformTemplate.lean" "$work/PEqualNP/Defs/"
cp "$source_dir/PEqualNP/Outside/L_lib_7508.lean" "$work/PEqualNP/Outside/"
cp "$study/ReplayDefs.lean" "$work/PEqualNP/Defs.lean"
for mod in OrderPortfolio ReverseMask VerifiedPortfolio PortfolioWitness AuditPortfolio \
           RepairFamily RepairExamples AuditRepair CliqueGlue AuditClique \
           RoundEncoding VertexMachine VertexEquivalence BranchMachine AuditVertex \
           FirstTrialSets FirstTrialPaint BipartiteGuarantee SharpClock AuditFirstTrial \
           ConvergenceMeasure SingleFrontier ClashBudget Convergence LiteralConvergence AuditConvergence \
           LowerTransfer AuditLowerTransfer PendantMask PendantMaskExamples AuditPendantMask \
           PendantClass AuditPendantClass PendantTrial AuditPendantTrial \
           PendantFirstReset AuditPendantFirstReset PendantRetryGrowth PendantRetryReset \
           PendantSharp AuditPendantSharp; do
    cp "$study/$mod.lean" "$work/"
done

cd -- "$work"
export LEAN_PATH="$work:$library_path"
lean --version
for mod in PEqualNP/Defs/UniformTemplate PEqualNP/Defs PEqualNP/Outside/L_lib_7508 \
           OrderPortfolio ReverseMask VerifiedPortfolio PortfolioWitness RepairFamily RepairExamples CliqueGlue \
           RoundEncoding VertexMachine VertexEquivalence BranchMachine \
           FirstTrialSets FirstTrialPaint BipartiteGuarantee SharpClock \
           ConvergenceMeasure SingleFrontier ClashBudget Convergence LiteralConvergence PendantMask \
           PendantMaskExamples LowerTransfer PendantClass PendantTrial PendantFirstReset \
           PendantRetryGrowth PendantRetryReset PendantSharp; do
    lean -j 1 -M 2400 -o "$mod.olean" "$mod.lean"
done
lean -j 1 -M 2400 AuditPortfolio.lean
lean -j 1 -M 2400 AuditRepair.lean
lean -j 1 -M 2400 AuditClique.lean
lean -j 1 -M 2400 AuditVertex.lean
lean -j 1 -M 2400 AuditFirstTrial.lean
lean -j 1 -M 2400 AuditConvergence.lean
lean -j 1 -M 2400 AuditPendantMask.lean
lean -j 1 -M 2400 AuditLowerTransfer.lean
lean -j 1 -M 2400 AuditPendantClass.lean
lean -j 1 -M 2400 AuditPendantTrial.lean
lean -j 1 -M 2400 AuditPendantFirstReset.lean
lean -j 1 -M 2400 AuditPendantSharp.lean
