#!/usr/bin/env python3
"""Strict, route-specific RECT-H2 source checks, NOT an official H2 solution."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PREFIX = "ResearchVerification.Friedland.RectH2."
MODULES = [
  [
    "ExactTarget",
    "ResearchVerification.Friedland.RectH2",
    [
      "expected_eq",
      "bounded_of_complex",
      "exact_of_complex"
    ],
    []
  ],
  [
    "LocalParameters",
    "ResearchVerification.Friedland.RectH2.LocalParameters",
    [
      "signed_identities",
      "classify",
      "joint_capacity"
    ],
    [
      "ExactTarget"
    ]
  ],
  [
    "NarrowStrip",
    "ResearchVerification.Friedland.RectH2.NarrowStrip",
    [
      "rank_budget",
      "adjacent_rank_upper",
      "width_gap_le",
      "not_adjacent",
      "split"
    ],
    [
      "LocalParameters"
    ]
  ],
  [
    "SecondaryArithmetic",
    "ResearchVerification.Friedland.RectH2.SecondaryArithmetic",
    [
      "quotient_at_least_three",
      "template_bounds",
      "high_counts",
      "low_counts",
      "secondary_defect",
      "primary_rank_identity",
      "contraction_dimension"
    ],
    [
      "LocalParameters"
    ]
  ],
  [
    "PartialTangent",
    "ResearchVerification.Friedland.RectH2.PartialTangent",
    [
      "reindex_labels",
      "action",
      "at_iff_surjective",
      "eval_matrix"
    ],
    [
      "ExactTarget"
    ]
  ],
  [
    "SupportedGluing",
    "ResearchVerification.Friedland.RectH2.SupportedGluing",
    [
      "common_factors",
      "glue_at",
      "two_blocks"
    ],
    [
      "PartialTangent"
    ]
  ],
  [
    "PathPencil",
    "ResearchVerification.Friedland.RectH2.PathPencil",
    [
      "next_row",
      "alternating",
      "kernel_iff",
      "lift_supported",
      "lift_kernel",
      "lift_injective",
      "exists_lift",
      "kernelEquiv",
      "cokernelEquiv"
    ],
    [
      "SecondaryArithmetic"
    ]
  ],
  [
    "CanonicalMatrix",
    "ResearchVerification.Friedland.RectH2.CanonicalMatrix",
    [
      "pad_supported",
      "pad_at",
      "select_sum",
      "action",
      "kernel_iff",
      "transpose_entry",
      "actual_kernel_parameters"
    ],
    [
      "PathPencil"
    ]
  ],
  [
    "PaperAssembly",
    "ResearchVerification.Friedland.RectH2.PaperAssembly",
    [
      "local_of_paper_gates",
      "complex_of_paper_gates",
      "exact_of_paper_gates"
    ],
    [
      "NarrowStrip",
      "SecondaryArithmetic",
      "SupportedGluing"
    ]
  ],
  [
    "CastlingIdentity",
    "ResearchVerification.Friedland.RectH2.CastlingIdentity",
    [
      "intersectionEquiv",
      "fixed_rank_identity",
      "fixed_castling",
      "reflected_outer_cut"
    ],
    [
      "SecondaryArithmetic"
    ]
  ],
  [
    "PathDimensions",
    "ResearchVerification.Friedland.RectH2.PathDimensions",
    [
      "pad_finiteLift",
      "finiteLift_kernel",
      "toKernel",
      "toKernel_bijective",
      "finiteKernelEquiv",
      "kernel_dimension",
      "rank_dimension",
      "cokernel_dimension"
    ],
    [
      "CanonicalMatrix"
    ]
  ],
  [
    "FiniteDeformation",
    "ResearchVerification.Friedland.RectH2.FiniteDeformation",
    [
      "transpose_surjective",
      "injective_of_transpose_surjective",
      "nonzero_specialization",
      "stack_zero",
      "eval_stack",
      "injective_of_zero",
      "finite_lift",
      "projected_kernel",
      "eval_pencil",
      "projected_pencil_lift"
    ],
    []
  ],
  [
    "LoewnerNormal",
    "ResearchVerification.Friedland.RectH2.LoewnerNormal",
    [
      "first_action",
      "second_action",
      "third_action",
      "conormal_iff",
      "slice_diagonal",
      "left_label",
      "right_label",
      "conic_left",
      "conic_right",
      "loewner_offdiag",
      "conic_divided_diff",
      "laurent_divided_diff"
    ],
    ["PartialTangent"]
  ],
  [
    "LaurentProjection",
    "ResearchVerification.Friedland.RectH2.LaurentProjection",
    [
      "actual_weight",
      "weight_eq",
      "project_weight",
      "two_surviving_terms"
    ],
    ["LoewnerNormal"]
  ],
  [
    "WeightedMoments",
    "ResearchVerification.Friedland.RectH2.WeightedMoments",
    [
      "row_injective",
      "row_ne_col",
      "row_ne_one",
      "eval_one",
      "eval_inverse",
      "eval_two",
      "selected_moment",
      "moment_zero",
      "moment_one",
      "moment_inverse",
      "moment_two"
    ],
    ["ExactTarget"]
  ],
  [
    "EvaluationChart",
    "ResearchVerification.Friedland.RectH2.EvaluationChart",
    [
      "support_injective",
      "support_left_inverse",
      "exists_chart"
    ],
    ["WeightedMoments", "FiniteDeformation"]
  ],
  [
    "ActualNormalProjection",
    "ResearchVerification.Friedland.RectH2.ActualNormalProjection",
    [
      "slice_factorization",
      "actual_identity",
      "projected_equation",
      "base_moments"
    ],
    ["LoewnerNormal"]
  ],
  [
    "LinearRado",
    "ResearchVerification.Friedland.RectH2.LinearRado",
    [
      "le_join",
      "join_le",
      "join_mono",
      "join_empty",
      "join_singleton",
      "join_union",
      "join_quotient",
      "quotient_budget",
      "merge_selection",
      "rado_aux",
      "independent_representatives"
    ],
    ["CastlingIdentity"]
  ],
  [
    "SupportDimension",
    "ResearchVerification.Friedland.RectH2.SupportDimension",
    [
      "supported_mono",
      "supported_inter",
      "supported_sup_le",
      "supported_empty",
      "supported_univ",
      "supermodular",
      "convex_of_symmetry",
      "convex_diagonal_bound",
      "support_card_bound"
    ],
    ["LinearRado"]
  ],
  [
    "DiagonalCompletion",
    "ResearchVerification.Friedland.RectH2.DiagonalCompletion",
    [
      "coannihilator_join",
      "test_rank_identity",
      "augment_join",
      "augmentEquiv",
      "augment_finrank",
      "separate_of_support_bound",
      "symmetric_diagonal_completion"
    ],
    ["LinearRado", "SupportDimension"]
  ],
  [
    "RightStackedRank",
    "ResearchVerification.Friedland.RectH2.RightStackedRank",
    [
      "pair_injective",
      "row_ne_pair",
      "stack_first",
      "stack_second",
      "selected_inverse",
      "stacked_full_rank",
      "annihilates_basis",
      "basis_injective",
      "chart_cardinality",
      "exact_right_kernel"
    ],
    ["WeightedMoments", "FiniteDeformation"]
  ],
  [
    "LeftStackedRank",
    "ResearchVerification.Friedland.RectH2.LeftStackedRank",
    [
      "nodal_constant",
      "nodal_reduce",
      "first_entry",
      "second_entry",
      "actual_final_column",
      "final_column_entry",
      "first_final_nonzero",
      "left_stack_independent",
      "left_stack_full_rank"
    ],
    ["EvaluationChart", "RightStackedRank", "FiniteDeformation"]
  ],
  [
    "LeftKernel",
    "ResearchVerification.Friedland.RectH2.LeftKernel",
    [
      "col_injective",
      "columns_left_inverse",
      "columns_injective",
      "annihilates_columns",
      "left_cardinality",
      "exact_left_kernel"
    ],
    ["LeftStackedRank", "WeightedMoments"]
  ],
  [
    "ActualPathBlocks",
    "ResearchVerification.Friedland.RectH2.ActualPathBlocks",
    [
      "right_select",
      "left_select",
      "left_outside",
      "low_injective",
      "high_injective",
      "low_product",
      "high_product",
      "block_action",
      "paired_zero_iff",
      "actual_kernel_parameters",
      "actual_projected_paired"
    ],
    ["WeightedMoments", "LaurentProjection", "PathDimensions"]
  ],
  [
    "GroupedPathKernel",
    "ResearchVerification.Friedland.RectH2.GroupedPathKernel",
    [
      "pairedLin",
      "blockKernelEquiv",
      "grouped_kernel_dimension",
      "injective_of_ordered_lengths",
      "grouped_kernel_dimension_of_reverse"
    ],
    ["ActualPathBlocks", "PathDimensions"]
  ],
  [
    "DiagonalEvaluation",
    "ResearchVerification.Friedland.RectH2.DiagonalEvaluation",
    [
      "parameter_sum",
      "single_antidiagonal",
      "sum_over_left",
      "actual_factorization",
      "detect_block",
      "group_entry",
      "actual_diagonal_injective"
    ],
    ["ActualPathBlocks"]
  ],
  [
    "DiagonalDetector",
    "ResearchVerification.Friedland.RectH2.DiagonalDetector",
    ["map_symbolicNodal","evaluate_numerator","spike_nodal","spike_numerator","numerator_nonzero","lagrange_detector","goodNodes_nonzero","exists_good_nodes"],
    ["DiagonalEvaluation", "LeftStackedRank"]
  ],
  [
    "LagrangeRightChart",
    "ResearchVerification.Friedland.RectH2.LagrangeRightChart",
    ["eval_fin","local_basis_eval","chart_right_inverse","chart_left_inverse","selected_lagrange","selected_off_group","globalGood_nonzero","exists_global_nodes","exists_actual_right_detector"],
    ["DiagonalDetector", "RightStackedRank", "EvaluationChart"]
  ],
  [
    "GenericRankOpen",
    "ResearchVerification.Friedland.RectH2.GenericRankOpen",
    ["rank_compression","rank_bound_polynomial","exists_rank_maximum","simultaneous_rank_bounds","simultaneous_maximal_ranks","equal_rank_at_common_maximum"],
    ["FiniteDeformation"]
  ],
  [
    "PolynomialRightChart",
    "ResearchVerification.Friedland.RectH2.PolynomialRightChart",
    ["eval_polyChart","eval_chartDet","chartDet_nonzero","eval_inverseNumerator","eval_diagonalNumerator"],
    ["LagrangeRightChart","GenericRankOpen"]
  ],
  [
    "RightChartPermutation",
    "ResearchVerification.Friedland.RectH2.RightChartPermutation",
    ["evaluation_permute","inverse_permute","diagonal_permute","projection_permute","actual_diagonal_permute","supported_permute","support_finrank_permute"],
    ["LagrangeRightChart","SupportDimension"]
  ],
  [
    "SupportRankBridge",
    "ResearchVerification.Friedland.RectH2.SupportRankBridge",
    ["outside_ker","support_rank_identity","cleared_support_rank","simultaneous_support_minima","equal_support_at_common_minimum"],
    ["GenericRankOpen","DiagonalCompletion","RightChartPermutation"]
  ],
  [
    "ActualSupportRank",
    "ResearchVerification.Friedland.RectH2.ActualSupportRank",
    ["eval_supportMatrix","actual_support_rank","exists_injective_columns"],
    ["PolynomialRightChart","SupportRankBridge","GroupedPathKernel"]
  ],
  [
    "RegularRightChart",
    "ResearchVerification.Friedland.RectH2.RegularRightChart",
    ["node_permute","weight_permute","eval_nodeGood","nodeGood_nonzero","regularPoly_nonzero","regular_iff","canonical_left_inverse","canonical_unique","regular_permute","canonical_inverse_permute"],
    ["PolynomialRightChart","RightChartPermutation"]
  ],
  [
    "ActualGenericCompletion",
    "ResearchVerification.Friedland.RectH2.ActualGenericCompletion",
    ["exists_support_perm","canonical_support_rank","exists_common_minimum","canonical_columns_permute","canonical_support_permute","minimum_symmetry","regular_injective_witness","minimum_injective","exists_actual_scalar_tests"],
    ["ActualSupportRank","RegularRightChart"]
  ],
  [
    "SharedWeightOpen",
    "ResearchVerification.Friedland.RectH2.SharedWeightOpen",
    ["dual_as_sum","eval_testMatrix","full_rank_iff","exists_weight_witness","exists_weights_with_open","exists_actual_weights_with_open"],
    ["ActualGenericCompletion"]
  ],
  [
    "LeftRankOpen",
    "ResearchVerification.Friedland.RectH2.LeftRankOpen",
    ["eval_leftEvalPoly","eval_leftDet","eval_leftStackPoly","exists_left_rank_open","exact_generic_left_kernel"],
    ["LeftKernel","SharedWeightOpen"]
  ],
  [
    "JointEvaluationChart",
    "ResearchVerification.Friedland.RectH2.JointEvaluationChart",
    ["extend_nodes","shared_diagonal","exists_joint_chart"],
    ["LeftRankOpen"]
  ],
  [
    "ResidualFactorization",
    "ResearchVerification.Friedland.RectH2.ResidualFactorization",
    ["reconstruct_columns","factor_two_sided","factor_of_stacked","actual_factorization","residual_zero_of_projection_and_diagonal","diagonal_reindex","exists_residual_elimination_chart"],
    ["JointEvaluationChart"]
  ],
  [
    "ConormalElimination",
    "ResearchVerification.Friedland.RectH2.ConormalElimination",
    ["slice_left_zero","slice_right_zero","slice_recover","conormal_weight","conormal_auxiliary","conormal_base_zero"],
    ["ActualNormalProjection","ResidualFactorization"]
  ],
  [
    "ChartFactorBases",
    "ResearchVerification.Friedland.RectH2.ChartFactorBases",
    ["select_product","select_same","select_disjoint","leftFree_injective","rightFree_injective","leftFree_disjoint","rightFree_disjoint","left_factors","right_factors","stack_mul_zero","right_stack_eq","moment_to_stacks"],
    ["ActualNormalProjection","ResidualFactorization"]
  ],
  [
    "ConormalFiniteLift",
    "ResearchVerification.Friedland.RectH2.ConormalFiniteLift",
    ["slice_add","slice_smul","laurent_add","laurent_smul","auxiliary_zero_iff","eval_polyFirst","eval_primary","exists_actual_tangent"],
    ["ConormalElimination","ChartFactorBases"]
  ],
  [
    "LocalPathWitness",
    "ResearchVerification.Friedland.RectH2.LocalPathWitness",
    ["spans_of_joint_path_chart","reindex_axes","witness_of_paths"],
    ["ConormalFiniteLift"]
  ],
  [
    "UnequalFloorWitness",
    "ResearchVerification.Friedland.RectH2.UnequalFloorWitness",
    ["index_card","factor_card","binary_sum","positive_sum","binary_le_one","one_le_positive","binary_positive_witness","unequal_gate","exact_of_four_gates"],
    ["LocalPathWitness","PaperAssembly"]
  ],
  [
    "DenseInverseLift",
    "ResearchVerification.Friedland.RectH2.DenseInverseLift",
    ["inverse_divided","inverse_weight","base_recover","projectedSlice_zero","eval_inverseFirst","eval_inversePrimary","exists_inverse_tangent"],
    ["ConormalFiniteLift"]
  ],
  [
    "DenseSupportMoments",
    "ResearchVerification.Friedland.RectH2.DenseSupportMoments",
    ["first_ne_high","factor_annihilator","factor_left_inverse","weighted_action","plain_action","three_moments_zero","three_moments_columns","reciprocal_cross_kill"],
    ["DenseInverseLift"]
  ],
  [
    "DenseSupportWitness",
    "ResearchVerification.Friedland.RectH2.DenseSupportWitness",
    ["spans_of_supports","witness_of_supports","small_le_two","small_input_card","small_output_card","dense_gate","exact_of_three_gates"],
    ["DenseSupportMoments","UnequalFloorWitness"]
  ],
  [
    "AlignedSingleProduct",
    "ResearchVerification.Friedland.RectH2.AlignedSingleProduct",
    ["selector_leftInverse","surjective_of_right_inverses","exists_surjective_bridge","matrix_dimension","exists_kernel_dimension","aligned_budget"],
    ["LocalParameters","ActualPathBlocks"]
  ],
  [
    "RationalPoleProjection",
    "ResearchVerification.Friedland.RectH2.RationalPoleProjection",
    ["pole_divided","divided_pole_weight","divided_repair_weight","project_pole","project_repair","free_selected_moment","free_preserves_moments"],
    ["ActualPathBlocks","ConormalElimination"]
  ],
  [
    "MatrixPencilLift",
    "ResearchVerification.Friedland.RectH2.MatrixPencilLift",
    ["projected_linear_pencil","projected_matrix_pencil"],
    ["FiniteDeformation"]
  ],
  [
    "GeneralDirectionLift",
    "ResearchVerification.Friedland.RectH2.GeneralDirectionLift",
    ["divided_add","divided_smul","auxiliary_zero_iff","eval_polyFirst","eval_primary","conormal_base_zero","exists_actual_tangent"],
    ["ConormalFiniteLift"]
  ],
  [
    "OrderedPathWitness",
    "ResearchVerification.Friedland.RectH2.OrderedPathWitness",
    ["ordered_witness","reverse_budget","reverse_witness","balanced_sum","balanced_bounds","balanced_floor_witness","equal_floor_zero_witness","global_path_parameters","full_owner_witness","euclidean_balanced_counts","floor_cap_of_ratio","global_simple_floor_exact"],
    ["UnequalFloorWitness"]
  ],
  [
    "PoleRepairLift",
    "ResearchVerification.Friedland.RectH2.PoleRepairLift",
    ["free_projected_paired","divided_direction_add","base_direction_weight","exists_tangent_of_projected_repair"],
    ["RationalPoleProjection","MatrixPencilLift","GeneralDirectionLift","GroupedPathKernel"]
  ],
  [
    "AdjacentPlane",
    "ResearchVerification.Friedland.RectH2.AdjacentPlane",
    ["adjacent_rank","plane_diagonal"],
    ["NarrowStrip"]
  ],
  [
    "AdjacentCross",
    "ResearchVerification.Friedland.RectH2.AdjacentCross",
    ["eval_cross","plane_cross_three"],
    ["AdjacentPlane","FiniteDeformation"]
  ],
  [
    "AdjacentSeeds",
    "ResearchVerification.Friedland.RectH2.AdjacentSeeds",
    ["triple_diagonal","triple_plane_cross"],
    ["AdjacentCross","PartialTangent"]
  ],
  [
    "SharedColumnGluing",
    "ResearchVerification.Friedland.RectH2.SharedColumnGluing",
    ["sum_fiber_mul","sum_shared_mul","cross_left_action","cross_right_action","glue_at"],
    ["AdjacentCross","LoewnerNormal"]
  ],
  [
    "SharedColumnOpen",
    "ResearchVerification.Friedland.RectH2.SharedColumnOpen",
    ["diagonal_certificate","cross_certificate","common_tuple","amplify"],
    ["SharedColumnGluing"]
  ],
  [
    "AdjacentWidth",
    "ResearchVerification.Friedland.RectH2.AdjacentWidth",
    ["reindex_span","cross_swap","width_card","points_card","diagonal","cross","block_span","adjacent_complex","adjacent_exact"],
    ["SharedColumnOpen","AdjacentSeeds"]
  ],
  ["PoleInterpolation","ResearchVerification.Friedland.RectH2.PoleInterpolation",["constant_residues_zero","interpolation_surjective"],["RationalPoleProjection"]],
  ["PoleQuartic","ResearchVerification.Friedland.RectH2.PoleQuartic",["avoid_bad_parameters","prescribed_quartic","disjoint_quartics","coalesced_right_prescription"],["PoleInterpolation"]],
  ["PoleFinitePerturbation","ResearchVerification.Friedland.RectH2.PoleFinitePerturbation",["rank_persists","exists_nonzero_rank","separated_right_rank","rank_with_separation","moving_right_rank"],["PoleQuartic","GenericRankOpen"]],
  ["TriangularPoleInterpolation","ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation",["eval_fin_le","pole_degree","pole_at_node","pole_identity","pole_residual","pole_top_five","high_degree","high_at_node","high_identity","high_residual"],["PoleFinitePerturbation","LagrangeRightChart"]],
  ["TriangularRightChart","ResearchVerification.Friedland.RectH2.TriangularRightChart",["high_action","low_action","chart_injective","exists_inverse","inverse_pole_entry","selected_pole_entry"],["TriangularPoleInterpolation"]],
  ["TriangularLeftChart","ResearchVerification.Friedland.RectH2.TriangularLeftChart",["high_action","low_action","chart_injective","exists_inverse","inverse_coordinates","inverse_pole","inverse_donor"],["TriangularPoleInterpolation"]]
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def execute(cmd, log, env):
    print("RUN", " ".join(map(str, cmd)), flush=True)
    with log.open("w", encoding="utf-8") as out:
        process = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   env=env, text=True, encoding="utf-8", errors="replace")
        assert process.stdout is not None
        for line in process.stdout:
            print(line, end="", flush=True)
            out.write(line)
        return process.wait()


def audit(log, decls):
    source = log.read_text(encoding="utf-8")
    results = {}
    for name in decls:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",
                          source, re.S)
        if match:
            axioms = {a.strip() for a in match.group(1).split(",") if a.strip()}
        elif "'" + name + "' does not depend on any axioms" in source:
            axioms = set()
        else:
            raise ValueError("missing axiom evidence: " + name)
        if not axioms <= ALLOWED:
            raise ValueError("forbidden axiom: " + name + ": " + str(axioms))
        results[name] = sorted(axioms)
        print("RECT_H2_AXIOMS_OK", name, flush=True)
    return results


def build_plan(root, registry):
    """Derive the current DAG and audit inventory from active Lean sources."""
    directory = root / PREFIX.rstrip(".").replace(".", "/")
    sources = {p.stem: p for p in sorted(directory.glob("*.lean"))}
    baseline = {m[0]: m for m in registry}
    missing = sorted(set(baseline) - set(sources))
    if missing:
        raise ValueError("missing registered modules: " + ", ".join(missing))
    records = {}
    for name, path in sources.items():
        if path.is_symlink():
            raise ValueError("refuse symlinked Lean source: " + str(path))
        src = path.read_text(encoding="utf-8")
        namespaces = re.findall(r"(?m)^namespace\s+([A-Za-z0-9_'.]+)\s*$", src)
        ns = baseline[name][1] if name in baseline else PREFIX + name
        if ns not in namespaces:
            raise ValueError("missing expected namespace: " + name + " / " + ns)
        decls = list(baseline[name][2]) if name in baseline else []
        for item in re.findall(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+([^\n]+)", src):
            item = item.strip()
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", item):
                raise ValueError("unrecognized axiom declaration: " + name + " / " + item)
            if item.startswith(ns + "."):
                item = item[len(ns) + 1:]
            elif item.startswith("ResearchVerification."):
                raise ValueError("unexpected audit namespace: " + name + " / " + item)
            if item not in decls:
                decls.append(item)
        if not decls:
            raise ValueError("module has no axiom audit targets: " + name)
        deps = []
        for imports in re.findall(r"(?m)^import[ \t]+([^\n]+)", src):
            for imp in imports.split("--", 1)[0].split():
                if imp.startswith(PREFIX):
                    dep = imp[len(PREFIX):]
                    if dep not in sources:
                        raise ValueError("missing active import: " + name + " -> " + dep)
                    if dep not in deps:
                        deps.append(dep)
        records[name] = (name, ns, decls, deps)
    ordered, active, done = [], set(), set()
    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError("cyclic RECT-H2 imports at " + name)
        active.add(name)
        for dep in records[name][3]:
            visit(dep)
        active.remove(name)
        done.add(name)
        ordered.append(records[name])
    for name in list(baseline) + sorted(set(sources) - set(baseline)):
        visit(name)
    return ordered


def select_modules(plan, requested, focus=False):
    """Full/closure audit, or strictly labelled focused diagnostics."""
    known = {m[0] for m in plan}
    if focus and not requested:
        raise ValueError("--focus requires at least one module")
    selected = set(requested) if requested else known.copy()
    unknown = selected - known
    if unknown:
        raise ValueError("unknown module(s): " + ", ".join(sorted(unknown)))
    if not focus:
        for name, _, _, deps in reversed(plan):
            if name in selected:
                selected.update(deps)
    return [m for m in plan if m[0] in selected]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    parser.add_argument("--module", action="append", help="active module (with actual dependency closure)")
    parser.add_argument("--focus", action="store_true",
        help="strict build/kernel/axiom check of named modules; imports built by Lake, not separately audited")
    args = parser.parse_args()
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"],
                                      text=True).strip())
    os.chdir(root)
    if subprocess.call(["git", "diff", "--quiet"]) or subprocess.call(
            ["git", "diff", "--cached", "--quiet"]):
        raise SystemExit("refuse dirty tracked source; use a separate clean checkout")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    out = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix="rect-h2-"))
    if args.output:
        out.mkdir(parents=True, exist_ok=False)
    # Evidence is not committed to the research source tree.
    print("EVIDENCE", out, "COMMIT", head, flush=True)
    if execute([sys.executable, "scripts/lean_preflight.py", "--json"],
               out / "preflight.log", env):
        raise SystemExit("active source inventory preflight failed")
    try:
        plan = build_plan(root, MODULES)
    except ValueError as err:
        raise SystemExit(str(err)) from err
    try:
        selected_plan = select_modules(plan, args.module, args.focus)
    except ValueError as err:
        raise SystemExit(str(err)) from err
    selected = {m[0] for m in selected_plan}
    scope = "focused" if args.focus else ("dependency_closure" if args.module else "full_route")
    report = {"commit": head, "route": "RECT-H2", "modules": {},
              "scope": scope, "independent_dependency_audit": not args.focus,
              "planned_modules": [m[0] for m in selected_plan],
              "unconditional_endpoint": "not implemented",
              "official_status": "not submitted"}
    def save():
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n",
                                         encoding="utf-8")
    for name, namespace, decls, deps in selected_plan:
        module = PREFIX + name
        record = {"module": module, "direct_imports": deps,
                  "audit_target_count": len(decls)}
        report["modules"][name] = record
        blocked = [d for d in deps if d in selected and
                   report["modules"].get(d, {}).get("status") != "kernel_checked"]
        if blocked:
            record.update(status="blocked", dependencies=blocked)
            save()
            continue
        blob = subprocess.check_output(["git", "rev-parse",
              "HEAD:" + module.replace(".", "/") + ".lean"], text=True).strip()
        record["source_blob"] = blob
        cmd = ["lake", "build", "--wfail", "+" + module]
        rc = execute(cmd, out / (name + ".build.log"), env)
        if rc:
            record.update(status="build_failed", exit_code=rc)
            save()
            continue
        rc = execute(["lake", "env", "leanchecker", module],
                     out / (name + ".kernel.log"), env)
        if rc:
            record.update(status="kernel_failed", exit_code=rc)
            save()
            continue
        qualified = [namespace + "." + d for d in decls]
        auditfile = out / (name + "AxiomAudit.lean")
        auditfile.write_text("import " + module + "\n" + "".join(
            "#print axioms " + q + "\n" for q in qualified), encoding="utf-8")
        log = out / (name + ".axioms.log")
        rc = execute(["lake", "env", "lean", str(auditfile)], log, env)
        if rc:
            record.update(status="axiom_audit_failed", exit_code=rc)
        else:
            try:
                record.update(status="kernel_checked", axioms=audit(log, qualified))
            except ValueError as err:
                record.update(status="axiom_audit_failed", error=str(err))
        save()
    success = (set(report["modules"]) == selected and bool(selected) and
               all(r.get("status") == "kernel_checked" for r in report["modules"].values()))
    if args.focus:
        label = "RECT_H2_FOCUSED_CHECKS_OK" if success else "RECT_H2_FOCUSED_INCOMPLETE"
    else:
        label = "RECT_H2_CHECKED_SOURCE_MODULES" if success else "RECT_H2_INCOMPLETE"
    report["scope_passed"] = success
    report["full_route_passed"] = success and scope == "full_route"
    save()
    print(label, len(report["modules"]), "scope=" + scope,
          "conditional endpoint only; NOT official verification", flush=True)
    return 0 if success else 1


if __name__ == "__main__":
    raise SystemExit(main())
