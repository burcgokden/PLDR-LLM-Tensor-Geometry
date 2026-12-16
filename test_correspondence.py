"""Regression tests for the proof map and an optional external PDF. No Lean build needed."""
import json
import os
import re
import unittest

from verify_correspondence import (AFTER_TABLE, BOUNDARY, CAPTION, MANIFEST, NUMBERS,
                                   check_paper, read_pdf)


ARTICLE = os.environ.get("PLDR_MANUSCRIPT_PDF")


class ProofMapCase(unittest.TestCase):
    pdf = None

    def setUp(self):
        self.manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
        self.numbers = json.loads(NUMBERS.read_text(encoding="utf-8"))

    def check(self, text=None):
        return check_paper(self.pdf if text is None else text, self.manifest, self.numbers)

    def change_text(self, before, after):
        self.assertIn(before, self.pdf)
        return self.pdf.replace(before, after, 1)


class ManifestTest(ProofMapCase):
    def test_lean_proposition_comments(self):
        numbers = self.numbers
        for module, name, label in (("Wires", "gram_price", "prop:cross"),
                                    ("Rate", "dense_rate", "prop:rate"),
                                    ("Scores", "score_eventual_lower", "prop:rate")):
            with self.subTest(theorem=name):
                source = (MANIFEST.parent / "PLDRGeometry" / (module + ".lean")).read_text()
                match = re.search(r"/--((?:(?!-/).)*)-/\s*theorem\s+" + name + r"\b", source, re.S)
                self.assertIsNotNone(match)
                self.assertEqual(re.findall(r"Proposition ([A-Z0-9]+\.\d+)", match[1]),
                                 [numbers[label]])

    def test_actual_map(self):
        pairs = self.check()
        self.assertEqual(len(self.manifest["claims"]), 25)
        self.assertEqual(len(self.manifest["rows"]), 103)
        self.assertEqual(len(pairs), 221)
        for name, module in (("gram_fiber_one_zero", "Gram"), ("fixed_length", "FixedLength"),
                             ("Wires.coverage", "Coverage"), ("Wires.recover_product", "OneWire"),
                             ("Wires.full_span", "BalancedRecovery"),
                             ("Wires.balanced_recovery", "BalancedRecovery"),
                             ("Wires.FiniteSelector.width64", "FiniteSelector"),
                             ("Panel.anchored_means", "Panel"),
                             ("Consequences.causal_increment", "Consequences"),
                             ("Consequences.causal_moment", "Consequences"),
                             ("OutputFit.fit_signed_sq", "OutputFit"),
                             ("OutputFit.fit_distance_iff", "OutputFit"),
                             ("Coding.score_eventual_lower", "Scores")):
            self.assertEqual(pairs["PLDR." + name], "PLDRGeometry." + module)

    def test_recorded_pairs_and_token_recovery(self):
        checks = self.check()
        for module, names in (
                ("RecordedPairs", ("secantSq_nonneg", "distinct_pair_bound",
                                   "recorded_bound_iff", "recorded_energy", "consistent_bound")),
                ("TokenWire", ("Wires.token_action", "Wires.FeatureRecovery.with_tokens",
                               "Wires.polar_token_recovery", "Wires.full_token64",
                               "Wires.centered_token64", "Wires.cut_with_tokens",
                               "Wires.raw_cut_with_tokens"))):
            with self.subTest(module=module):
                self.assertEqual(
                    {name for name, source in checks.items()
                     if source == "PLDRGeometry." + module},
                    {"PLDR." + name for name in names})

    def test_algebra_identities(self):
        pairs = self.check()
        for module, prefix, names in (
                ("Panel", "Panel", ["embedding_room", "selected_kernel", "window_kernel"]),
                ("Integral", "Integral", ["compose_entry"]),
                ("OneWire", "Wires", ["eval_row"]),
                ("Consequences", "Consequences",
                 ["support_split", "centered_pair", "block_lower", "two_edge_ratio"]),
                ("OutputFit", "OutputFit", ["entry_score"])):
            for name in names:
                with self.subTest(name=name):
                    self.assertEqual(pairs[f"PLDR.{prefix}.{name}"], "PLDRGeometry." + module)

    def test_response_and_integral_checks(self):
        names = {
            "Response": ("gram_panel", "gram_cross", "response_retraction", "row_visibility",
                         "response_covariance", "panel_rank", "anchor_difference"),
            "Panel": ("call_bound", "selected_zero", "common_means", "cyclic_kernel",
                      "patterned_kernel", "right_gram"),
            "Integral": ("row_lift_zero", "lift_symmetrizes", "integer_lift_slice",
                         "rectangular_slack", "two_stage_loss", "high_gap", "low_gap", "grid_cuts"),
            "AllWidths": ("thresholds", "rectangular", "rounding", "normalize_count",
                          "uniform_contradiction"),
            "Consequences": ("ceiling_of_cut", "rounded_rate", "strict_rank_gap",
                             "entropy_balance", "mask_gap", "middle_mask", "distortion_cap",
                             "component_gap", "tuned_gain", "edge_label_gap",
                             "pivot_price", "rank_lt_two_bits", "stochastic_label_gap",
                             "bridge_incidence", "bridge_saving"),
            "OutputFit": ("residual", "constant_output", "pooled_loss", "sensitivity",
                          "fixed_map_loss", "score_numerators", "score_pairs",
                          "scale_square", "scale_variance", "scale_nonneg", "prompt_mass")
        }
        checks = self.check()
        for module, declarations in names.items():
            for declaration in declarations:
                with self.subTest(module=module, name=declaration):
                    self.assertEqual(checks[f"PLDR.{module}.{declaration}"],
                                     f"PLDRGeometry.{module}")

    def test_odd_panel_and_bridge(self):
        checks = self.check()
        for name in ("call_bound", "patterned_kernel"):
            self.assertEqual(checks[f"PLDR.OddPanel.{name}"], "PLDRGeometry.Panel")
        for label in ("eq:odd-count", "eq:bridge-saving", "eq:calibration-mass", "eq:scale-gaps"):
            with self.subTest(label=label):
                value = self.numbers.pop(label)
                with self.assertRaisesRegex(ValueError, "PDF labels"):
                    self.check()
                self.numbers[label] = value

    def test_unknown_label(self):
        self.manifest["rows"][0]["scope"] += r" See \eqref{eq:absent}."
        with self.assertRaisesRegex(ValueError, "Unknown reference"):
            self.check()

    def test_missing_number(self):
        del self.numbers["fig:origin"]
        with self.assertRaisesRegex(ValueError, "PDF labels"):
            self.check()

    def test_missing_primary_reference(self):
        self.manifest["rows"][0]["label"] = "cor:short"
        with self.assertRaisesRegex(ValueError, "primary"):
            self.check()

    def test_empty_mapping(self):
        self.manifest["rows"][0]["modules"] = {}
        with self.assertRaisesRegex(ValueError, "Missing declarations"):
            self.check()

    def test_invalid_name(self):
        self.manifest["rows"][0]["modules"]["PLDRGeometry.Gram"][0] = "not a name"
        with self.assertRaisesRegex(ValueError, "Invalid declaration"):
            self.check()

    def test_unmapped_claim(self):
        self.manifest["rows"] = [r for r in self.manifest["rows"] if r["label"] != "thm:fiber"]
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            self.check()


@unittest.skipUnless(ARTICLE is not None, "Set PLDR_MANUSCRIPT_PDF for article comparisons")
class CorrespondenceTest(ProofMapCase):
    @classmethod
    def setUpClass(cls):
        cls.pdf = read_pdf(ARTICLE)

    def test_mixed_normalization(self):
        changed, count = re.subn(r"(:=\s*1\s*)2(?=\s*d\s*2\s*f\s*\(0\))", r"\g<1>3", self.pdf)
        self.assertEqual(count, 1)
        with self.assertRaisesRegex(ValueError, "mixed derivative"):
            self.check(changed)

    def test_figure_references(self):
        body = " ".join(self.pdf.split())
        for key, opening in (("fig:response-path", "Tensor recovery and the measurement"),
                             ("fig:origin", "The two features stay one unit apart")):
            with self.subTest(key=key):
                number = self.numbers[key]
                self.assertIn(f"FIGURE {number}. {opening}", body)
                self.assertIn(f"Figure {number} ", body)

    def test_same_declarations(self):
        self.assertEqual(self.check(), check_paper(None, self.manifest, self.numbers))

    def test_response_and_finite_checks(self):
        checks = self.check()
        for name in ("Response.mixed_quadratic", "CommonRows.repeated_rank",
                     "Consequences.centered_symmetric_pair", "OutputFit.retained_energy_bound",
                     "OutputFit.gain_negative_iff", "OutputFit.scaled_gain_pos_iff",
                     "OutputFit.retention_boundary", "OutputFit.sqrt_gain_sign",
                     "OutputFit.all_scaled_gain_pos_iff",
                     "OutputFit.scaled_loss_gain", "Consequences.causal_telescope",
                     "Integral.width64_split",
                     "Consequences.uniform_component_iff"):
            module = "PLDRGeometry." + name.split(".")[0]
            with self.subTest(name=name):
                self.assertEqual(checks["PLDR." + name], module)
                with self.assertRaises(ValueError):
                    self.check(self.change_text(name, "incorrect"))
                row = next(r for r in self.manifest["rows"]
                           if "PLDR." + name in r["modules"].get(module, []))
                row["modules"]["PLDRGeometry.Gram"] = row["modules"].pop(module)
                try:
                    with self.assertRaises(ValueError):
                        self.check()
                finally:
                    row["modules"][module] = row["modules"].pop("PLDRGeometry.Gram")

    def test_common_rows(self):
        checks = self.check()
        module = "PLDRGeometry.CommonRows"
        expected = ("retract", "fixed_iff", "energy_iff", "projection_loss", "best_rows",
                    "constant_loss", "constant_iff", "gain_rank", "matrix_rank_pow",
                    "select_iff", "sum_selected", "one_index", "weighted_one_index", "selected_head",
                    "expanded_rank", "family_rank", "power_rank", "rank_limit", "repeated_rank")
        names = {key for key, value in checks.items() if value == module}
        self.assertEqual(names, {"PLDR.CommonRows." + name for name in expected})
        for name in expected:
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.check(self.change_text("CommonRows." + name, "incorrect"))
        self.numbers["eq:contextloss"] = self.numbers["eq:rowloss"]
        with self.assertRaisesRegex(ValueError, "thm:common"):
            self.check()

    def test_validation_and_minor_declarations(self):
        for name in ("OutputFit.paired_risk", "OutputFit.unscaled_ridge",
                     "OutputFit.minimizer_survives", "Integral.bezout_inverse"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.check(self.change_text(name, "incorrect"))

    def test_printed_page_targets(self):
        # A label immediately before a page break can stay on the preceding page.
        pages = [" ".join(page.split()) for page in self.pdf.split("\f")]
        text = " ".join(pages)
        for phrase, heading, count in (
                ("binary32 example on", "Exact replay with a wrong Gram.", 1),
                ("width-to-energy comparison in Section D.9", "A benchmark for the ratio.", 1),
                ("finite examples", "Finite restrictions and synthetic controls.", 1),
                ("confirmed ties", "Comparing the validation losses.", 1),
                ("sign of the gain", "A reversal with width retained in both fits.", 1),
                ("grid 0.01, 0.1, 1, 10", "Comparing the validation losses.", 1),
                ("unbalanced control on", "Unequal numbers of prefixes.", 1),
                ("two-query calculation", "Two queries and an anchored fit.", 1),
                ("settings on", "Regression settings.", 2),
                ("free-intercept calculation on", "A free intercept.", 1),
                ("penalty-selection example", "Penalty selection and width on refitting.", 1),
                ("numerical controls", "Numerical controls for prediction.", 1),
                ("length comparison on", "Calibration length and test length.", 1),
                ("modular checks on", "Exact rank and nearby directions.", 1),
                ("up to sign", "Exact rank and nearby directions.", 1),
                ("separate calculation on", "An exact comparison for two fixed arrays.", 1),
                ("test articles", "Which factor changes the tangent?", 1),
                ("the predictor on", "Predicting the output from the current prefix.", 1),
                ("calibration example on", "Calibration before and after fitting.", 1),
                ("two-source check on", "An eligibility change after recalibration.", 1),
                ("finite dense examples", "Finite dense examples.", 1),
                ("integer checks", "Integer checks for the one-term optimum.", 1),
                ("four-state calculation", "Four states with a mean cache.", 1)):
            with self.subTest(phrase=phrase):
                targets = re.findall(re.escape(phrase) + r" \(?p\. (\d+)", text, re.I)
                self.assertEqual(len(targets), count)
                for number in targets:
                    self.assertIn(heading, pages[int(number) - 1])

    def test_numbered_numerical_appendix(self):
        with self.assertRaisesRegex(ValueError, "numerical appendix"):
            self.check(self.change_text("APPENDIX D. REPRODUCIBILITY", "REPRODUCIBILITY"))

    def test_flattening_lemma(self):
        number = self.numbers["lem:price-cut"]
        title = f"Lemma {number} (Flattening price on the unit triangle)"
        self.assertIn("has rank at most three by Lemma " + number, " ".join(self.pdf.split()))
        for replacement in ("", title.replace("price", "cost")):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, "Numbered statement"):
                self.check(self.change_text(title, replacement))
        with self.assertRaisesRegex(ValueError, "lem:price-cut"):
            self.check(self.change_text("Limit of a supplied price bound", "Full proof"))

    def test_output_and_mask_equations(self):
        for label in ("eq:output-loss", "eq:fixed-map", "eq:prefix-gain", "eq:score-square",
                      "eq:scaled-gain", "eq:causal-prefix", "eq:gain-sign",
                      "eq:operator-bound", "eq:edge-gap", "eq:stochastic-gap",
                      "sec:pilot-transfer", "sec:finite-examples", "sec:synthetic-states", "sec:diagnostics"):
            numbers = dict(self.numbers, **{label: "99.99"})
            with self.subTest(label=label), self.assertRaisesRegex(ValueError, "PDF table row"):
                check_paper(self.pdf, self.manifest, numbers)
        with self.assertRaisesRegex(ValueError, "PDF table row"):
            self.check(self.change_text("OutputFit.pooled_loss", "OutputFit.residual"))

    def test_new_scope_and_claims(self):
        for name in ("thm:response", "thm:witness", "thm:bottleneck", "prop:tight",
                     "prop:bridge", "thm:integral", "thm:distortion", "thm:maskprice", "thm:maskrate"):
            numbers = dict(self.numbers, **{name: "99.99"})
            with self.subTest(label=name), self.assertRaisesRegex(ValueError, "Numbered statement"):
                check_paper(self.pdf, self.manifest, numbers)
        with self.assertRaisesRegex(ValueError, "thm:response"):
            self.check(self.change_text("Response.response_retraction", "Response.gram_panel"))

    def test_finite_statements_and_scope(self):
        for name in ("prop:pivot", "prop:corners"):
            old = self.numbers[name]
            self.numbers[name] = "5.9"
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Numbered statement"):
                self.check()
            self.numbers[name] = old
        with self.assertRaisesRegex(ValueError, "cor:wire"):
            self.check(self.change_text("raw_cut_with_tokens", "cut_with_tokens"))
        row = next(r for r in self.manifest["rows"] if r["label"] == "prop:corners")
        row["scope"] = "Unconditional exact wire dimensions at all powers."
        with self.assertRaisesRegex(ValueError, "prop:corners"):
            self.check()

    def test_certificate_appendix_and_selected_head(self):
        with self.assertRaisesRegex(ValueError, "certificate appendix"):
            self.check(self.change_text("APPENDIX B. FINITE CERTIFICATES", "APPENDIX D"))
        for name in ("sec:corner-proof", "eq:selected-head"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "PDF table row"):
                numbers = self.numbers.copy()
                numbers[name] = "9.9"
                check_paper(self.pdf, self.manifest, numbers)

    def test_conditional_scope(self):
        for name in ("ordinary_ten", "selected_head", "shifted_loss"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "PDF table row"):
                row = next(r for r in self.manifest["rows"] if any(
                    n.endswith("." + name) for ns in r["modules"].values() for n in ns))
                scope = row["scope"]
                row["scope"] = "Unconditional floating-point certificate."
                try:
                    self.check()
                finally:
                    row["scope"] = scope

    def test_gain_examples_and_pivot_bound(self):
        checks = self.check()
        for module, names in (
                ("Gram", ("centered_gain_pair",)),
                ("Examples", ("recorded_conflict", "recorded_scale64", "diameter_tie_85",
                              "ridge_square", "balanced_gain", "scaled_segment", "shifted_loss")),
                ("FiniteSelector", ("pivot_mass64", "width64_spread",
                                    "width64_endpoints", "width64_choice",
                                    "certificate_endpoints", "extra_ceilings", "width64_extension",
                                    "ordinary_endpoints", "ordinary_cut", "ordinary_ten"))):
            prefix = "PLDR.Wires.FiniteSelector." if module == "FiniteSelector" else "PLDR."
            for name in names:
                with self.subTest(name=name):
                    self.assertEqual(checks[prefix + name], "PLDRGeometry." + module)
                    with self.assertRaises(ValueError):
                        self.check(self.change_text(name, "incorrect"))

    def test_balanced_recovery(self):
        module = "PLDRGeometry.BalancedRecovery"
        rows = {r["label"]: r for r in self.manifest["rows"] if module in r["modules"]}
        for label, name in (("thm:polar", "full_span"), ("cor:wire", "balanced_recovery")):
            with self.subTest(label=label):
                row = rows[label]
                self.assertEqual(row["modules"][module], ["PLDR.Wires." + name])
                with self.assertRaisesRegex(ValueError, label):
                    self.check(self.change_text(name, "coverage"))
                scope = row["scope"]
                row["scope"] = "Unconditional recovery."
                with self.assertRaisesRegex(ValueError, label):
                    self.check()
                row["scope"] = scope

    def test_polarized_slices(self):
        module = "PLDRGeometry.SliceProjectors"
        checks = self.check()
        rows = [r for r in self.manifest["rows"] if module in r["modules"]]
        expected = (("thm:polar", "polar_projector", "centered_projector"),
                    ("cor:wire", "regroup_projectors", "Slices.power_projector"),
                    ("cor:wire", "polar_two_copies", "polar_recovery"))
        self.assertEqual(len(rows), len(expected))
        for row, (label, first, second) in zip(rows, expected):
            with self.subTest(first=first):
                self.assertEqual(row["label"], label)
                names = ["PLDR.Wires." + name for name in (first, second)]
                self.assertEqual(row["modules"][module], names)
                for name in names:
                    self.assertEqual(checks[name], module)
                with self.assertRaisesRegex(ValueError, label):
                    self.check(self.change_text(first, second))
                scope = row["scope"]
                row["scope"] = "Optimal wire count at every power."
                with self.assertRaisesRegex(ValueError, label):
                    self.check()
                row["scope"] = scope

    def test_changed_title_or_kind(self):
        claim = self.manifest["claims"]["cor:short"]
        for key, wrong in (("title", "Gram uniqueness"), ("kind", "theorem")):
            with self.subTest(key=key):
                original = claim[key]
                claim[key] = wrong
                with self.assertRaisesRegex(ValueError, "Numbered statement"):
                    self.check()
                claim[key] = original

    def test_deleted_example(self):
        with self.assertRaisesRegex(ValueError, "Numbered statement"):
            self.check(self.change_text("Example 3.2 (Moving the origin)", "Moving the origin"))

    def test_unlisted_statement(self):
        with self.assertRaisesRegex(ValueError, "Numbered statement"):
            self.check("Theorem 1.1 (Additional claim).\n" + self.pdf)

    def test_expository_boundary(self):
        for text in ("By Lean.\n" + self.pdf, self.change_text(BOUNDARY, "")):
            with self.assertRaisesRegex(ValueError, "appendix"):
                self.check(text)

    def test_table_numbering_styles(self):
        body, appendix = self.pdf.split(BOUNDARY, 1)
        number = CAPTION.search(appendix)[1]
        for new in ("2", "E.1", "E.12", "10.3"):
            with self.subTest(number=new):
                updated = re.sub(r"(?<=Table )" + re.escape(number) + r"(?=[:\s])", new, appendix)
                updated = updated.replace(f"TABLE {number}. ", f"TABLE {new}. ")
                self.assertEqual(self.check(body + BOUNDARY + updated), self.check())

    def test_wrong_table_continuation(self):
        number = CAPTION.search(self.pdf)[1]
        with self.assertRaisesRegex(ValueError, "continuation"):
            self.check(self.change_text(f"TABLE {number}. Scope", "TABLE Z.99. Scope"))

    def test_inconsistent_table_references(self):
        body, appendix = self.pdf.split(BOUNDARY, 1)
        number = CAPTION.search(appendix)[1]
        for context in ("lists independent checks", "with correspondence.json"):
            with self.subTest(context=context):
                altered, count = re.subn(r"Table " + re.escape(number) + r"(?=\s+" +
                                         r"\s+".join(map(re.escape, context.split())) + r")",
                                         "Table Z.99", appendix)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "references"):
                    self.check(body + BOUNDARY + altered)

    def test_caption_must_be_unique(self):
        caption = CAPTION.search(self.pdf)[0]
        for replacement in (caption + "\n" + caption, caption.replace("Scope", "List")):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, "caption"):
                self.check(self.change_text(caption, replacement))

    def test_truncated_table(self):
        with self.assertRaisesRegex(ValueError, "complete"):
            self.check(self.change_text(AFTER_TABLE, ""))

    def test_swapped_displays(self):
        numbers = self.numbers
        for a, b, affected in (("eq:gainfloor", "eq:stability", "eq:gainfloor"),
                               ("eq:recorded-bound", "eq:recorded-energy", "eq:rows"),
                               ("eq:rows", "eq:recorded-energy", "eq:rows")):
            with self.subTest(first=a, second=b):
                numbers[a], numbers[b] = numbers[b], numbers[a]
                with self.assertRaisesRegex(ValueError, affected):
                    self.check()
                numbers[a], numbers[b] = numbers[b], numbers[a]

    def test_changed_scope(self):
        row = next(r for r in self.manifest["rows"] if "PLDRGeometry.Coverage" in r["modules"])
        row["scope"] = "Full proof without any hypotheses."
        with self.assertRaisesRegex(ValueError, "thm:polar"):
            self.check()

    def test_missing_last_row(self):
        self.manifest["rows"].pop()
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            self.check()

    def test_incorrect_module(self):
        modules = self.manifest["rows"][0]["modules"]
        modules["PLDRGeometry.Width"] = modules.pop("PLDRGeometry.Gram")
        with self.assertRaisesRegex(ValueError, "row 1"):
            self.check()

    def test_changed_declaration_in_pdf(self):
        with self.assertRaisesRegex(ValueError, "prop:rate"):
            self.check(self.change_text("score_eventual_lower", "another_name"))

    def test_line_breaks(self):
        self.assertEqual(self.check(self.change_text("Gram uniqueness at fixed length",
                                                     "Gram uniqueness\nat fixed length")),
                         self.check())

    def test_equation_content_is_outside_scope(self):
        self.assertEqual(self.check(self.change_text("γ", "β")), self.check())


if __name__ == "__main__":
    unittest.main()
