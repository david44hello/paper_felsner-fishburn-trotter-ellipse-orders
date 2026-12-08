# Kernel axiom audit

Lean reported dependencies for 23 distinct declarations in 23 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `EllipseOrders.Paper.cor_5_12_case_ii_refutation` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_1_dual_quartic_core` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_1_support_diff_bounds` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_2_curvature_inversion` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_3_support_linearization` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_4_deriv_val` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_5_ratio_ramsey` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_6_lex_ramsey` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_2_7_and_thm_2_8_root_dichotomy` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_5_10_angle_bound` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_5_3_submult_forcing` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_5_8_lambda_boost` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_5_9_diag_axis` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.lem_6_1_boost_area` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.product_ramsey_box` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.prop_1_2_collinear_3d` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.prop_7_1_grid_3_4` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.sec_8_trig_k_lower_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.thm_1_1_main` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.thm_1_1_trig2_to_neardisk` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.thm_6_3_near_disk_reduction` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.thm_7_2_grid_4_4` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipseOrders.Paper.thm_7_2_grid_5_4` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
