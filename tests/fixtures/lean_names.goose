// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: kw_params 21115

// Names Lean reserves, used as Goose names; translated to
// lean/HissTests/Gen/LeanNames.lean, which Lean must accept.

// Every Lean keyword that Goose allows as a name: HissTests/LeanNamesProps.lean
// checks that these cover the keywords of Lean's token table.
fn kw_params(
    Prop:                               i64,
    Sort:                               i64,
    StateRefT:                          i64,
    Type:                               i64,
    abbrev:                             i64,
    add_decl_doc:                       i64,
    admit:                              i64,
    assert_not_exists:                  i64,
    assert_not_imported:                i64,
    at:                                 i64,
    attribute:                          i64,
    axiom:                              i64,
    bif:                                i64,
    binder_predicate:                   i64,
    builtin_cbv_simproc:                i64,
    builtin_cbv_simproc_decl:           i64,
    builtin_dsimproc:                   i64,
    builtin_dsimproc_decl:              i64,
    builtin_grind_propagator:           i64,
    builtin_initialize:                 i64,
    builtin_simproc:                    i64,
    builtin_simproc_decl:               i64,
    by:                                 i64,
    by_elab:                            i64,
    calc:                               i64,
    case:                               i64,
    catch:                              i64,
    cbv_eval:                           i64,
    cbv_simproc:                        i64,
    cbv_simproc_decl:                   i64,
    class:                              i64,
    coinductive:                        i64,
    coinductive_fixpoint:               i64,
    conv:                               i64,
    dbg_trace:                          i64,
    declare_bitwise_int_theorems:       i64,
    declare_bitwise_uint_theorems:      i64,
    declare_command_config_elab:        i64,
    declare_command_config_elab_legacy: i64,
    declare_config_elab:                i64,
    declare_config_elab_legacy:         i64,
    declare_core_config_elab:           i64,
    declare_decidable_int_quantifiers:  i64,
    declare_decidable_uint_quantifiers: i64,
    declare_eval_bin:                   i64,
    declare_eval_bin_bitwise:           i64,
    declare_eval_bin_bool_pred:         i64,
    declare_int_theorems:               i64,
    declare_simp_like_tactic:           i64,
    declare_sint_simprocs:              i64,
    declare_syntax_cat:                 i64,
    declare_term_config_elab:           i64,
    declare_uint_simprocs:              i64,
    declare_uint_theorems:              i64,
    decreasing_by:                      i64,
    def:                                i64,
    def_eval_config_item:               i64,
    deprecated_module:                  i64,
    deprecated_syntax:                  i64,
    deriving:                           i64,
    do:                                 i64,
    docs_to_verso:                      i64,
    dsimproc:                           i64,
    dsimproc_decl:                      i64,
    elab:                               i64,
    elab_rules:                         i64,
    elab_stx_quot:                      i64,
    end:                                i64,
    eval_prec:                          i64,
    eval_prio:                          i64,
    example:                            i64,
    exists:                             i64,
    exposing:                           i64,
    extends:                            i64,
    finally:                            i64,
    forall:                             i64,
    from:                               i64,
    fun:                                i64,
    generalizing:                       i64,
    grind_annotated:                    i64,
    grind_pattern:                      i64,
    grind_propagator:                   i64,
    have:                               i64,
    haveI:                              i64,
    hiding:                             i64,
    idbg:                               i64,
    include:                            i64,
    include_str:                        i64,
    inductive:                          i64,
    inductive_fixpoint:                 i64,
    inferInstanceAs:                    i64,
    infix:                              i64,
    infixl:                             i64,
    infixr:                             i64,
    init_grind_norm:                    i64,
    init_quot:                          i64,
    initialize:                         i64,
    instance:                           i64,
    leading_parser:                     i64,
    lemma:                              i64,
    letI:                               i64,
    let_delayed:                        i64,
    let_expr:                           i64,
    let_fun:                            i64,
    let_tmp:                            i64,
    local:                              i64,
    logNamedError:                      i64,
    logNamedErrorAt:                    i64,
    logNamedWarning:                    i64,
    logNamedWarningAt:                  i64,
    macro:                              i64,
    macro_rules:                        i64,
    match_expr:                         i64,
    matches:                            i64,
    max_prec:                           i64,
    meta:                               i64,
    mod_cast:                           i64,
    module:                             i64,
    monotonicity_by:                    i64,
    mut:                                i64,
    mutual:                             i64,
    nat_lit:                            i64,
    next:                               i64,
    no_index:                           i64,
    nofun:                              i64,
    nomatch:                            i64,
    noncomputable:                      i64,
    nonrec:                             i64,
    norm_cast_add_elim:                 i64,
    notation:                           i64,
    obtain:                             i64,
    omit:                               i64,
    opaque:                             i64,
    open:                               i64,
    partial:                            i64,
    partial_fixpoint:                   i64,
    postfix:                            i64,
    precedence:                         i64,
    prefix:                             i64,
    private:                            i64,
    protected:                          i64,
    public:                             i64,
    rec:                                i64,
    recall:                             i64,
    recommended_spelling:               i64,
    register_builtin_option:            i64,
    register_error_explanation:         i64,
    register_grind_attr:                i64,
    register_label_attr:                i64,
    register_linter_set:                i64,
    register_option:                    i64,
    register_parser_alias:              i64,
    register_simp_attr:                 i64,
    register_sym_dsimp:                 i64,
    register_sym_simp:                  i64,
    register_sym_simp_attr:             i64,
    register_tactic_tag:                i64,
    renaming:                           i64,
    repeat:                             i64,
    reprove:                            i64,
    run_cmd:                            i64,
    run_elab:                           i64,
    run_meta:                           i64,
    scoped:                             i64,
    seal:                               i64,
    section:                            i64,
    set_library_suggestions:            i64,
    set_option:                         i64,
    show:                               i64,
    show_panel_widgets:                 i64,
    show_term:                          i64,
    show_term_elab:                     i64,
    simproc:                            i64,
    simproc_decl:                       i64,
    sorry:                              i64,
    structure:                          i64,
    suffices:                           i64,
    syntax:                             i64,
    tactic_alt:                         i64,
    tactic_extension:                   i64,
    tactic_name:                        i64,
    tactic_tag:                         i64,
    termination_by:                     i64,
    test_extern:                        i64,
    then:                               i64,
    theorem:                            i64,
    this:                               i64,
    throwError:                         i64,
    throwErrorAt:                       i64,
    throwNamedError:                    i64,
    throwNamedErrorAt:                  i64,
    trailing_parser:                    i64,
    try:                                i64,
    unif_hint:                          i64,
    universe:                           i64,
    unless:                             i64,
    unlock_limits:                      i64,
    unsafe:                             i64,
    unseal:                             i64,
    until:                              i64,
    using:                              i64,
    variable:                           i64,
    where:                              i64,
    with:                               i64,
    with_weak_namespace:                i64,
    without_expected_type:              i64,
) -> i64 {
    return Prop + Sort + StateRefT + Type + abbrev + add_decl_doc + admit + assert_not_exists +
        assert_not_imported + at + attribute + axiom + bif + binder_predicate +
        builtin_cbv_simproc + builtin_cbv_simproc_decl + builtin_dsimproc +
        builtin_dsimproc_decl + builtin_grind_propagator + builtin_initialize + builtin_simproc +
        builtin_simproc_decl + by + by_elab + calc + case + catch + cbv_eval + cbv_simproc +
        cbv_simproc_decl + class + coinductive + coinductive_fixpoint + conv + dbg_trace +
        declare_bitwise_int_theorems + declare_bitwise_uint_theorems +
        declare_command_config_elab + declare_command_config_elab_legacy + declare_config_elab +
        declare_config_elab_legacy + declare_core_config_elab +
        declare_decidable_int_quantifiers + declare_decidable_uint_quantifiers +
        declare_eval_bin + declare_eval_bin_bitwise + declare_eval_bin_bool_pred +
        declare_int_theorems + declare_simp_like_tactic + declare_sint_simprocs +
        declare_syntax_cat + declare_term_config_elab + declare_uint_simprocs +
        declare_uint_theorems + decreasing_by + def + def_eval_config_item + deprecated_module +
        deprecated_syntax + deriving + do + docs_to_verso + dsimproc + dsimproc_decl + elab +
        elab_rules + elab_stx_quot + end + eval_prec + eval_prio + example + exists + exposing +
        extends + finally + forall + from + fun + generalizing + grind_annotated + grind_pattern +
        grind_propagator + have + haveI + hiding + idbg + include + include_str + inductive +
        inductive_fixpoint + inferInstanceAs + infix + infixl + infixr + init_grind_norm +
        init_quot + initialize + instance + leading_parser + lemma + letI + let_delayed +
        let_expr + let_fun + let_tmp + local + logNamedError + logNamedErrorAt + logNamedWarning +
        logNamedWarningAt + macro + macro_rules + match_expr + matches + max_prec + meta +
        mod_cast + module + monotonicity_by + mut + mutual + nat_lit + next + no_index + nofun +
        nomatch + noncomputable + nonrec + norm_cast_add_elim + notation + obtain + omit +
        opaque + open + partial + partial_fixpoint + postfix + precedence + prefix + private +
        protected + public + rec + recall + recommended_spelling + register_builtin_option +
        register_error_explanation + register_grind_attr + register_label_attr +
        register_linter_set + register_option + register_parser_alias + register_simp_attr +
        register_sym_dsimp + register_sym_simp + register_sym_simp_attr + register_tactic_tag +
        renaming + repeat + reprove + run_cmd + run_elab + run_meta + scoped + seal + section +
        set_library_suggestions + set_option + show + show_panel_widgets + show_term +
        show_term_elab + simproc + simproc_decl + sorry + structure + suffices + syntax +
        tactic_alt + tactic_extension + tactic_name + tactic_tag + termination_by + test_extern +
        then + theorem + this + throwError + throwErrorAt + throwNamedError +
        throwNamedErrorAt + trailing_parser + try + unif_hint + universe + unless +
        unlock_limits + unsafe + unseal + until + using + variable + where + with +
        with_weak_namespace + without_expected_type;
}

fn main() {
    print(
        "kw_params ",
        kw_params(
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
            24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
            46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67,
            68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
            90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108,
            109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125,
            126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142,
            143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
            160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176,
            177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193,
            194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205,
        ),
    );
}
