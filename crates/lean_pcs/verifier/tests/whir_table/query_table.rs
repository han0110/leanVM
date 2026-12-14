use std::fs::read_to_string;

use lean_pcs_verifier::ladder;

use crate::entries;

const LEAN_VERIFIER: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../formal/Spec/Schemes/LeanPcsVerifier.lean"
);

#[test]
fn lean_query_table_matches_rust() {
    let source = read_to_string(LEAN_VERIFIER).unwrap_or_else(|error| panic!("{LEAN_VERIFIER}: {error}"));
    let head = "def queryTable : List (List (List Nat)) :=";
    let body = &source[source.find(head).expect("`queryTable` in the Lean verifier") + head.len()..];
    let lean: String = body[..body.find("\n\n").unwrap_or(body.len())]
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let rows: Vec<String> =
        entries(|rate, log_n| ladder(log_n, rate).unwrap().iter().map(|level| level.queries).collect())
            .iter()
            .map(|row| format!("[{}]", row.join(",")))
            .collect();
    assert_eq!(
        lean,
        format!("[{}]", rows.join(",")),
        "the Lean verifier's queryTable differs from crates/lean_pcs/verifier's WHIR_QUERIES"
    );
}
