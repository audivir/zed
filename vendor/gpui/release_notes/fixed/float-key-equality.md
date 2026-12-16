gpui: Make equality, ordering, and hashing consistent for signed zero and
NaN in geometry, text, and style keys. Bounds that touch at `-0.0` and
`0.0` no longer count as overlapping.
