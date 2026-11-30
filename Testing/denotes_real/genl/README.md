# (b′) generated Lean sources (Gen.LeanSrc, regenerate with `lake env lean ../Testing/denotes_real/GenLean.lean` from bridge/)
Each `<tag>.lean` = `import Lean` + TinyG.lean (round 3) + the generated program part; `<tag>.names` = the lean4export
name list (TinyG's 146 + the generated ones). Export: `lean <tag>.lean -o <tag>.olean`, then
`lean4export <tag> -- $(cat <tag>.names)`, then con-leche, then GenOkF (GenFragE2E-style check) on the parsed stream.
All five elaborate with no errors on 4.35.0-rc3. C.lean (9 MB, 9335 generated names) is regenerated, not committed.
