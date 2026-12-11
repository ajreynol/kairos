# The design of the core and of the generated proofs

This page describes the hand-written core (`Kairos/Runtime/`, its proofs in
`verification/KairosVerification/Runtime/`) and the shape of the code and
proofs that `kairos-eoc` generates (`Kairos/Gen/`,
`verification/KairosVerification/Gen/`). The shape was settled by a
hand-written prototype at milestone 2a. That prototype has since been replaced
by the generated code and is no longer in the tree.

## Design decisions

| Decision | Choice | Why |
| --- | --- | --- |
| Term representation | `Id := Nat` into a `Store` of `Node`s. A node is one level of Logos's `Term`, with `Term` children replaced by ids smaller than the parent's. `Node` is generated from `Term` (`Kairos/Gen/Term.lean`). | O(1) equality, hashing and matching; children-before-parents makes `decode` well founded |
| Datatype declarations | A declaration (`DatatypeDecl`) in a node is a `KDecl` (`Kairos/Runtime/Decl.lean`): per datatype its name and constructors, each constructor the list of its field types as ids, which count as the node's children. One datatype (`Datatype`) is a `KDt`, its constructors plus the declaration to resolve its field types against (`__eo_dt_resolve`), if any: resolving builds terms, so it is done where a field type is read (`fieldType`). `KDecl.toDecl` and `KDt.toDt` read them as Logos's values, for specification only; `internDecl` interns a parsed declaration with the rest of the term | No node holds a Logos term, so the checker never runs on one; the field types are shared and compared by id like any other term |
| Meaning | `decode : Store → Id → Term`, for specification only, never run | The simulation is a plain equation against Logos |
| `Stuck`, `true`, `false` | `Stuck` is id 0, and `Apply f Stuck` is an ordinary node. `Boolean true` and `false` are ids 1 and 2 | Faithful to Logos, so there is no `norm` relation (Pathos needs one) |
| Invariant | `Inv sem σ`: id 0 is `Stuck`, 1 `true` and 2 `false`; children precede parents; the interning table holds every later id in its bucket and no node twice; every cache entry is sound against `sem` | From these: `decode_inj`, i.e. equal ids ⇔ equal terms |
| Monad | `K := EStateM Err Store`, where `Err` is resource exhaustion (`fuel`) only | The store is threaded uniquely and updated in place |
| Logic | `Ok m σ Q`: if `m` returns, `Q` holds (errors satisfy everything). `Sim sem σ m t`: if `m` returns `r`, the invariant still holds, the store only grew, and `r` decodes to `t` | Refinement: Kairos may give up, it may not be wrong |
| Termination | Every generated program takes a fuel `Nat`; running out is an error | Structural recursion; proofs go by induction on fuel |
| Laziness | `k_ite` evaluates only the branch taken, for Logos's `__eo_ite` and `native_ite`. Everything else, `__eo_requires` included, is evaluated as Logos does | Logos is strict but pure, so results agree; Kairos does less work |
| Interning table | A chained hash table in two arrays of ids: `heads` (the newest id of each bucket) and `next` (the next older id in the same bucket), grown fourfold when ids outnumber buckets. `Apply` and `UOp` have their own lookups, so an `Apply` that exists is found without building its `Node` | Chains go to smaller ids, which gives termination; the proofs (`Linked`, `find_node`, `find_new`, in `Kairos/Runtime/Table.lean`) hold for any hash function. Against a `HashMap Node Id`: no cell per entry, one hash per new node; 18–40% less time on the benchmark proofs |
| Reading the input | Logos's terms are interned by `internShared` (`Kairos/Runtime/Share.lean`), which remembers applications, constants and datatype terms by address (Lean's `withPtrAddr`), so an object the parser shared is visited once. Partial applications (the heads of list cells) are not remembered. The proof that the result does not depend on addresses is part of the definition, so the table's proofs are in `Kairos/Runtime/Table.lean`, not in `verification/` | Real proofs written out as trees can be 10^6 times their number of distinct terms and more; a plain walk does not finish |
| Cache | `cached p args body`, keyed by (program id, argument ids), flat for up to three arguments (`ckey`), on each recursive program whose arguments are all terms. `kairos-eoc` chooses them from the call graph. Soundness is against a `Sem` table of Logos functions | `cached_sim` is proven once; a miss is only slower |
| No lifted programs | Every program is compiled or native; none runs Logos's function on decoded arguments. The generator can still lift a program it cannot compile (`Sim.lift`), and the generated file would list it | A lifted program decodes its arguments into trees, losing sharing, and is not cached. On two Alive2 proofs, `__contains_atomic_term_list_free_rec` decoded quantifier bodies exponentially larger than their DAGs and ran out of memory at 12–16 GB; compiled, they check in under 2 s and 200 MB |
| Variables in programs | `eo::var s T` in a pattern or a body is read as the embedded constructor `$emb_Var s T` (`embedVars` in the generator), so it is matched and interned like any other constructor | Ten programs over quantifier bodies (`__is_closed_rec`, `__substitute_simul_rec` and others) were lifted for want of it |
| Datatype natives | The four helpers over datatype declarations (`__eo_typeof_dt_cons_rec`, `__eo_typeof_dt_sel_return`, `__eo_datatype_constructors_rec`, `__eo_datatype_cons_selectors_rec`) are hand-written (`Kairos/Runtime/Datatypes.lean`, proofs in `verification/KairosVerification/Runtime/Datatypes.lean`) | They match native values (a `Datatype`, `Nat`s), which the generator's patterns do not; their natives walk the declaration (a `KDt`, `KDecl`) as Logos does and intern only what they build. They are the only programs that take a declaration, which the generator passes with a proof of what it reads as (`Fact.decl`, `Fact.dt`; `KDecl.lookupDt` and `KDecl.resolve` are `__eo_dd_lookup` and `__eo_dd_resolve`) |
| Equation lemmas Lean cannot generate | For `__eo_prog_bv_extract_mult_leading_bit` (16 arguments, nine stuck guards, seven nested proof patterns) Lean cannot generate `f.eq_k` within any heartbeat limit, nor `fun_cases`. `install/gen-eqns.py` writes them (`verification/KairosVerification/Gen/Eqns.lean`) from the definition's text in Logos's `Logos.lean`, each proved by unfolding and `split`, as Logos's own proof of the rule does; the generator's `ownEqns` list says which programs use them | Logos's text is the one source of the patterns and bodies, and the lemmas are checked against Logos's definition, so a change to it breaks the build rather than the checker |
| Native programs | Twenty of Eunoia's builtins (every recursive list operation, `__eo_is_list`, Logos's term order `__eo_cmp`, and the small `__eo_mk_apply`, `__eo_eq`, `__eo_requires` and `__eo_is_ok`, which are inlined) are hand-written on ids (`Kairos/Runtime/Lists.lean`), each with a proof against Logos's definition (`verification/KairosVerification/Runtime/Lists.lean`); `kairos-eoc` calls them in place of compiling those definitions (its `natives` table), and compiles a program as usual if its arguments are not the expected ones | Compiled, they rebuild every cell and check the cache at each one; native, they reuse the cells they keep and compare by id, about twice as fast on resolution proofs |
| Linear `setof` and `diff` | On a list of at least 8 cells in which no `f`, element or end is `Stuck`, `setof` keeps the first cell of each element (a hash set of the elements seen) and `diff` drops each element while the list subtracted still has occurrences of it (a map of counts, of the first list's elements only); `keepR` then rebuilds the list, reusing its unchanged suffix. Other lists go to the recursive versions. The proofs go through a model of Logos's list programs on such lists (`verification/KairosVerification/Runtime/ListModel.lean`) | Logos's versions are quadratic: they erase from the rest of the list for each element. On a resolution proof (`hole8`) they took a fifth of the time; short lists stay recursive, where the hash tables cost more than they save |
| Known lists | `Store.lists[l] = f + 1` records that `__eo_is_list f l` is true. `isListR` stops at a cell recorded so, and records every cell of a list it finds to be one; the invariant (`Inv.lists`) says each entry is right | `__eo_cons`, `__eo_list_concat` and `__eo_list_diff` check `__eo_is_list` on lists that mostly share their tails with lists already checked; walking each anew was quadratic (17% of a bit-vector proof) |
| Not cached | Eunoia's list walkers (`__eo_list_*`, `__eo_get_elements_rec`) are not cached | Their hit rate is low and every miss costs a lookup and an insert |
| Compaction | Between commands, once the store has more than twice its live size plus 4M ids, the checker keeps the input's ids (every command argument is one of them, so the commands are not renamed) and what the checker state refers to, interning it again above them and renaming the state; cache entries on input ids survive (`Kairos/Runtime/Compact.lean`, `k_compact`) | The store forgets nothing, and long proofs build hundreds of millions of intermediate nodes that are never used again; Logos frees its by reference counting. What is copied is interned like any node, so it reads as it did (`compact_spec`); nothing is proven of the marking, since an id it misses is not renamed and the checker gives up |
| Translation side conditions | `__eo_to_smt` and `__smtx_typeof` run on the parser's terms (not on ids), memoized by address like `internShared`: an application by the addresses of its two sides, so the applications `__eo_to_smt`'s patterns rebuild are found. Each step is one level of Logos's own function, a copy made from its unfolding equation by `derive_open` (`Kairos/Translate/`), whose recursive calls go back to the memo. A `distinct` asked about directly is typed from its elements (`typeof_toSmt_distinct`) and not translated | No restatement of Logos's 183 translation and 148 typing cases, so nothing to keep in sync; `derive_open` proves each copy and checks that no tree walk is left in it. The answer is Logos's by construction (`kairos_check_translation_eq`). Logos translates a `distinct` of `n` terms to its `n(n-1)/2` disequalities; Verus problems assert one of thousands of terms |
| Lean modules | Every file of `Kairos/`, and `KairosMain.lean`, is a Lean `module` whose definitions are public and exposed. The two that need Lean itself, for `derive_open` and `derive_kids`, are imported with `meta import`, so they are used when Kairos is compiled and are no part of the `kairos` executable. `verification/` is not made of modules, and sees everything | Imported plainly, they linked all of Lean into the executable (138 MB, now 21 MB) and initialized it on every run: 30 ms before reading the proof, now 2 ms, more than it takes to check most small proofs |

## How a generated proof goes

For each program `f`, the generator emits the program `k_f`, a spec
`S_f n` (at fuel `n`, `k_f` simulates Logos's `f` on decoded arguments) and a
step lemma proving `S_f (n+1)` from the specs of its callees. `__mk_symm` in
`verification/KairosVerification/Gen/Programs/` is a short example (its
matchers in a `Match*.lean`, its spec and step lemma in a `Spec*.lean`).

1. **Matchers.** Each pattern becomes a pure matcher `m_f_k : Store → ids →
   Option ids`, a chain of continuation-passing steps: `leaf` and `stuck`
   (`Kairos/Runtime/Match.lean`) and one step per `Term` constructor
   (`Kairos/Gen/Prims.lean`). Each matcher has a `_some` lemma (the bound ids
   are valid and the argument decodes to the pattern) and a `_none` lemma
   (`∀ vars, decode x ≠ pattern`).
2. **Cases.** A program is a chain of `kcase`, split by `kcase_sim` one case
   at a time. Case `k` is closed by rewriting with Lean's equation lemma
   `f.eq_k` of Logos's definition (or `Eqns.f_eq_k`, for the programs Lean
   cannot generate them for). Its side conditions ("not Stuck", "not an
   earlier pattern") come from the earlier matchers' `_none` lemmas and are
   discharged by `kside`.
3. **Right-hand sides.** These are chains of `Sim.step` over interning
   (`intern_leaf`, `intern_Apply`), calls (the callee's spec, through its
   `C_f` lemma) and `k_ite_sim`. What is known about each id is a list of
   facts `Ctx σ Γ`, carried to each new store by `Ctx.mono`. This replaced
   the prototype's hand-written transport with `decode_extends`, which made
   up about four fifths of each hand-written proof.

## Prototype measurements (milestone 2a)

These numbers are from the prototype's benchmark, `kairos-proto-bench`, in
native code, as single runs. The benchmark was removed with the prototype, so
they cannot be reproduced from this tree. They are kept as a record of the
prototype, not as figures for the current checker; for those, see
[bench/](bench/).

**No sharing**: `__mk_trans` on a chain of N equalities.

| N | Logos build | Logos `__mk_trans` | Kairos build (intern) | Kairos `k_mk_trans` |
| --- | --- | --- | --- | --- |
| 10,000 | 0.6 ms | 1.6 ms | 18.6 ms | 5.0 ms |
| 100,000 | 4.8 ms | 16.3 ms | 162 ms | 34.2 ms |

Running the program cost 2–3× Logos. Interning cost about 0.3 µs per node,
about 30× Logos's plain allocation. A parser that interns pays that once per
distinct node.

**Sharing**: `__eo_is_closed` on a DAG of depth D (`t' = (and t t)`).

| D | distinct nodes | Logos | Kairos |
| --- | --- | --- | --- |
| 20 | 46 | 44.6 ms | 0.03 ms |
| 26 | 58 | 1,619 ms | 0.04 ms |
| 60 | 126 | (2^60 leaves) | 0.06 ms |

## Open items

- The translation check (`Kairos/Translate/`) still runs on the parser's
  Logos terms; it should run on the store.
- A benchmark of the current checker. It needs a parser first.
- Compaction runs between commands only, so a single step's garbage stays
  until the step ends: on the Sturm-MBO proofs one `arith_poly_norm` step
  builds up to ~40M nodes, and as many cache entries.
- The translation check does not memoize `__eo_to_smt_type` (on type terms,
  which are small on SMT-LIB) or the comparison of `SmtType`s. On Verus problems
  with many nested datatypes a type holds a large declaration, and checking that
  types are well formed and comparing them is most of the translation check:
  they should go through the memo too.
