From L3 Require lin3e123_chk lin3e331_pack lin3e331_unit lin3e35_kap lin3e458_build lin3e458_cache lin3e458_defs.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e331_unit lin3e331_pack lin3e458_cache lin3e458_build lin3e458_defs.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque pack lin3e451_plan.six_plan lin3e332_fast.quick tokens.
Definition extended6 (g:N) (xy:option (list kob * list N)) :=
 match xy with
 | None => None
 | Some (ks,gs) => Some (ks++[packA gs (PK 6) g]) end.
Lemma packed6_eq : packed6=extended6 last_gap (pack 6 ahead named_walk).
Proof.
 unfold packed6. cbv zeta.
 rewrite (build_ok _ _ (tokens_ok 6 1744)),(emit_ok _ _ (tokens_ok 6 1744)),tokens_ok.
 unfold extended6,ahead,named_walk,last_gap.
 cbn [map app]. reflexivity.
Qed.
