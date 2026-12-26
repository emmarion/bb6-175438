From L3 Require lin3e257_budget lin3e340_class lin3e341_back lin3e343_read lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e257_budget.
From Coq Require Import String.
From L3 Require Import lin3e340_class lin3e38_lvl lin3e343_read lin3e341_back.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition PaidBack st es ts top :=
 Back st es ts top /\ mark (PL 5 3) (stored (brief st)).
Local Opaque mark stored brief report lin3e313_peel.next_cash.
Local Opaque lin3e283_scheme.rows_at Back lin3e137_cnt.cntA lin3e316_turn.changed lin3e316_place.place_guard lin3e283_live.DatedInv.
