From L3 Require lin3e653_start lin3e668_law lin3e671_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e594_prefix.passGaps.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Lemma horizon_call k : 7<=k -> lin3e653_start.horizonX k<=lin3e668_law.finalCall (rootDate k).
Proof. intro K. exact (proj1 (lin3e668_law.final_bounds k _ K (lin3e671_law.root_date k K))). Qed.
