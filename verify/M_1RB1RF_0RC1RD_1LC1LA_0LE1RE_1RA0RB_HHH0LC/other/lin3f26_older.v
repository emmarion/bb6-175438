From L3 Require lin3e437_six lin3e554_source lin3e716_iter lin3e727_rewind.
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
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e437_six lin3e554_source.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e727_rewind.
Local Open Scope nat_scope.
Lemma second_saved_le k u m t :
 second_guards k u m t -> savedCount (secondD k) (initialUpper k) u m t<=m.
Proof.
 induction t as [|t IH];intro Can;[exact (le_n _)|].
 pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V.
 specialize (IH (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia.
Qed.
