From L3 Require lin3e221_loop lin3x34_c_x06_base lin3x34_c_x06_line.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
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
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Lemma open_next n0 : level (S n0) mod 4=0 -> (level (S (S n0))<=166)%nat -> lin3x34_c_x06_base.openLevel (level (S (S n0))).
Proof.
 intros H B. apply lin3x34_c_x06_line.open_mod;[exact B|]. replace (level (S (S n0))) with (S (level (S n0))) by (unfold level;lia).
 pose proof (Nat.div_mod_eq (level (S n0)) 4) as D. rewrite H in D.
 replace (S (level (S n0))) with (1+(level (S n0)/4)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
