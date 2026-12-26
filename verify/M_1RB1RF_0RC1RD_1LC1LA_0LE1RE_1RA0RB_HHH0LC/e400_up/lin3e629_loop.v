From L3 Require lin3e281_clear lin3e41_tow lin3e529_join lin3e582_flow lin3e615_cross.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e529_join lin3e582_flow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e615_cross lin3e41_tow.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt.
From L3 Require Import lin3e281_clear.
Local Open Scope nat_scope.
Lemma response_exists C y e t f w :
 routeAt C y true e t false f w -> w<>[].
Proof.
 intro T. destruct (open_plan _ _ _ _ _ _ T) as (d & ds & row & ss & _ & _ & _ & _ & _ & ->).
 unfold newRows. cbn [zoneT cleared]. discriminate.
Qed.
