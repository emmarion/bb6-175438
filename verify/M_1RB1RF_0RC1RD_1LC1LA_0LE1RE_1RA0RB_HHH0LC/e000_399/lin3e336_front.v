From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e111_item lin3e123_chk lin3e123_data lin3e123_tg lin3e333_frozen lin3e51_sweepv.
From Coq Require Import Arith ZArith Lia List NArith.
From L3 Require Import lin3e111_item lin3e51_sweepv.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e333_frozen lin3e123_chk lin3e123_tg lin3e123_data.
From Coq Require Import String.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rest_classes xs R :=
 exists its gs g, den R 0inf = itemsV (its++[XO (OA gs g)]) 0inf /\
 Forall2 inItB its (map toIt xs) /\ segsOK gs (map toSeg r5_ss).
Definition old6 := skipn 6 older_classes.
Local Opaque older_classes lin3e223_place.upperP lin3e206_single.single.
