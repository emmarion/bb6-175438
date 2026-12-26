From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e227_relay lin3e34_tr lin3e41_tow lin3e20_zone lin3h11_token lin3h15_e505_step.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque balanceAt.
From L3 Require Import lin3e281_clear lin3h16_open.
Definition exitRow ka y : lst := @frame true ka 3 (openRow ka y).
Definition exitGap ka y (d:ldat) (e f:nat) : nat :=
 gapT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2) f.
Definition exitZone ka y (d:ldat) (e:nat) : list lev :=
 zoneT [d] (cleared [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3))
   (Z.to_N (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)))) [].
