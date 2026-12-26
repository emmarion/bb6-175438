From BusyCoq Require Helper Individual62.
From L3 Require lin3c3_marker lin3e197_span lin3e51_wakef lin3e52_even lin3e605_split lin3e611_train.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e605_split.
Import ListNotations.
From L3 Require Import lin3e197_span lin3c3_marker.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e41_tow.zoneT.
From L3 Require Import lin3e51_wakef lin3e52_even lin3e611_train.
Local Open Scope nat_scope.
Definition exitRear (bare:bool) j e rho :=
 let h:=S (farSize bare j+S e) in
 if Nat.eqb rho (if bare then 0 else 1) then
   (S h, mk6 *> lin3e197_span.behind h 0 0inf)
 else if bare then
   let u:=if Nat.eqb rho 1 then j-2 else j-1 in
   (u,lin3e52_even.fzV (endSize e u) 0inf)
 else (h,fzB h 0inf).
