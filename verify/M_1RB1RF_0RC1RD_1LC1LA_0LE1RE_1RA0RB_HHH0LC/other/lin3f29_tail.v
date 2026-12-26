From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3b2_rle.
Import ListNotations.
From Coq Require Import String.
From L3 Require Import lin3f29_edge lin3e628_ratio lin3e626_kind.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stableTail (t:bool) u r k z R :=
 let q:=S (Pnx (dP (profile k (S z+(k-7-z))))) in
 exists s p rho,rho<4 /\ (stableSize s p q /\
  fromStart (profile k) (S z) (k-7-z) (nextKind (Swept t) r) (nextSize (Swept t) u (altitude k (S z)) r) s p) /\
 lin3e626_kind.suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf.
