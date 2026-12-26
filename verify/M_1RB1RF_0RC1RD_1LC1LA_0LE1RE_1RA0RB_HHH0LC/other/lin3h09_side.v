From BusyCoq Require BB62 Helper.
From L3 Require lin3m2_ahalf.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e197_span lin3b2_rle lin3c3_marker lin3e25_body lin3h07_young.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Definition farSide (death:bool) (s g:nat) (tail:side) R : Prop :=
 if death then mk6 *> lin3e197_span.behind s g tail=den R 0inf
 else lin3m2_ahalf.WOv s *> [S0]^^g *> tail=den R 0inf.
Definition irrFar n Fb (death:bool) s g tail Q z c :=
 Fin tail /\ exists R, farSide death s g tail R /\ freeAtT n Fb R Q z c.
