From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e225_path lin3e226_space lin3e249_guard lin3e93_sweep lin3f77_gap lin3f83_class lin3i25_sizes.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e225_path lin3e226_space lin3e20_zone lin3e223_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3i25_sizes.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Open Scope nat_scope.
Definition handFacts n (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) : Prop :=
 let ka:=level n in let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let M:=ka-6 in let f:=farX e C (ka-4) in
 forall kd hd y len,Pr kd hd y len ->
  lin3f83_class.kinds8 kd hd /\ exists v,y=S v /\ lin3e249_guard.scales5 f v /\
   2*rowP C (S (S M))+9<=2+v+f /\ 2+v+f+5<=rowP C (S (S (S M))) /\
   (forall G b:nat,(Z.of_nat G<=Z.of_nat len+8*p4 y+lin3f77_gap.entryK n)%Z ->
     (Z.of_nat b<=Z.of_nat G+5*Z.of_nat (lin3e225_path.childP n))%Z -> (Z.of_nat b<p4 (f-3))%Z).
