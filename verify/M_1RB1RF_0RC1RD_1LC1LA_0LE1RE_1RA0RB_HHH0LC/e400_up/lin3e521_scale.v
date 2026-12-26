From L3 Require lin3e20_zone lin3e233_train lin3e366_train lin3e371_end lin3e476_step lin3e514_deficit lin3e518_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e476_step.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e371_end.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e233_train lin3e366_train.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e514_deficit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e230_cost.thirdGap.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e518_cost.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Definition dbHeight P p := endHeight (PEof P) p.
Definition dvHeight P p := sizeD (S (Pnx P)) (dbHeight P p-2).
Definition spacing P p := 10<=p /\ p+5<=PEof P<=2*p.
Lemma db_scale P p : spacing P p ->
 (2*P+7<=dbHeight P p /\ dbHeight P p+3<=Pnx P) /\
 dbHeight P p + PEof P = Pnx P + p + 1.
Proof. unfold spacing,dbHeight,endHeight,PEof,Pnx. lia. Qed.
Theorem spacing_step P p : spacing P p ->
 let X:=Pnx P in let t:=dvHeight P p in
 t= dbHeight P p+X+4 /\ PEof X+p+1=t+PEof P /\
 (p+6<=PEof P -> spacing X t).
Proof.
 unfold spacing,dvHeight,dbHeight,endHeight,PEof,Pnx,sizeD,z3. lia.
Qed.
Lemma start_spacing ka : spacing (upstairs ka) (jump_at ka).
Proof.
 destruct (contact_sizes ka) as (H & U & _).
 pose proof (exponent_distance ka). unfold spacing. lia.
Qed.
