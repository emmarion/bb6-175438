(* lin3xs6_z_e734_hold: lin3e734_hold WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e734_hold. *)
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_vbf lin3e105_skel lin3e107_skel lin3e107_sweep lin3e111_marg lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3e734_hold.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ vfrzX vmk vend.
Lemma variable_frozen r X q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=frzroom KV p<=64*X)%Z ->
 bchkV p g=true -> margin r X KV 1 q 1 s ->
 exists a,vfrzX s p g=Some a /\ margin r X KE 0 q 5 a.
Proof.
 intros Pos A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KV,1,q,1)=Some (KE,0,q,5)) by reflexivity.
 destruct (vfrzX_mg KV Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,frzM in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma variable_false r X q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE 0 q 2 s ->
 exists a,vend s false g=Some a /\ margin r X K1 0 (q+2) (rN g) a.
Proof.
 intros Pos A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (KE,0,q,2) false (rN g)=Some (K1,0,2+q,rN g)) by reflexivity.
 destruct (vend_mg KE Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+2) with (2+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
