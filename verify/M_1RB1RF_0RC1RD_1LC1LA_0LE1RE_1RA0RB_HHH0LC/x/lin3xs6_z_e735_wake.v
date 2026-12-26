(* lin3xs6_z_e735_wake: lin3e735_wake WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e735_wake. *)
From L3 Require lin3b1_jump lin3e105_skel lin3e111_marg lin3e123_tg lin3e131_foldw lin3e131_tgw lin3e51_wakef lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e51_wakef lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e131_foldw lin3e93_sweep.
From L3 Require Import lin3e131_tgw lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3e735_wake.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
Local Transparent vfrzW.
Lemma wake_one r X q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N (6*LpN p)<=X)%Z ->
 bchk p g=true -> margin r X K1 0 q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X K1 1 q 0 a.
Proof.
 intros R A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & E & -> & H).
 assert (Y:bres I=1) by (unfold bokP in H;lia).
 destruct (frz1F_mg Hd q I p m ltac:(lia) M B L Y) as (a & J & T & V).
 exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb].
 split;[exact J|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - pose proof (frz1F_sk _ _ _ _ _ J Y) as Fits. rewrite E in Fits. exact Fits.
 - eexists. split;[exact T|]. unfold keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma close_one r X q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 1 q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV 1 (q+3) (rN g) a.
Proof.
 intros R A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & H).
 assert (K:kend (K1,1,q,2) false (rN g)=Some (KV,1,3+q,rN g)) by reflexivity.
 destruct (vend_mg K1 Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K H)) as (a & E & J & T).
 exists a. split;[exact E|]. split.
 - replace (q+3) with (3+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact J|]. unfold keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
