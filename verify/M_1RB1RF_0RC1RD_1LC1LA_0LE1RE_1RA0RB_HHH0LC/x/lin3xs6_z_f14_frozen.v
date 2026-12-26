(* lin3xs6_z_f14_frozen: lin3f14_frozen WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f14_frozen. *)
From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e107_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e131_foldw lin3e131_tgw lin3e136_foldv lin3e17_val lin3e51_wakef lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e131_foldw lin3e136_foldv lin3e731_render lin3e93_sweep.
From L3 Require Import lin3e131_tgw lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f14_frozen.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
Local Open Scope nat_scope.
Local Transparent vfrzW.
Lemma end_false r X h q s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X K1 h (q+2) (rN g) a.
Proof.
 intros R0 A Q [L U] F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (KE,h,q,2) false (rN g)=Some (K1,h,2+q,rN g)) by reflexivity.
 destruct (vend_mg KE Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+2) with (2+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma frozen_e r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KE h q 3 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KE,h,q,3)=Some (KE,flipH h,(if Nat.eqb h 1 then S q else q),0)) by reflexivity.
 destruct (vfrzX_mg KE Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,frzM,frzroom in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma frozen_v r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KV h q 3 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X KE (flipH h) (if Nat.eqb h 1 then q else q-1) 4 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & E & -> & H).
 assert (Y:bres I=3) by (unfold bokP in H;lia).
 destruct (frzv3F_mg Hd q I p m ltac:(lia) M B L ltac:(lia)) as (a & J & T & V).
 exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb orb].
 split;[exact J|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - pose proof (frzv3F_sk _ _ _ _ _ J ltac:(lia)) as Fits. rewrite E in Fits. exact Fits.
 - eexists. split;[exact T|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma units_from r P h q c s p :
 rOK r -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P -> (c=0 \/ c=4) ->
 margin r (p4 P) KE h q c s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) KE h (q+p) 2 d.
Proof.
 intros R0 L J Q U Cc F. destruct p as [|p];[lia|].
 assert (G:(mkGc KE c q<=Z.of_N (6*LpF p))%Z) by (destruct Cc;subst c;exact (N2Z.is_nonneg _)).
 destruct (marker_r r (p4 P) KE h q c s (6*LpF p)%N R0 (big_price _ L) Q
   ltac:(discriminate) F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P KE h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Theorem frozen_word r P Pw (b:bool) q s g :
 let p:=2*Pw+3 in let q1:=if b then q else q-1 in
 rOK r -> 128<=P -> p<=P -> 66<=q -> q+p<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q1+p)<=Z.of_N (g-bneed p)<=64*p4 P)%Z ->
 (if b then margin r (p4 P) KE 0 q 3 s else margin r (p4 P) KV 0 q 3 s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  margin r (p4 P) K1 1 (q1+p+2) (rN (g-bneed p)) a.
Proof.
 intros p q1 R0 L J Q U Rm Sc G Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 destruct b.
 - destruct (frozen_e r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 1 q 0 a p R0 L P1 ltac:(lia) U ltac:(left;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 1 (q+p) d (g-bneed p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct (frozen_v r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next. fold q1 in Next.
   destruct (units_from r P 1 q1 4 a p R0 L P1 ltac:(unfold q1;lia) ltac:(unfold q1;lia) ltac:(right;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 1 (q1+p) d (g-bneed p)%N R0 X ltac:(unfold q1;lia) Gp Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
