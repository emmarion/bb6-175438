(* lin3xs6_z_v04_frozen: lin3v04_frozen WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v04_frozen. *)
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_skel lin3e107_sweep lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e731_render lin3e93_sweep.
From L3 Require Import lin3e131_tgw lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v04_frozen.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
Local Open Scope nat_scope.
Local Transparent vfrzW.
Lemma frozen_k r X h q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> c=3 \/ c=5 -> margin r X K1 h q c s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G Cc F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 pose proof (bres_lt I) as BL.
 assert (B13:bres I=1 \/ bres I=3) by (unfold bokP in R;lia).
 destruct B13 as [B1|B3].
 - destruct (frz1F_mg Hd q I p m ltac:(lia) M B L B1) as (a & E & H & T).
   exists a. unfold vfrzW,pW,bnW,isW. rewrite B1,G. cbn [Nat.eqb].
   split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
   + pose proof (frz1F_sk _ _ _ _ _ E B1) as Fi. rewrite Len in Fi. exact Fi.
   + eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
 - assert (K:kfrzX (K1,h,q,3)=Some (K1,flipH h,(if Nat.eqb h 1 then S q else q),0)) by reflexivity.
   assert (F3:fits (K1,Hd,q,I) (K1,h,q,3)).
   { split;[reflexivity|]. split;[exact Len|]. split;[reflexivity|]. left. lia. }
   destruct (vfrzX_mg K1 Hd q I p g m ltac:(lia) M B L G
     (kfrzX_law _ _ _ _ _ _ K (proj2 (proj2 (proj2 F3))))) as (a & E & H & T).
   exists a. unfold vfrzW,pW,bnW,isW,pZ,bnZ,vfrzZ,isZ,pX,bnX. rewrite B3. cbn [Nat.eqb kOf isV].
   split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
   + eapply vfrzX_sk;[exact E|exact F3|exact K].
   + eexists. split;[exact H|]. unfold rOK,keep,frzM,frzroom in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma end_false_k r X h q s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV h (q+3) (rN g) a.
Proof.
 intros R0 A Q [L U] F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (K1,h,q,2) false (rN g)=Some (KV,h,3+q,rN g)) by reflexivity.
 destruct (vend_mg K1 Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+3) with (3+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma units_k r P h q s p :
 rOK r -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) K1 h q 0 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) K1 h (q+p) 2 d.
Proof.
 intros R0 L J Q U F. destruct p as [|p];[lia|].
 assert (G:(mkGc K1 0 q<=Z.of_N (6*LpF p))%Z) by exact (N2Z.is_nonneg _).
 destruct (marker_r r (p4 P) K1 h q 0 s (6*LpF p)%N R0 (big_price _ L) Q
   ltac:(discriminate) F G (proj2 (six_bound p P ltac:(lia)))) as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P K1 h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Theorem frozen_entry r P Pw (b:bool) q c s g :
 let p:=2*Pw+3 in
 rOK r -> 128<=P -> p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneed p))%Z -> (BQ (q+p+1)<=Z.of_N (g-bneed p)<=64*p4 P)%Z ->
 (if b then (c=3 \/ c=5) /\ margin r (p4 P) K1 0 q c s else c=3 /\ margin r (p4 P) KE 1 q c s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  (if b then margin r (p4 P) KV 1 (q+p+3) (rN (g-bneed p)) a
   else margin r (p4 P) K1 0 (q+p+3) (rN (g-bneed p)) a).
Proof.
 intros p R0 L J Q U Rm Sc G Gq Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 destruct b.
 - destruct H as (Cc & H).
   destruct (frozen_k r _ 0 q p s g c R0 X ltac:(lia) Rm Sc G Cc H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_k r P 1 q a p R0 L P1 ltac:(lia) ltac:(lia) Next) as (d & V & Last).
   destruct (end_false_k r _ 1 (q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(split;[exact Gq|exact (proj2 Gp)]) Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct H as (-> & H).
   destruct (frozen_e r _ 1 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 0 (S q) 0 a p R0 L P1 ltac:(lia) ltac:(lia) ltac:(left;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 0 (S q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(replace (S q+p) with (q+p+1) by lia;exact Gp) Last) as (y & O & End).
   exists y. split;[|replace (q+p+3) with (S q+p+2) by lia;exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
