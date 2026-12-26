(* lin3ya8_z_xb8_zeron: lin3xb8_zeron over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e107_sweep lin3e131_foldw.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require Import lin3e82_word lin3e111_conv lin3e93_sweep.
From Coq Require Import Bool.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e51_wake lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3v07_zero lin3xs6_z_v07_zero lin3e133_frzb lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3xb8_zeron.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
Local Open Scope nat_scope.
Local Transparent BQ.
Local Opaque BQ.
Lemma zeroN_e r X q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 1<=p -> (bnE p<=g)%N -> margin r X KE 0 q 0 s ->
 exists a,vfrz0n s p g=Some a /\ margin r X KE 1 q 2 a.
Proof.
 intros R0 A Q L U P1 G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B0:bres I=0) by (unfold bokP in R;lia).
 destruct Hd as [|hd Hd];[|discriminate Len].
 destruct (frz0n_mg q I p g m ltac:(lia) M B L P1 G B0) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - exact (frz0n_sk _ _ _ _ _ E).
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Theorem zeroN_word r P p q s g :
 rOK r -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> (bnE p<=g)%N ->
 (BQ (q+p)<=Z.of_N (g-bnE p)<=64*p4 P)%Z ->
 margin r (p4 P) KE 0 q 0 s ->
 exists a,vzeroN s p g=Some a /\ margin r (p4 P) K1 1 (q+p+2) (rN (g-bnE p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp H.
 pose proof (big_price _ L) as X.
 destruct (zeroN_e r _ q p s g R0 X Q Rm Sc ltac:(lia) G H) as (a & Eq & Next).
 destruct (units_two r P 1 q a p R0 L J Q U Next) as (d & V & Last).
 destruct (end_false r _ 1 (q+p) d (g-bnE p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. split;[|exact End]. unfold vzeroN. rewrite Eq,V. exact O.
Qed.
