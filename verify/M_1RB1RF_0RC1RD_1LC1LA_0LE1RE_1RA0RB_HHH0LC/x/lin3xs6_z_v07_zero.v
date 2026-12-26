(* lin3xs6_z_v07_zero: lin3v07_zero WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v07_zero. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3d25_train lin3e105_skel lin3e107_cfold lin3e111_conv lin3e111_marg lin3e17_val lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e683_rank lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e758_atom lin3e758_cash lin3e758_cost lin3e758_floor lin3e758_ice lin3e758_width lin3e82_word lin3e93_frz lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3i03_meter lin3k_phi lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require Import lin3e82_word lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3e93_sweep.
From Coq Require Import Bool.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e51_wake lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v07_zero.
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
Lemma zero_e r X q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 1<=p -> (bnE p<=g)%N -> margin r X KE 1 q 0 s ->
 exists a,vfrz0 s p g=Some a /\ margin r X KE 0 (S q) 2 a.
Proof.
 intros R0 A Q L U P1 G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B0:bres I=0) by (unfold bokP in R;lia).
 destruct Hd as [|hd [|hd2 Hd]];try discriminate Len.
 destruct (frz0_mg hd q I p g m ltac:(lia) M B L P1 G B0) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - exact (frz0_sk _ _ _ _ _ _ E).
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma units_two r P h q s p :
 rOK r -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) KE h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) KE h (q+p) 2 d.
Proof.
 intros R0 L J Q U F.
 exact (scale_six r P KE h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) q s Q U F).
Qed.
Theorem zero_word r P p q s g :
 rOK r -> 128<=P -> 1<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> (bnE p<=g)%N ->
 (BQ (q+p+1)<=Z.of_N (g-bnE p)<=64*p4 P)%Z ->
 margin r (p4 P) KE 1 q 0 s ->
 exists a,vzero s p g=Some a /\ margin r (p4 P) K1 0 (q+p+3) (rN (g-bnE p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp H.
 pose proof (big_price _ L) as X.
 destruct (zero_e r _ q p s g R0 X ltac:(lia) Rm Sc ltac:(lia) G H) as (a & Eq & Next).
 destruct (units_two r P 0 (S q) a p R0 L J ltac:(lia) ltac:(lia) Next) as (d & V & Last).
 destruct (end_false r _ 0 (S q+p) d (g-bnE p)%N R0 X ltac:(lia)
   ltac:(replace (S q+p) with (q+p+1) by lia;exact Gp) Last) as (y & O & End).
 exists y. split;[|replace (q+p+3) with (S q+p+2) by lia;exact End]. unfold vzero. rewrite Eq,V. exact O.
Qed.
