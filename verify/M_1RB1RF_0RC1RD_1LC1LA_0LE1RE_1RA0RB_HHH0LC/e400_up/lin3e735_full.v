From L3 Require lin3e0_fastphi lin3e111_int lin3e111_marg lin3e131_foldw lin3e131_tgw lin3e136_foldv lin3e17_val lin3e20_zone lin3e39_sz lin3e51_wakef lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e723_intro lin3e723_word lin3e731_render lin3e735_band lin3e735_wake lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e39_sz lin3e51_wakef lin3e111_int lin3e111_marg lin3e707_train lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e723_word lin3e723_intro lin3e131_foldw lin3e136_foldv lin3e731_render lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e131_tgw lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
From L3 Require Import lin3e735_wake lin3e735_band lin3e136_foldv lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
Lemma plain_train r P p q s :
 (1<=r)%Z -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) K1 1 q 0 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) K1 1 (q+p) 2 d.
Proof.
 intros R L J Q U F. destruct p as [|p];[lia|].
 destruct (bank_marker r (p4 P) K1 1 q 0 s (6*LpF p)%N R
   (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q
   ltac:(discriminate) F (N2Z.is_nonneg _) (proj2 (six_bound _ _ ltac:(exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (proj2 J))))))
   as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P K1 1 p R L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Definition fullRoom r P q :=
 (1<=r<=Z.of_nat P)%Z /\ 128<=P /\ Pnx P+P+1<=q /\ q<=limit P.
Lemma long_price P q :
 128<=P -> q<=limit P ->
 let p:=2*P+3 in
 (BQ q<=p4 p /\ BQ (q+p)<=p4 p)%Z /\ q+p<=limit (Pnx P).
Proof.
 intros L U p.
 assert (A:q+p<=limit p) by (unfold limit,p in *;rewrite !Nat.pow_2_r in *;nia).
 split.
 - split;apply small_cost;[unfold p;lia|unfold limit in A;lia|unfold p;lia|exact A].
 - unfold limit,Pnx,p in *. rewrite !Nat.pow_2_r in *. nia.
Qed.
Theorem lone_B r P q s g :
 let p:=2*P+3 in
 (1<=r)%Z -> 128<=P -> P mod 4=0 -> ChSz P -> 64<=q -> q<=limit P ->
 priceB P g -> residueB P g=3 -> margin r (p4 (Pnx P)) K1 0 q 1 s ->
 exists a,vitemV s (Bword P g)=Some a /\ margin r (p4 (Pnx P)) KV 1 (q+p+3) 3 a.
Proof.
 intros p R L D Word Q U B T H.
 destruct (long_price _ _ L U) as ([A C] & E).
 destruct (spare_cost _ L) as [[Y F] G].
 destruct (full_cost _ _ L D B T) as (J & W & Z0). fold p in A,C,E,Y,F,G,J,W,Z0.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X.
 destruct (wake_one r (p4 (Pnx P)) q p s g R X Q ltac:(lia) ltac:(lia)
   (bchk_fz _ _ (child_length _ Word) ltac:(lia) J) H) as (a & Eq & Pw & Bw & Next).
 destruct (plain_train r _ p q a R I ltac:(unfold Pnx,p;lia) Q E Next) as (d & V & Last).
 destruct (close_one r _ (q+p) d (g-bneed p)%N R X ltac:(lia) ltac:(lia) ltac:(lia) Last)
    as (y & O & End).
 rewrite Z0 in End. exists y. split;[|exact End].
 cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw,Bw,V. exact O.
Qed.
