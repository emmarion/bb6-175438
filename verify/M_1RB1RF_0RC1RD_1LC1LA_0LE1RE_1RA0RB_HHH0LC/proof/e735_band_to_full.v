(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e26_to_e485_digits
 e39_to_e365_tight e448_to_f23_slots e51_to_e111_item e687_to_x04_spent e714_to_x04_gap e84_to_e714_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e735_band.
Import lin3b1_jump lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e51_wakef lin3e105_skel lin3e123_chk lin3e123_tg lin3e714_train lin3e723_intro
 lin3e724_save lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
Lemma spare_cost P :
 (128<=P)%nat -> let p:=(2*P+3)%nat in
 p4 p<=Z.of_N (6*LpN p)<=Z.of_N (bneed p) /\
 2*Z.of_N (bneed p)<=p4 (Pnx P).
Proof.
 intros L p.
 rewrite bneed_Z,N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
 pose proof (pow4_L p) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (big_price p ltac:(unfold p;lia)) as A.
 assert (U:2*(Z.of_nat p+2)<=p4 p).
 { pose proof (pow4_grow p ltac:(unfold p;lia)).
   pose proof (Z.pow_le_mono_r  (Z.of_nat p+2) 1 4 ltac:(lia) ltac:(lia)).
   change (2^43) with 8796093022208 in *. rewrite Z.pow_1_r in *. lia. }
 assert (C:64*p4 p<=p4 (Pnx P)).
 { change 64 with (4^3). rewrite !p4_eq,<-Z.pow_add_r by lia.
   apply Z.pow_le_mono_r;unfold Pnx,p;lia. }
 lia.
Qed.
Lemma full_cost P g :
 (128<=P)%nat -> (P mod 4=0)%nat -> priceB P g -> residueB P g=3%nat ->
 let p:=(2*P+3)%nat in
 (bneed p<=g)%N /\ p4 p<=Z.of_N (g-bneed p)<=64*p4 (Pnx P) /\ rN (g-bneed p)%N=3%nat.
Proof.
 intros L D A B p. destruct (spare_cost P L) as [[U V] H]. fold p in U,V,H.
 destruct (cost_frozen P D) as [F T]. unfold priceB in A.
 assert (J:Z.of_N (frozenCost P)<=Z.of_N (bneed p)).
 { unfold frozenCost. fold p. rewrite bneed_Z,bneedV_Z by (unfold p;lia).
   assert (Z0:Z.of_N (LpF (p-1))<=Z.of_N (LpF p)).
   { rewrite !LpF_eq. pose proof (pow4_L (p-1)). pose proof (pow4_L p).
     pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (p-1))) (Z.of_nat (S p)) ltac:(clear;lia) ltac:(clear - L p;lia)). lia. }
   lia. }
 assert (Q:0<p4 p) by (rewrite p4_eq;apply Z.pow_pos_nonneg;(clear - p;lia)).
 split;[lia|]. split;[lia|].
 assert (I:Z.of_N (bneed p) mod 4=0).
 { rewrite bneed_Z. apply Nat.mod_divide in D;[|lia]. destruct D as [v D].
   unfold p. lia. }
 unfold residueB,rN in *. apply (f_equal Z.of_nat) in B. apply Nat2Z.inj.
 rewrite N_nat_Z,N2Z.inj_mod in B|-*. change (Z.of_N 4) with 4 in B|-*. lia.
Qed.
End lin3e735_band.

Module lin3e735_wake.
Import lin3b1_jump lin3e51_wakef lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e131_foldw lin3e131_tgw lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend frz1F.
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
End lin3e735_wake.

Module lin3e735_full.
Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e39_sz lin3e51_wakef lin3e111_int lin3e111_marg lin3e707_train lin3e707_cost lin3e714_reserve
 lin3e714_step lin3e714_train lin3e723_word lin3e723_intro lin3e131_foldw lin3e731_render lin3e131_tgw lin3e735_wake lin3e735_band lin3e136_foldv
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend vfrzW frz1F p4 BQ.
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
End lin3e735_full.
