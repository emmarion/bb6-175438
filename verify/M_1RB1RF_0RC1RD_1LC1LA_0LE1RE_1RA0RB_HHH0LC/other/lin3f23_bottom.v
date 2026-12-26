From BusyCoq Require Individual62.
From L3 Require lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e123_chk lin3e136_foldv lin3e17_ret lin3e20_zone lin3e223_place lin3e27_merge lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e42_fast lin3e51_vbf lin3e51_wakef lin3e548_cut lin3e557_fields lin3e668_law lin3e707_cost lin3e714_train lin3e720_law lin3e722_cap lin3e722_gap lin3e722_price lin3e723_intro lin3e723_word lin3e724_origin lin3e724_save lin3e731_render lin3e77_real lin3e93_sweep lin3e9_unit lin3f23_slots.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_lvl lin3e105_skel lin3e111_marg lin3e123_chk lin3e223_place lin3e707_cost lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e548_cut lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e668_law lin3e557_fields lin3e27_merge lin3e35_hcr lin3e42_fast lin3e123_chk lin3e51_wakef lin3e51_vbf lin3e17_ret lin3e77_real lin3e722_cap lin3e722_gap lin3e722_price lin3e723_word lin3e723_intro lin3e724_save lin3e724_origin lin3e731_render lin3e136_foldv lin3f23_slots lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma square_scale P :
 p4 (2*P+1)=(4*(p4 P*p4 P))%Z /\ p4 (2*P+4)=(256*(p4 P*p4 P))%Z /\ p4 (2*P+3)=(64*(p4 P*p4 P))%Z.
Proof.
 replace (2*P+4) with (S (S (S (2*P+1)))) by lia. replace (2*P+3) with (S (S (2*P+1))) by lia.
 rewrite !p4S'. replace (2*P+1) with (S (P+P)) by lia. rewrite p4S',!p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
 lia.
Qed.
Lemma gap_large P b q :
 RegA P -> P mod 4=0 -> 128<=P -> earlyPrice P b -> q<=limit (2*P+1) ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 (BQ q<=Z.of_N G<=64*p4 (2*P+4))%Z /\ rN G=1.
Proof.
 intros R D L (B0 & B1 & B2) Q G.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as E. cbv zeta in O.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (square_scale P) as (S1 & S4 & _). rewrite S1 in C. rewrite S4.
 pose proof (big_price P L) as Bp. rewrite p4_eq in *.
 set (A:=(4^Z.of_nat P)%Z) in *. set (O1:=OGc (S P) (KR P) true) in *.
 assert (J:(0<=(128*A+1)*b+O1)%Z) by nia.
 unfold G. split.
 - rewrite (Z2N.id _ J). split;[nia|nia].
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,(Z2N.id _ J). change (Z.of_N 4) with 4%Z.
   assert (A4:exists a,A=(4*a)%Z).
   { unfold A. destruct P as [|P'];[lia|]. exists (4^Z.of_nat P')%Z.
     rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
   destruct A4 as [a A4].
   pose proof (Z.div_mod b 4 ltac:(lia)) as Db. pose proof (Z.div_mod O1 4 ltac:(lia)) as Do.
   replace ((128*A+1)*b+O1)%Z with (1+(128*a*b+b/4+O1/4+1)*4)%Z by lia.
   rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma merged_word P g q :
 let p:=2*P+3 in
 RegA P -> 128<=P -> priceB P g -> residueB P g=3 -> q<=limit (2*P+1) ->
 bchk p g=true /\ (BQ q<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z /\ rN (g-bneed p)=3.
Proof.
 intros p R L Pr Rs Q.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (square_scale P) as (S1 & S4 & S3). rewrite S1 in C.
 pose proof (paid_space P L) as Sp. pose proof (big_price P L) as Bp.
 pose proof (pow4_L p) as E1. rewrite <-p4_eq in E1.
 replace (S p) with (2*P+4) in E1 by (unfold p;lia). rewrite S4 in E1.
 pose proof (pow4_L (p-1)) as E2. rewrite <-p4_eq in E2.
 replace (S (p-1)) with (2*P+3) in E2 by (unfold p;lia). rewrite S3 in E2.
 pose proof (bneed_Z p) as N1. pose proof (bneedV_Z p ltac:(unfold p;lia)) as N2.
 rewrite LpF_eq in N1,N2.
 unfold priceB,frozenCost in Pr. fold p in Pr.
 unfold residueB,frozenCost in Rs. fold p in Rs.
 set (T:=(p4 P*p4 P)%Z) in *. assert (T0:(4096<=T)%Z) by (unfold T;nia).
 assert (Le:(bneed p<=g)%N) by lia.
 split;[|split].
 - unfold p in *. unfold bchk. rewrite (child_length _ (proj1 (proj2 R))).
   rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 1 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) Le). reflexivity.
 - lia.
 - unfold rN in *.
   assert (Eq:(g-bneedV p=(g-bneed p)+2*(lin3b1_jump.LpN p-lin3b1_jump.LpN (p-1))*4)%N) by lia.
   rewrite Eq,N.Div0.mod_add in Rs. exact Rs.
Qed.
Lemma frozen_rear P g T :
 den (runsB P (Some g) T) 0inf=itemV (Bword P g) (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den.
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword,asItem. cbn. reflexivity.
Qed.
Local Opaque lin3e505_pay.exitPay lin3e549_second.normalGap OGc KR finalCall rootAge lin3e288_reserve.save.
Lemma second_facts k C q :
 let u:=S (finalCall C) in let P:=upperP k in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=2 -> q<=limit (2*P+1) ->
 RegA P /\ 128<=P /\
 (BQ q<=Z.of_N (largeGap k u)<=64*p4 (2*P+4))%Z /\ rN (largeGap k u)=1 /\
 priceB P (lin3e720_law.merged k u) /\ residueB P (lin3e720_law.merged k u)=3.
Proof.
 intros u P K F L12 H Q.
 assert (R:RegA P) by exact (regA_PL k 1 ltac:(lia)).
 assert (D:P mod 4=0).
 { apply Nat.Lcm0.mod_divide. exists (PK k+2). unfold P,upperP,Pnx. lia. }
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1;change (976<=P) in F1;lia).
 destruct (two_prices k C K F L12 H) as (Xa & Yb).
 destruct (second_dates C L12 H) as (D2 & CE).
 assert (V:4*u+7<C).
 { clear -CE. Local Transparent rootAge. unfold rootAge in CE. Local Opaque rootAge. fold u in CE. lia. }
 pose proof (return_price k C u K F V) as Rich.
 split;[exact R|]. split;[exact L|].
 destruct (gap_large P _ q R D L Yb Q) as (Gb & Gr).
 split;[exact Gb|]. split;[exact Gr|].
 exact (saved_price P _ _ _ R D Xa Yb Rich).
Qed.
Local Opaque largeGap lin3e720_law.merged lin3e720_land.slots.
