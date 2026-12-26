From BusyCoq Require TM.
From L3 Require lin3e134_tok lin3e20_zone lin3e221_loop lin3e223_place lin3e308_test lin3e35_kap lin3e368_origin lin3e448_cross lin3e699_guard lin3e699_pin lin3e700_space lin3e701_range lin3e774_residue lin3e787_after lin3e787_pair lin3e787_site lin3e787_stop lin3e787_visit lin3e83_law lin3e92_inv lin3e93_sweep lin3f01_site lin3r_rules lin3v04_band lin3v08_short lin3v08_site lin3w59_switch lin3w60_band.
From L3 Require Import lin3e92_inv lin3e83_law lin3e448_cross.
Local Open Scope Z_scope.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e699_pin lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e787_visit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e134_tok lin3e223_place lin3e308_test lin3e368_origin lin3e92_inv lin3e83_law lin3e35_kap lin3e448_cross lin3e700_space lin3e787_after lin3e787_site lin3e787_stop lin3e787_pair lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3f01_site lin3e701_range.
Local Open Scope nat_scope.
Local Notation scale := lin3e774_residue.scale.
Local Transparent upperP.
Lemma big_upper ka : (3<=ka)%nat -> (4096*(scale (PK ka)*scale (PK ka))<=p4 (upperP ka) /\ 256*(scale (PK ka)*scale (PK ka))+18*Z.of_nat (PK ka)+44<=p4 (upperP ka) /\ 4100<=p4 (upperP ka))%Z.
Proof.
 intro K.
 assert (UP:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (E:(p4 (upperP ka)=4^Z.of_nat (upperP ka))%Z) by apply p4_eq.
 assert (S2:(scale (PK ka)=4^Z.of_nat (PK ka))%Z) by reflexivity.
 assert (E2:(4^Z.of_nat (upperP ka)=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))*4^8)%Z).
 { rewrite UP. rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 assert (L:(Z.of_nat (PK ka)<4^Z.of_nat (PK ka))%Z).
 { apply Z.pow_gt_lin_r;lia. }
 assert (X1:(1<=4^Z.of_nat (PK ka))%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)));lia).
 set (x:=(4^Z.of_nat (PK ka))%Z) in *. rewrite E,E2,S2.
 assert (H1:(x*x<=x*x*(x*x))%Z) by (rewrite <-(Z.mul_1_r (x*x)) at 1;apply Z.mul_le_mono_nonneg_l;nia).
 change (4^8)%Z with 65536%Z. nia.
Qed.
Theorem switch_shortX ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 (421*4^Z.of_nat (PK ka)<15*deficit ka i (2+t)<=472*4^Z.of_nat (PK ka))%Z ->
 lin3v08_short.shortMergeX ka i t.
Proof.
 intros K V Data Band l w R W.
 destruct (big_upper ka K) as (B1 & B2 & B3).
 destruct (lin3w59_switch.base_switchWX ka i t K V Data Band l w R ltac:(lia) ltac:(lia))
   as (g & Rt & G6 & G4 & Gh & Gu & S4 & Sc & ER & Run).
 exists g. eexists. exists Rt. split;[exact G6|]. split;[exact G4|]. split;[lia|]. split;[exact S4|]. split;[exact Sc|].
 split;[clear -Sc B2 W;lia|]. split;[exact B1|]. split;[exact ER|exact Run].
Qed.
Definition switchTwo k q :=
 let x:=(1021*measured k q)%Z in (2401*x<=472*2^pK k /\ 421*2^pK k<2399*x)%Z.
Lemma switch_two_stop k q : switchTwo k q -> chooseStop k q=MergeTwo.
Proof.
 unfold switchTwo,chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q)%Z by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 destruct (Z.leb_spec (2^pK k) (160*1021*measured k q));[reflexivity|lia].
Qed.
Theorem switch_two_deficit k : (7<=k)%nat ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 switchTwo k q ->
 (421*4^Z.of_nat (PK k)<15*deficit k (j+2) (2+S d)<=472*4^Z.of_nat (PK k))%Z.
Proof.
 intros K q j d [Hi Lo]. destruct (lin3v04_band.pair_two_price k K) as [E Y]. fold q j d in E,Y.
 destruct (lin3v04_band.deficit_Y k (j+2) (2+S d) ltac:(lia) ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Y. rewrite <-Y in Lo,Hi.
 split.
 - exact (lin3w60_band.edge_sw_lo _ _ z _ (proj1 (lin3e134_tok.A_big k ltac:(lia))) (lin3e134_tok.u_le k ltac:(lia)) U H3 Lo).
 - exact (lin3w60_band.edge_sw_hi _ _ z _ (proj1 (lin3e134_tok.A_big k ltac:(lia))) (lin3e134_tok.u_le k ltac:(lia)) U H3 Hi).
Qed.
Theorem tail_switch_baseX n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (421*4^Z.of_nat (PK ka)<15*deficit ka (j+2) (2+S d)<=472*4^Z.of_nat (PK ka))%Z ->
 pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ lin3v08_site.shortSiteX n q rear dst.
Proof.
 intros ka j d Room Test Band Site.
 apply (lin3v08_site.tail_shortX n q rear c Room Test);[|exact Site].
 destruct (turn_facts n q Room) as (K & J & E & _). fold ka in K,J,E.
 pose proof (four_valid _ _ _ E) as V. fold j d in V.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 apply (switch_shortX ka (j+2) (S d) K V2);[|exact Band].
 destruct Site as (_ & s & m & _ & _ & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 exact (proj1 After).
Qed.
Theorem site_switch_baseX n U c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> chooseStop k q=MergeTwo ->
 (421*4^Z.of_nat (PK k)<15*deficit k (j+2) (2+S d)<=472*4^Z.of_nat (PK k))%Z ->
 siteAt n U c ->
 exists dst,c -[tm]->* dst /\ lin3v08_site.shortSiteX n q (lastRear k U) dst.
Proof.
 intros k q j d K Stop Band (_ & _ & Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (tail_switch_baseX n q _ c (room_to_cross n K) Test Band Site).
Qed.
Theorem site_switch_bandX n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> switchTwo k q -> siteAt n U c ->
 exists dst,c -[tm]->* dst /\ lin3v08_site.shortSiteX n q (lastRear k U) dst.
Proof.
 intros k q K B Site.
 exact (site_switch_baseX n U c K (switch_two_stop _ _ B) (switch_two_deficit k K B) Site).
Qed.
