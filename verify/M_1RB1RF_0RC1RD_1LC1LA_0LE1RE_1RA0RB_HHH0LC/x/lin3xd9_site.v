From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e223_token lin3e224_class lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e700_space lin3e712_rest lin3e787_after lin3e787_pair lin3e787_site lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3r_rules lin3v09_head.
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
From L3 Require Import lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site lin3v09_head.
From L3 Require lin3f12_gap lin3b2_rle lin3e20_den lin3e9_inv lin3e699_pin lin3e699_guard lin3e134_tok lin3e0_fastphi lin3h96_gap lin3v07_zero lin3e126_foldz lin3e105_skel lin3e707_token lin3e38_sz lin3e35_hcr lin3f14_gap lin3e9_unit.
From L3 Require Import lin3e227_relay.
From L3 Require Import lin3e93_sweep lin3e705_end lin3e92_crossz lin3e224_rear lin3e35_kap lin3e17_val lin3b1_jump lin3e774_residue lin3xd9_head lin3xd9_merge lin3xd9_step lin3xd9_word lin3xd9_band lin3xd9_tail.
Import ListNotations.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
(* lin3xd9_site: THE SITE LAW OF A CrossTwo STOP WHOSE HEAD MERGES WITH THE WHOLE TRAIN A (every level). *)
Definition mergeBand k q : Prop := mergeBandY k (1021*lin3e699_pin.measured k q).
(* what the reading needs of the word gap: tag t of the first marker, word gap w *)
Definition mergedPrice k (t x:Z) (w:nat) : Prop :=
 let Y:=p4 (upperP k) in let p:=2*PK k+1 in let rest:=Z.to_nat (Z.of_nat w-4-mergePaid k x) in
 (p4 (P0K k)<=t-2<=64*Y)%Z /\ (p4 (P0K k)<=mergeStart k x-2<=64*Y)%Z /\ (mergeStart k x mod 4=2)%Z /\
 4100<=w /\ (mergePaid k x<=Z.of_nat w-4)%Z /\
 bchkG p (N.of_nat rest)=true /\ (Y<=Z.of_N (N.of_nat rest-bneedG p)<=64*Y)%Z /\ rN (N.of_nat rest-bneedG p)=3 /\
 (bnE p<=N.of_nat rest)%N /\ (Y<=Z.of_N (N.of_nat rest-bnE p)<=64*Y)%Z /\ rN (N.of_nat rest-bnE p)=3.
Lemma scale_room k : 3<=k -> (4096*(scale (PK k)*scale (PK k))<=p4 (upperP k) /\ 1000000<=scale (PK k) /\ scale (PK k)=p4 (PK k) /\ p4 (P0K k)<=scale (PK k))%Z.
Proof.
 intro K. pose proof (lin3e38_sz.regP k K) as R. pose proof (lin3e38_sz.A_big _ R) as AB.
 destruct (lin3e707_token.large_scale k K) as (_ & _ & B2).
 split.
 - rewrite p4_eq. unfold scale. replace (Z.of_nat (upperP k)) with (Z.of_nat (PK k)+Z.of_nat (PK k)+(6+Z.of_nat (upperP k-2*PK k-6)))%Z.
   2:{ Local Transparent upperP. unfold upperP,Pnx. Local Opaque upperP. lia. }
   rewrite !Z.pow_add_r by lia. change (4^6)%Z with 4096%Z.
   assert (0<4^Z.of_nat (upperP k-2*PK k-6))%Z by (apply Z.pow_pos_nonneg;lia).
   set (XX:=(4^Z.of_nat (PK k)*4^Z.of_nat (PK k))%Z). assert (0<=XX)%Z by (unfold XX;apply Z.square_nonneg). nia.
 - split;[exact AB|]. split;[symmetry;apply p4_eq|]. unfold scale. rewrite <-p4_eq. exact B2.
Qed.
Lemma merged_price k t x w : 3<=k ->
 (0<=mergeAim k x)%Z -> (2*mergeAim k x<scale (PK k))%Z -> (7*scale (PK k)<=t<=8*scale (PK k))%Z ->
 (2*p4 (upperP k)<=Z.of_nat w<=64*p4 (upperP k))%Z -> rN (N.of_nat w)=3 -> mergedPrice k t x w.
Proof.
 intros K Pos Low (T1 & T2) (W1 & W2) Wr.
 destruct (scale_room k K) as (Up & Big & Es & B2).
 destruct (merged_bill k x K Pos Low) as ((P0 & P1) & P4 & (S0 & S1) & S4).
 destruct (merged_word_cost k K) as (C1 & (C2 & C3) & C4 & (C5 & C6) & C7). cbv zeta in C3,C6.
 pose proof (lin3e38_sz.n_A _ (lin3e38_sz.regP k K)) as NA. pose proof (proj1 (lin3e38_sz.regP k K)) as Gp.
 change (4^Z.of_nat (PK k))%Z with (scale (PK k)) in C3,C6,NA.
 assert (Sq:(1000000*scale (PK k)<=scale (PK k)*scale (PK k))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 unfold mergedPrice. cbv zeta.
 set (Y:=p4 (upperP k)) in *. set (X:=scale (PK k)) in *. set (XX:=(X*X)%Z) in *. set (p:=2*PK k+1) in *.
 set (sc:=mergePaid k x) in *. set (st:=mergeStart k x) in *.
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)).
 assert (Er:Z.of_nat rest=(Z.of_nat w-4-sc)%Z) by (unfold rest;lia).
 assert (E1:(Z.of_N (N.of_nat rest-bneedG p)=Z.of_nat w-4-sc-Z.of_N (bneedG p))%Z) by lia.
 assert (E2:(Z.of_N (N.of_nat rest-bnE p)=Z.of_nat w-4-sc-Z.of_N (bnE p))%Z) by lia.
 assert (W4:(Z.of_nat w mod 4=3)%Z).
 { apply (f_equal Z.of_nat) in Wr. unfold lin3e105_skel.rN in Wr. rewrite N_nat_Z,N2Z.inj_mod,nat_N_Z in Wr. exact Wr. }
 assert (Rs:forall b:Z,(b mod 4=0 -> (Z.of_nat w-4-sc-b) mod 4=3)%Z).
 { intros b Hb. pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D1. rewrite W4 in D1.
   pose proof (Z.div_mod sc 4 ltac:(lia)) as D2. rewrite P4 in D2.
   pose proof (Z.div_mod b 4 ltac:(lia)) as D3. rewrite Hb in D3.
   replace (Z.of_nat w-4-sc-b)%Z with (3+(Z.of_nat w/4-1-sc/4-b/4)*4)%Z by lia. rewrite Z.mod_add by lia. reflexivity. }
 split;[lia|]. split;[lia|]. split;[exact S4|]. split;[lia|]. split;[lia|].
 split. { unfold bchkG. rewrite C1. rewrite (proj2 (Nat.leb_le 3 p)) by (unfold p;lia). rewrite (proj2 (N.leb_le _ _)) by lia. reflexivity. }
 split;[lia|]. split. { apply Nat2Z.inj;unfold rN;rewrite N_nat_Z,N2Z.inj_mod. rewrite E1. exact (Rs _ C4). }
 split;[lia|]. split;[lia|]. apply Nat2Z.inj;unfold rN;rewrite N_nat_Z,N2Z.inj_mod. rewrite E2. exact (Rs _ C7).
Qed.
Definition mergedSite n q rear dst :=
 let ka:=level n in let h:=S (18+4*q) in let d:=3+2*(q+2) in
 let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 let t:=tokJ ka (i+2) (S d+2) in let x:=remT ka (i+2) (S d+2) in
 exists w,mergedPrice ka t x w /\
 tailMerged n (Lres (S n) (Fb1R (S n))) h a (S d)
  (mergedR ka t x (N.of_nat w) (trailRuns (previousGaps ka q) rear)) dst /\
 seriesM ka (S d) (tailSeed (S n)+1) (turnsLeft (S n) h) (mergedObjs n h a (S d)).
Theorem tail_two_merged n q rear c :
 let ka:=level n in 7<=ka ->
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossTwo ->
 mergeBand ka q -> pairSite n q rear CrossTwo c ->
 exists dst,c -[tm]->* dst /\ mergedSite n q rear dst.
Proof.
 intros ka K7 Room Test Bd (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After.
 unfold mergedSite. cbv zeta. fold ka.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (En & Bad).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 1 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+1) with (S k) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S k)) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (placed_trail n (S k) (S d) w l O c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start. rewrite lin3f12_gap.six_gap in Start.
 unfold largeExp in E.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Bad]. }
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q) by (rewrite J;exact (lin3e699_guard.meter_formula ka (q+2))).
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_i2 ka K j (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (lin3e134_tok.Yq_i2 ka K j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 assert (Y2:Yq ka (i+2) (S d+2)=(1021*lin3e699_pin.measured ka q)%Z).
 { rewrite Ej. replace (S d+2) with (S (2+d)) by lia. lia. }
 assert (Bd':=Bd). destruct Bd' as (Bd1 & Bd2).
 assert (Mp:(0<lin3e699_pin.measured ka q)%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
 assert (Cp:(capK ka<=tokJ ka (i+2) (S d+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka K (i+2) (S d+1) ltac:(lia) ltac:(rewrite Ej;unfold lin3e134_tok.expZ;lia))).
   rewrite Ej. replace (S d+1) with (2+d) by lia. lia. }
 assert (V2:valOKh ka (i+2) (S d+2)) by (rewrite Ej;replace (S d+2) with (2+S d) by lia;apply V;lia).
 assert (Ex2:expOK (i+2) (S d+2)) by (exact (valOKh_exp ka K _ _ V2)).
 set (x:=remT ka (i+2) (S d+2)) in *. set (t:=tokJ ka (i+2) (S d+2)) in *.
 destruct (merge_window ka (i+2) (S d+2) K ltac:(lia) Ex2 ltac:(rewrite Y2;exact Bd)) as (Pos & Low). fold x in Pos,Low.
 destruct (band_drop ka x K Pos Low) as (_ & Dl & Dh & _).
 assert (T14:t=(3*(lin3e108_end.UKg (PK ka)-x)+14)%Z).
 { pose proof (tok_div3 ka K (i+2) (S d+2) ltac:(lia) Ex2) as D3. fold t x in D3. pose proof (lin3e108_end.KR_UKg (PK ka) ltac:(unfold PK;lia)). lia. }
 assert (Wf:(2*p4 (upperP ka)<=Z.of_nat w<=64*p4 (upperP ka))%Z /\ rN (N.of_nat w)=3).
 { pose proof (lin3h96_gap.crossing_gap ka _ _ s m K A) as G. cbv zeta in G.
   assert (E1:nextEight (20+8*q+8)=j) by (rewrite J;unfold nextEight;lia).
   assert (E2:twoExtra (S (S (3+2*q)))=d) by (unfold twoExtra,d;lia).
   rewrite E1,E2 in G. exact (G En C). }
 destruct Wf as (Wb & Wr).
 assert (Pr:mergedPrice ka t x w) by (apply merged_price;[exact K|exact Pos|exact Low|lia|exact Wb|exact Wr]).
 assert (Pr':=Pr). destruct Pr' as (_ & _ & _ & W41 & Rm & _).
 destruct (finish_cross_merged n l (S k) a (S d) w O c K7 A4 ltac:(lia) X ltac:(lia) Ex Price Cp V2 Pos Low W41 Rm Start)
  as (dst & Run & End & Ser).
 exists dst. split;[exact Run|]. exists w. split;[exact Pr|exact (conj End Ser)].
Qed.
