From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land lin3e40_w4 lin3e38_lvl lin3e772_index lin3e9_inv.
From L3 Require lin3e20_zone lin3e774_third lin3e267_small lin3e267_law lin3e267_merge lin3e270_range lin3e270_merge lin3e584_row lin3e267_class lin3e40_w3 lin3e35_hcr lin3e35_kap lin3e41_fin lin3e41_tow.
Local Open Scope Z_scope.
(* lin3xu8_good (stage lin3xu8, ROWGEN): THE DIGITS OF A TRAIN PRICE IN EVERY ROW FOUR AND UP.  Level k and row a variable.
   trainPrice d x asks, for a price in the middle band, that the start of the train be good (digits + two ready windows).  Rows two and three had it
   (lin3e786_good.second_good, lin3e774_third.third_good); here it is for every generated row profile k z, from the row's window theorems
   (lin3e267_merge.mwin5_K for row four, lin3e270_merge.higher_merge above) and its residue (lin3e267_small.small_merge).
   room_up: the sizes of row i: 3h+4 <= P, 16P+48 <= 4^h, 10P+1 < 4T, 4T+20 < 4^h  (P size, h window, T target), by induction on i. *)
Local Notation span := lin3e270_range.span.
Local Notation target := lin3e267_law.target.
Definition roomUp ka i : Prop :=
 let P:=PL ka (S (S i)) in let h:=span ka i in let T:=target ka i in
 (3*h+4<=P)%nat /\ 16*Z.of_nat P+48<=4^Z.of_nat h /\ 10*Z.of_nat P+1<4*T /\ 4*T+20<4^Z.of_nat h.
Theorem room_up ka i : (3<=ka)%nat -> roomUp ka i.
Proof.
 intro K. unfold roomUp. induction i as [|i IH].
 - pose proof (lin3e40_w3.P3_ka ka K) as U. pose proof (lin3e40_w3.P3_u ka K) as V. pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as E.
   unfold span. replace (Z.of_nat (ka+2*0+7)) with (Z.of_nat ka+7) by lia. rewrite Z.pow_add_r by lia. change (4^7) with 16384. cbn [target].
   lia.
 - destruct IH as (A & B & C & D). rewrite (lin3e41_fin.PL_S ka (S (S i))). unfold lin3e20_zone.Pnx.
   replace (span ka (S i)) with (S (S (span ka i))) by (unfold span;lia). cbn [target].
   replace (Z.of_nat (S (S (span ka i)))) with (Z.of_nat (span ka i)+2) by lia. rewrite Z.pow_add_r by lia. change (4^2) with 16.
   split;[lia|]. split;[lia|]. split;lia.
Qed.
Section Row.
Variables (k z:nat).
Hypothesis K : (3<=k)%nat.
Hypothesis Zk : (2*S (span k (lin3e584_row.rowIndex z))<=lin3e35_kap.PbK k)%nat.
Hypothesis Zh : (span k (lin3e584_row.rowIndex z)<=PL k 2)%nat.
Let i := lin3e584_row.rowIndex z.
Let P := PL k (S (S i)).
Let h := span k i.
Let c := lin3e267_law.residue k h i.
Let M := scale (S (S h)).
Lemma dims : dP (lin3e584_row.profile k z)=P /\ dh (lin3e584_row.profile k z)=h /\ dc (lin3e584_row.profile k z)=c.
Proof. split;[reflexivity|]. split;reflexivity. Qed.
Lemma window : mwin false P h h (Z.to_N (chargeAt P c mod M))=true.
Proof.
 pose proof (lin3e267_small.small_merge k h i K Zk Zh) as E. cbv zeta in E. change (PL k (S (S i))) with P in E. change (lin3e267_law.residue k h i) with c in E.
 unfold chargeAt,M,scale. rewrite E. unfold P,h,i.
 destruct z as [|z0].
 - replace (span k (lin3e584_row.rowIndex 0)) with (k+11)%nat by (unfold span,lin3e584_row.rowIndex;lia). exact (lin3e267_merge.mwin5_K k K).
 - exact (lin3e270_merge.higher_merge k (lin3e584_row.rowIndex (S z0)) K ltac:(unfold lin3e584_row.rowIndex;lia)).
Qed.
Lemma charge_mod : exists w,chargeAt P c= -(4*target k i+20)+w*M.
Proof.
 pose proof (lin3e267_small.small_merge k h i K Zk Zh) as E. cbv zeta in E. change (PL k (S (S i))) with P in E. change (lin3e267_law.residue k h i) with c in E. unfold lin3e267_small.shortDm in E.
 assert (Mp:0<M) by apply scale_pos. unfold M,scale in Mp.
 apply Z2N.inj in E;[|apply Z.mod_pos_bound;lia|apply Z.mod_pos_bound;lia].
 pose proof (Z.div_mod (12*Z.of_nat P+16+4*c) (4^Z.of_nat (S (S h))) ltac:(lia)) as A.
 pose proof (Z.div_mod (-(4*target k i+20)) (4^Z.of_nat (S (S h))) ltac:(lia)) as B.
 exists ((12*Z.of_nat P+16+4*c)/4^Z.of_nat (S (S h))-(-(4*target k i+20))/4^Z.of_nat (S (S h))). unfold chargeAt,M,scale. rewrite E in A. nia.
Qed.
Theorem row_digits x : x mod mZ h=c -> digits P h (startT P x).
Proof.
 intro R. destruct (room_up k i K) as (A & B & C & D). fold P h in A,B,C,D.
 destruct charge_mod as (w & W).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U. rewrite R in U.
 assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 assert (Mh:M=16*4^Z.of_nat h) by (unfold M,scale;rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia;ring).
 split;[exact A|]. exists (4*target k i+20),(8*v-x/mZ h-w).
 split.
 - unfold startT,chargeAt in *. rewrite V. rewrite M4 in W|-*. nia.
 - assert (Sh:scale h=4^Z.of_nat h) by reflexivity. fold M. unfold marginSize. rewrite Sh. lia.
Qed.
Theorem row_good x : x mod mZ h=c -> middle P x -> good P h (startT P x).
Proof.
 intros R [Lo Hi].
 pose proof (row_digits x R) as Dg. destruct (room_up k i K) as (A0 & _). fold P h in A0.
 assert (Ac:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ Dg Ac ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. lia. }
 split;[exact Dg|]. split;[exact X|].
 set (a:=chargeAt P c). pose proof window as Wn. fold a in Wn.
 destruct (scale_div (S (S h)) P ltac:(destruct (room_up k i K) as (A & _);fold P h in A;lia)) as [v V]. fold M in V.
 assert (F:startT P x= -a+(8*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold startT,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. nia. }
 split.
 - exact (lin3e774_third.from_window P h a _ Wn X (ex_intro _ _ F)).
 - apply (lin3e774_third.from_window P h a _ Wn);[pose proof (scale_pos (S (S P)));lia|].
   exists (8*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
End Row.
(* in the names of a row: the price of profile k z at any date where its digits hold *)
Theorem profile_good k z x : (3<=k)%nat ->
 (2*S (span k (lin3e584_row.rowIndex z))<=lin3e35_kap.PbK k)%nat -> (span k (lin3e584_row.rowIndex z)<=PL k 2)%nat ->
 let d:=lin3e584_row.profile k z in x mod mZ (dh d)=dc d -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x).
Proof. intros K A B d. exact (row_good k z K A B x). Qed.
