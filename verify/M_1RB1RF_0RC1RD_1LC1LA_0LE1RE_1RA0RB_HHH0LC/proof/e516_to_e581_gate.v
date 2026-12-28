(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e15_to_e17_bval e27_to_e38_up e35_to_e702_origin e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow
 e424_to_e580_sound e482_to_e575_prices e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e516_unit.
(* A class whose marker is followed by the digits t. *)
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e503_base lin3e503_back lin3e511_test
 lin3e15_inst lin3e38_win lin3e40_w3 lin3e269_suffix lin3e39_ncfz.
Local Open Scope N_scope.
Definition marks cl t := (length (uvi cl)<8)%nat /\ ub cl=3 /\ uD cl=0%Z /\ List.map unfz (uvi cl)=uvi cl /\ NF (uvo cl) /\ length (uvo cl)=S (length (uvi cl)) /\
 okS (uvo cl)=okGS (uvo cl) /\ more (okGS (uvi cl)) (okGS (uvo cl)) /\ follows (uvi cl) t 5.
Lemma marks_cz3 : marks (ucz3 lin3k_phi.pA) [lin3k_phi.pA;pD;pD;pC;pC].
Proof. repeat split;try reflexivity;try (apply Nat.ltb_lt;reflexivity);try (repeat constructor);vm_compute;try discriminate;auto. Qed.
Lemma marks_cb3 : marks ucb3 [lin3k_phi.pA;pC].
Proof. repeat split;try reflexivity;try (apply Nat.ltb_lt;reflexivity);try (repeat constructor);vm_compute;try discriminate;auto. Qed.
Theorem mark_landing cl t P h c x : marks cl t ->
 (length (uvi cl)<h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h -> (c mod 4=3)%Z -> Z.to_N ((AP P+0-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 4^N.of_nat (S (length (uvi cl)))=Tv (uvi cl) -> okW (lowW x h) -> WokG (AP P) cl P h c=true.
Proof.
 intros (_ & Ub & Ud & Un & No & Lo & Oo & Do & Fw & _ & _ & _ & Oi & _) H B C Y X M O.
 destruct (split_end _ x h (proj1 H) Fw X M O) as (u & E & F & A & T).
 pose proof (improve u _ _ Oi Oo Do F A) as S0.
 destruct (ok_complete _ A) as (l & s & D). destruct (ok_complete _ S0) as (m & t0 & G).
 rewrite ordinary_tests in D by (apply NF_app;split;assumption). rewrite ordinary_tests in G by (apply NF_app;split;assumption).
 pose proof (okGS_len _ _ _ D) as L. pose proof (okGS_len _ _ _ G) as I.
 assert (W:length ((pD::u)++uvi cl)=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF ((pD::u)++uvi cl)) by (rewrite <-E;apply NF_lowW).
 refine (WokG_word cl P h c (pD::u) _ _ _ _ (proj2 H) _ _ _ _ (okGS_D _ _ _ D) (okGS_D _ _ _ G) _ _);rewrite ?Un,?Ub,?Ud;try assumption.
 { rewrite C,Y;exact (eq_sym T). }
 all: rewrite length_app in L,I,W;cbn [length] in W;rewrite ?Lo in I;
   pose proof (pow4_Lp (length u+length (uvi cl))) as P1;
   replace h with (S (length u+length (uvi cl))) in B by (clear - W;lia);
   rewrite ?Nat.add_succ_r,?LpN_S in I;(clear - B H I L P1 W;lia).
Qed.
End lin3e516_unit.

Module lin3e524_update.
Import lin3e27_geo lin3e39_link lin3e257_exit lin3e523_paid.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma exit_mass l k r q j :
 2<=l -> (j<=q)%nat ->
 let r1:=Nat.iter q (scG l k) r in
 vL l k (exitR l k r1 j)=muL l^Z.of_nat j*vL l k (Nat.iter (q-j) (scG l k) r).
Proof.
 intros L J r1.
 assert (V:vL l k r1=l^Z.of_nat j*vL l k (Nat.iter (q-j) (scG l k) r)).
 { unfold r1. rewrite !scaled_mass,Z.mul_assoc,<-Z.pow_add_r by lia. f_equal. f_equal. lia. }
 unfold exitR. rewrite V.
 rewrite Z.mul_comm,<-Z.mul_assoc,(Z.mul_comm (l^Z.of_nat j)),Z.div_mul
   by (apply Z.pow_nonzero;lia).
 set (x:=Nat.iter (q-j) (scG l k) r).
 assert (A:forall i, vL l k (Nat.iter i (reG l k) x)=muL l^Z.of_nat i*vL l k x).
 { intro i. induction i as [|i IH].
   - change (muL l^Z.of_nat 0) with 1. rewrite Z.mul_1_l. reflexivity.
   - change (Nat.iter (S i) (reG l k) x) with (reG l k (Nat.iter i (reG l k) x)).
     rewrite vL_reG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite (Z.mul_comm (vL l k x)),<-A.
 unfold vL. rewrite Z.add_simpl_r,(Z.mul_comm (l-1) (Nat.iter _ _ _)),Z.div_mul by lia. ring.
Qed.
End lin3e524_update.

Module lin3e530_ledger.
Import lin3e34_tr lin3e9_unit lin3e257_exit lin3e39_link lin3e523_paid lin3e524_update lin3e27_geo lin3e8_arith.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Scan.
Variables l k r:Z.
Hypothesis L:2<=l.
Definition inputAt Q := Nat.iter Q (scG l k) r.
Definition passAt Q j := exitR l k (inputAt Q) j.
Definition tagged Q := passAt (Q-1).
Definition ledger Q m := map (tagged Q) (seq 0 m).
Lemma first_tagged Q : tagged (S Q) 0=inputAt Q.
Proof.
 unfold tagged,passAt. replace (S Q-1)%nat with Q by lia.
 unfold exitR. change (muL l^Z.of_nat 0) with 1. change (l^Z.of_nat 0) with 1.
 rewrite Z.mul_1_l,Z.div_1_r. apply exact_quotient;[lia|]. unfold vL. ring.
Qed.
Lemma advance_tagged Q j : (j<Q)%nat ->
 tagged (S Q) (S j)=4*tagged (S Q) j-3*tagged Q j.
Proof.
 intro J. unfold tagged,passAt,inputAt. replace (S Q-1)%nat with Q by lia.
 apply (Z.mul_reg_l _ _ (l-1));[lia|].
 assert (A:forall a b, (b<=a)%nat ->
    (l-1)*exitR l k (Nat.iter a (scG l k) r) b=
    muL l^Z.of_nat b*(l^Z.of_nat (a-b)*vL l k r)-k).
 { intros a b B. rewrite <-scaled_mass,<-(exit_mass l k r a b L B). unfold vL. ring. }
 assert (E:forall a b c:Z,a*(b*c)=b*(a*c)) by (intros;ring).
 rewrite Z.mul_sub_distr_l,!(E (l-1) _ (exitR _ _ _ _)).
 rewrite !A by lia.
 replace (Q-S j)%nat with (Q-1-j)%nat by lia.
 replace (Q-j)%nat with (S (Q-1-j)) by lia.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma scan_tags Q t j m :
 (j+m<=Q)%nat ->
 trR t (tagged (S Q) j) (map (gOut t) (map (tagged Q) (seq j m)))=
 map (tagged (S Q)) (seq j (S m)).
Proof.
 revert j. induction m as [|m IH];intros j J;[reflexivity|].
 cbn [seq map trR]. f_equal.
 replace (gOut t (tagged Q j)+4*tagged (S Q) j-t) with (tagged (S Q) (S j))
   by (rewrite advance_tagged by lia;unfold gOut;lia).
 apply (IH (S j));lia.
Qed.
Theorem rewrite_ledger Q m P : (m<=Q)%nat ->
 newL P (inputAt Q) (ledger Q m)=ledger (S Q) (S m).
Proof.
 intro M. pose proof (scan_tags Q (KR P) 0 m M) as T.
 rewrite first_tagged in T. exact T.
Qed.
Theorem drop_ledger Q m P : (m<=Q)%nat ->
 removelast (newL P (inputAt Q) (ledger Q m))=ledger (S Q) m.
Proof.
 intro M. rewrite rewrite_ledger by assumption. unfold ledger.
 rewrite seq_S,map_app. apply removelast_last.
Qed.
Lemma last_ledger Q m P : (m<=Q)%nat ->
 last (newL P (inputAt Q) (ledger Q m)) 0=passAt Q m.
Proof.
 intro M. rewrite rewrite_ledger by exact M. unfold ledger. rewrite seq_S,map_app.
 cbn [map]. rewrite last_last. unfold tagged. replace (S Q-1)%nat with Q by lia. reflexivity.
Qed.
End Scan.
End lin3e530_ledger.

Module lin3e549_four.
Import lin3e27_geo lin3e39_link lin3e524_update lin3e530_ledger.
Section Diagonal.
Variables l k r : Z.
Hypothesis L : 2<=l.
Local Notation pay := (passAt l k r).
Lemma same_marker q j : (j<=q)%nat ->
 pay (S q) j=scG l k (pay q j).
Proof.
 intro J. apply (Z.mul_reg_l _ _ (l-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ k)). change (vL l k (pay (S q) j)=vL l k (scG l k (pay q j))).
 rewrite vL_scG. unfold passAt,inputAt.
 rewrite !exit_mass by lia. replace (S q-j)%nat with (S (q-j)) by lia.
 change (Nat.iter (S (q-j)) (scG l k) r) with (scG l k (Nat.iter (q-j) (scG l k) r)).
 rewrite vL_scG. ring.
Qed.
Lemma next_marker q j : (j<=q)%nat ->
 pay (S q) (S j)=reG l k (pay q j).
Proof.
 intro J. apply (Z.mul_reg_l _ _ (l-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ k)). change (vL l k (pay (S q) (S j))=vL l k (reG l k (pay q j))).
 rewrite vL_reG. unfold passAt,inputAt.
 rewrite !exit_mass by lia. replace (S q-S j)%nat with (q-j)%nat by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Theorem cycle_payments q j : (j<=q)%nat ->
 let x:=pay q j in
 pay (S q) (S j)=reG l k x /\
 pay (S (S q)) (S (S j))=rbG l k x /\
 pay (S (S (S q))) (S (S j))=rcG l k x /\
 pay (S (S (S (S q)))) (S (S (S j)))=rdG l k x /\
 pay (S (S (S (S q)))) (S (S j))=T4G l k x.
Proof.
 intros J x. unfold rbG,rdG,T4G,rcG,x.
 rewrite (next_marker (S (S (S q))) (S (S j))) by lia.
 rewrite (same_marker (S (S (S q))) (S (S j))) by lia.
 rewrite (same_marker (S (S q)) (S (S j))) by lia.
 rewrite (next_marker (S q) (S j)),(next_marker q j) by lia.
 unfold reG,scG,muL. repeat split;ring.
Qed.
End Diagonal.
End lin3e549_four.

Module lin3e580_digit.
Import lin3e35_kap lin3e269_low lin3e267_law.
Local Open Scope nat_scope.
Definition suffixHit i : Z :=
 match i with O=>19%Z | 1=>27%Z | 2=>43%Z | _=>11%Z end.
Lemma target_digit k i : ((5*target k i+19) mod 64=suffixHit i)%Z.
Proof.
 destruct i as [|[|[|i]]].
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (100*(5*Z.of_N (lK k)+2))).
   + left;lia.
   + ring.
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (1000*(5*Z.of_N (lK k)+2)+3)).
   + left;lia.
   + ring.
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (10000*(5*Z.of_N (lK k)+2)+34)).
   + left;lia.
   + ring.
 - destruct (target_suffix k (S (S (S i))) ltac:(lia)) as [v V].
   rewrite V. symmetry. apply (Z.mod_unique _ _ (5*v+2));[left;cbn;lia|cbn [suffixHit];ring].
Qed.
End lin3e580_digit.

Module lin3e581_range.
Import lin3e267_law lin3e269_middle lin3e270_range lin3e38_lvl lin3e20_zone lin3e40_w3 lin3e35_hcr.
Definition childN k i := (2*S (sizeAt k i)+2)%nat.
Definition childH k i := S (span k i).
Definition bill k i := 5*target k i+19.
Local Opaque PL.
Lemma bill_lower k i : (3<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=bill k i.
Proof.
 intro K. unfold bill,childN. induction i as [|i IH].
 - pose proof (P3_u k K). pose proof (lK_Z k ltac:(lia)).
   change (sizeAt k 0) with (PL k 2). cbn [target]. lia.
 - change (sizeAt k (S i)) with (Pnx (sizeAt k i)).
   unfold Pnx. cbn [target]. lia.
Qed.
Local Opaque target sizeAt.
Theorem bill_size k i y :
 (3<=k)%nat -> Z.of_N y=bill k i ->
 let h:=childH k i in let n:=childN k i in
 (4<=h /\ 2*h+h+2<=n)%nat /\
 (1<=N.of_nat n /\ 8*N.of_nat n+7<=4^N.of_nat h /\
  4*N.of_nat n+7<=y /\ 8*y<4^N.of_nat (S h))%N.
Proof.
 intros K E h n. destruct (in_range k i K) as (A & B & C & D).
 pose proof (bill_lower k i K) as L. pose proof (powN h) as H.
 pose proof (powN (S h)) as J. unfold h,childH in H,J. rewrite !powZ_S in H,J. rewrite powZ_S in J.
 unfold bill in E,L. unfold h,n,childH,childN in *.
 assert (4<=S (span k i))%nat by (unfold span;lia).
 repeat split;lia.
Qed.
End lin3e581_range.

Module lin3e581_low.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high.
Definition companion (a d:Z) :=
 (a=5 /\ d=24) \/ (a= -10 /\ d= -40) \/ (a= -10 /\ d= -44).
Lemma target_tail k i : (6<=k)%nat -> (2<=i)%nat ->
 exists q r, target k i=4096*q+r /\
   (r=3512 \/ r=2392 \/ r=3480 \/ r=2072 \/ r=280 \/ r=2840 \/ r=3864 \/ r=1816).
Proof.
 intros K I0. induction I0 as [|i I0 [q [r [E R]]]].
 - destruct (powZ_div 4 k 6 K) as [b B].
   change (powZ 4 6) with 4096 in B.
   pose proof (target_value k 2 ltac:(lia)) as D.
   change (powZ 10 2) with 100 in D.
   exists ((target k 2-3512)/4096),3512. split;[lia|auto].
 - cbn [target]. rewrite E. destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
   + exists (10*q+8),2392. split;[ring|auto 10].
   + exists (10*q+5),3480. split;[ring|auto 10].
   + exists (10*q+8),2072. split;[ring|auto 10].
   + exists (10*q+5),280. split;[ring|auto 10].
   + exists (10*q+0),2840. split;[ring|auto 10].
   + exists (10*q+6),3864. split;[ring|auto 10].
   + exists (10*q+9),1816. split;[ring|auto 10].
   + exists (10*q+4),1816. split;[ring|auto 10].
Qed.
Local Opaque target.
Lemma small_clear k i a d j :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (1<=j<=56)%nat ->
 clearance (a*target k i+d) j.
Proof.
 intros K I0 W [L U] n H.
 destruct (target_tail k i K I0) as [q [r [B R]]].
 destruct (le_dec 5 j) as [J|J].
 - destruct (width_div 5 j J) as [b E]. change (mZ 5) with 4096 in E.
   rewrite E,Z.mul_assoc in H |- *.
   destruct W as [[-> ->]|[[-> ->]|[-> ->]]];destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];lia.
 - assert (j=1%nat \/ j=2%nat \/ j=3%nat \/ j=4%nat) by lia.
   destruct H0 as [-> | [-> | [-> | ->]]];
    [change (mZ 1) with 16 in *|change (mZ 2) with 64 in *|change (mZ 3) with 256 in *|change (mZ 4) with 1024 in *];
    destruct W as [[-> ->]|[[-> ->]|[-> ->]]];destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];lia.
Qed.
End lin3e581_low.

Module lin3e581_middle.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e581_low.
Lemma companion_bound a d x v r :
 companion a d -> 0<x -> 88<v ->
 9*x-(40*a-9*d)=r*v -> v<=9*x+88.
Proof.
 intros W X B E. destruct W as [[-> ->]|[[-> ->]|[-> ->]]];
 destruct (Z.lt_trichotomy r 0) as [L|[L|L]];nia.
Qed.
Local Opaque target powZ mZ.
Lemma medium_clear ka i a d j :
 (3<=ka)%nat -> companion a d -> (56<j<=4*i+20)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (k:=Nat.min i j).
 destruct (two_divides ka i k K ltac:(lia)) as [s E].
 destruct (mod_two k j ltac:(lia)) as [r R].
 pose proof (middle_bound k ltac:(lia)) as M.
 assert (V:powZ 2 (k+3)<=9*(n*mZ j-(a*target ka i+d))+88).
 { apply (companion_bound a d _ _ (9*n*r-a*s) W);[lia|lia|].
   rewrite R. replace ((9*n*r-a*s)*powZ 2 (k+3)) with
     (9*n*(r*powZ 2 (k+3))-a*(s*powZ 2 (k+3))) by ring.
   rewrite <-E. ring. }
 lia.
Qed.
End lin3e581_middle.

Module lin3e581_wide.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high lin3e581_low lin3e581_middle.
Lemma unit_three b i : b mod 3=1 -> powZ b i mod 3=1.
Proof.
 intro H. induction i as [|i IH];[reflexivity|].
 rewrite powZ_S,Z.mul_mod by lia. rewrite H,IH. reflexivity.
Qed.
Lemma uneven k i a d v : companion a d ->
 9*v<>19200*a*powZ 10 i*powZ 4 k.
Proof.
 intros W E.
 assert (B:3*v=6400*a*(powZ 10 i*powZ 4 k)) by (rewrite <-Z.mul_assoc in E;lia).
 apply (f_equal (fun x => x mod 3)) in B. cbv beta in B.
 rewrite Z.mul_comm, Z.mod_mul in B by lia.
 rewrite Z.mul_mod, (Z.mul_mod (powZ 10 i)) in B by lia.
 rewrite !unit_three in B by reflexivity.
 destruct W as [[-> _]|[[-> _]|[-> _]]];discriminate.
Qed.
Local Opaque target powZ.
Lemma large_clear ka i a d j :
 (3<=ka)%nat -> companion a d -> (4*i+20<j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (e:=(j-(2*i+8))%nat).
 destruct (powZ_div 4 ka e ltac:(unfold e;lia)) as [r R].
 destruct (powZ_div 4 (S j) e ltac:(unfold e;lia)) as [q B].
 change (mZ j=q*powZ 4 e) in B.
 pose proof (target_value ka i K) as D.
 set (x:=n*mZ j-(a*target ka i+d)).
 set (t:=9*n*q-19200*a*powZ 10 i*r).
 pose proof (powZ_pos 10 i ltac:(lia)) as P.
 pose proof (wide_bound i j L) as Y. fold e in Y.
 assert (T:t<>0).
 { intro A. apply (uneven ka i a d (n*mZ j) W).
   rewrite B,R. replace (9*(n*(q*powZ 4 e))) with ((9*n*q)*powZ 4 e) by ring.
   unfold t in A. rewrite (proj1 (Z.sub_move_0_r _ _) A). ring. }
 assert (A: -62080*powZ 10 i-88<=t*powZ 4 e /\
              t*powZ 4 e<=9*x+62080*powZ 10 i+88).
 { destruct W as [[-> ->]|[[-> ->]|[-> ->]]];unfold x in *;lia. }
 destruct (Z.lt_trichotomy t 0) as [D0|[D0|D0]];[|contradiction|].
 - pose proof (Z.mul_le_mono_nonneg_r t (-1) (powZ 4 e) ltac:(lia) ltac:(lia)). lia.
 - pose proof (Z.mul_le_mono_nonneg_r 1 t (powZ 4 e) ltac:(lia) ltac:(lia)). unfold x in *. lia.
Qed.
Theorem companion_clear k i a d j :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (1<=j<=k+2*i+8)%nat ->
 clearance (a*target k i+d) j.
Proof.
 intros K I0 W H.
 destruct (le_dec j 56) as [J|J];[exact (small_clear k i a d j K I0 W ltac:(lia))|].
 destruct (le_dec j (4*i+20)) as [B|B].
 - exact (medium_clear k i a d j ltac:(lia) W ltac:(lia)).
 - exact (large_clear k i a d j ltac:(lia) W ltac:(lia)).
Qed.
End lin3e581_wide.

Module lin3e581_words.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e581_low lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e269_suffix lin3e270_range lin3e581_wide
 lin3e581_range.
Lemma shifted_clear a d k i X h q :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (h<=k+2*i+8)%nat ->
 Z.of_N X=a*target k i+d+q*mZ h -> okW (lowW X h).
Proof.
 intros K I0 W L E.
 assert (C:forall j,(1<=j<=h)%nat -> clearance (Z.of_N X) j).
 { intros j J. rewrite E. destruct (width_div j h ltac:(lia)) as [b B].
   intros n H. rewrite B,Z.mul_assoc in H |- *.
   pose proof (companion_clear k i a d j K I0 W ltac:(lia) (n-q*b)).
   rewrite Z.mul_sub_distr_r in H0. lia. }
 destruct (safe_word X h C) as (s & R & _).
 apply okb_ok. eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact R.
Qed.
Local Opaque target.
Lemma bill_words k i y :
 (6<=k)%nat -> (2<=i)%nat -> Z.of_N y=bill k i ->
 let h:=childH k i in let M:=(4^N.of_nat (S h))%N in let a:=(M-(2*y+2))%N in
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros K I0 E h M a. destruct (bill_size k i y ltac:(lia) E) as (_ & _ & _ & L & U).
 fold h M in U. assert (H:(h<=k+2*i+8)%nat) by (unfold h,childH,span;lia).
 assert (R:Z.of_N M=mZ h) by apply powN.
 unfold bill in E. split.
 - apply (shifted_clear 5 24 k i _ _ 0 K I0 ltac:(unfold companion;auto) H). lia.
 - split.
   + apply (shifted_clear (-10) (-40) k i _ _ 1 K I0 ltac:(unfold companion;auto) H). lia.
   + apply (shifted_clear (-10) (-44) k i _ _ 1 K I0 ltac:(unfold companion;auto) H). lia.
Qed.
End lin3e581_words.

Module lin3e581_gate.
Import lin3e9_inv lin3e270_range lin3e580_digit lin3e580_sound lin3e581_range lin3e581_words lin3e581_prices.
Local Open Scope nat_scope. Local Open Scope N_scope.
Lemma bill_last k i y h :
 (2<=i)%nat -> Z.of_N y=bill k i -> 8*y<4^N.of_nat (S h) ->
 ((y+1) mod 64=44 \/ (y+1) mod 64=12) /\ (4^N.of_nat (S h)-(2*y+2)) mod 4=0.
Proof.
 intros I0 E U.
 assert (R:y mod 64=43 \/ y mod 64=11).
 { destruct i as [|[|[|i]]];try lia;[left|right];apply N2Z.inj;
   rewrite N2Z.inj_mod,E;apply target_digit. }
 split.
 - rewrite N.Div0.add_mod by lia. destruct R as [-> | ->];[left|right];reflexivity.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in U |- *.
   symmetry. destruct R;[apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-22))|
   apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-6))];lia.
Qed.
Local Opaque childN childH bill.
Theorem bill_gate k i :
 (6<=k)%nat -> (2<=i)%nat ->
 let h:=childH k i in
 allGate (childN k i) h h 0 (Z.to_N (bill k i mod mZ h))=true.
Proof.
 intros K I0 h. set (y:=Z.to_N (bill k i)).
 assert (E:Z.of_N y=bill k i).
 { unfold y. rewrite Z2N.id;[reflexivity|pose proof (bill_lower k i ltac:(lia));lia]. }
 destruct (bill_size k i y ltac:(lia) E) as ([H C] & N0 & B & L & U).
 fold h in H,C,B,U.
 destruct (bill_last k i y h I0 E U) as [A D].
 destruct (bill_words k i y K I0 E) as (G & F & G2).
 assert (M:Z.of_N (4^N.of_nat (S h))=mZ h) by apply powN.
 rewrite Z.mod_small by (clear - E U M;lia).
 exact (both_prices (childN k i) h h y ltac:(clear - H h;lia) H N0 ltac:(clear - C h;lia) B L U A D G F G2).
Qed.
End lin3e581_gate.
