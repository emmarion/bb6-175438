(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e15_to_e17_bval e27_to_e38_up e35_to_e702_origin e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow
 e424_to_e580_sound e482_to_e575_prices e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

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

Module lin3e581_range.
Import lin3e267_law lin3e269_middle lin3e270_range lin3e38_lvl lin3e20_zone lin3e40_w3 lin3e35_hcr.
Definition childN k i := (2*S (sizeAt k i)+2)%nat.
Definition childH k i := S (span k i).
Definition bill k i := 5*target k i+19.
Local Opaque PL.
Lemma bill_lower k i : (3<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=bill k i.
Proof.
 intro K. destruct (target_bounds k i K) as (_ & S0 & T).
 unfold bill,childN. lia.
Qed.
End lin3e581_range.

Module lin3e581_gate.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_high lin3s7_blk lin3r20_jumpc
 lin3e270_range lin3e580_sound lin3e581_range lin3e581_prices lin3e531_head.
Local Open Scope nat_scope. Local Open Scope N_scope.
Local Opaque target.
(* A shift w divisible by 64 preserves the suffix test.  The two word
   tests see shifts w and -2w, up to multiples of the window. *)
Theorem shifted_gate k i y h w :
 (3<=k)%nat -> Z.of_N y=(bill k i+w)%Z -> (64 | w)%Z ->
 (4<=h /\ 2*h+h+2<=childN k i)%nat ->
 1<=N.of_nat (childN k i) -> 8*N.of_nat (childN k i)+7<=4^N.of_nat h ->
 4*N.of_nat (childN k i)+7<=y -> 8*y<4^N.of_nat (S h) ->
 (forall a d g j, read_at i a d g -> (1<=j<=h)%nat -> clearance (a*target k i+d+g*w) j) ->
 allGate (childN k i) h h 0 y=true.
Proof.
 intros K E [z D] [H C] N0 B L U Clear. unfold bill in E.
 assert (R:price_end ((y+1) mod 64)).
 { destruct (target_tail k i K) as [q Q].
   destruct (residue_table i) as (_ & _ & _ & _ & R).
   replace ((y+1) mod 64) with (Z.to_N ((5*tail4096 i+20) mod 64));[exact R|].
   apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_add,Z2N.id by (apply Z.mod_pos_bound;lia).
   change (Z.of_N 64) with 64%Z. change (Z.of_N 1) with 1%Z. clear - E D Q;lia. }
 assert (Wd:forall a d g q X, read_at i a d g -> Z.of_N X=(a*target k i+d+g*w+q*mZ h)%Z -> okW (lowW X h)).
 { intros a d g q X W X0. apply (room_ok _ 0 _ I).
   intros j J. rewrite X0. apply shift_clearance.
   - exact (Clear a d g j W J).
   - apply Z.divide_mul_r. apply width_div. lia. }
 assert (M:Z.of_N (4^N.of_nat (S h))=mZ h) by apply powN.
 apply (both_prices (childN k i) h h y ltac:(clear - H;lia) H N0 ltac:(clear - C;lia) B L U R).
 - apply (Wd 5%Z 24%Z 1%Z 0%Z _);[right;left;auto|lia].
 - apply (Wd (-10)%Z (-40)%Z (-2)%Z 1%Z _);[right;right;auto|lia].
Qed.
End lin3e581_gate.
