From L3 Require lin3e257_exit lin3e27_geo lin3e34_tr lin3e39_link lin3e523_paid lin3e524_update lin3e8_arith lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e9_unit.
Local Open Scope Z_scope.
Local Opaque lin3r13_psi.psi.
From L3 Require Import lin3e257_exit.
Local Open Scope nat_scope.
Local Opaque exitR.
From L3 Require Import lin3e39_link lin3e523_paid lin3e524_update lin3e27_geo lin3e8_arith.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent exitR.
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
