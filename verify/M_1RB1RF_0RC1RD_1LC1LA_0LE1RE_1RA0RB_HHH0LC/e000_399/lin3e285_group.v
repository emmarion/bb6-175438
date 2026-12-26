From L3 Require lin3e263_rule lin3e273_local lin3e283_age lin3e283_test lin3e285_index.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_rule lin3e283_age lin3e283_test lin3e273_local lin3e285_index.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e258_forecast.forecast lin3e259_origin.recover.
Lemma skip_history d f ds e z Q F top i j :
 Q mod 4=0 -> j<4 ->
 history (4*i+j) (d::f::ds) e z Q F top=history (4*i) (d::f::ds) e z Q F top.
Proof.
 intros H. induction j as [|j IH];intro J;[rewrite Nat.add_0_r;reflexivity|].
 rewrite Nat.add_succ_r. cbn [history].
 assert (E:fullAt (Q+(4*i+j))=false).
 { unfold fullAt. rewrite clock_position by lia. apply Nat.eqb_neq. lia. }
 cbn [newFields]. rewrite E. apply IH. lia.
Qed.
Lemma visit_history d f ds e z Q F top i :
 ready_date z Q ->
 history (4*i) (d::f::ds) e z Q F top=
 history i (f::ds) e (over z) (age z Q) (pass_up d z Q F) top.
Proof.
 intros L. induction i as [|i IH];[reflexivity|].
 replace (4*S i) with (S (4*i+3)) by lia. cbn [history].
 rewrite skip_history by (destruct L;lia). rewrite IH.
 assert (E:fullAt (Q+(4*i+3))=true).
 { unfold fullAt. rewrite clock_position by (destruct L;lia). reflexivity. }
 cbn [newFields]. rewrite E,upper_position by exact L. reflexivity.
Qed.
Lemma fourth_at d f ds e z Q F top i :
 ready_date z Q ->
 let t:=4*i+3 in let r:=F t in
 canPay (d::f::ds) e z (Q+t) r (history t (d::f::ds) e z Q F top) <->
 payable d r (lower_fields d z (Q+t) r) /\
 canPay (f::ds) e (over z) (age z Q+i) (pass_up d z Q F i)
   (history i (f::ds) e (over z) (age z Q) (pass_up d z Q F) top).
Proof.
 intros L. cbv zeta. rewrite skip_history by (destruct L;lia). rewrite visit_history by exact L.
 assert (E:fullAt (Q+(4*i+3))=true).
 { unfold fullAt. rewrite clock_position by (destruct L;lia). reflexivity. }
 assert (B:lost z<=(Q+(4*i+3))/4).
 { eapply Nat.le_trans;[exact (proj2 L)|]. apply Nat.div_le_mono;lia. }
 cbn [canPay]. rewrite E,upper_position by exact L.
 split;intros [P T];split;try exact P;[exact (proj2 T)|exact (conj B T)].
Qed.
