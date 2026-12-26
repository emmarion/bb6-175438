From L3 Require lin3e257_measured lin3e259_trail lin3e27_geo lin3e34_tr lin3e38_k2 lin3e504_age lin3e504_update lin3e8_arith lin3e9_unit lin3h15_base lin3h15_e504_class lin3h15_e504_hist.
From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
From L3 Require Import lin3e27_geo lin3e38_k2.
Import ListNotations.
From L3 Require Import lin3e504_age lin3e259_trail lin3e257_measured lin3e34_tr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
From L3 Require Import lin3e8_arith lin3e9_unit.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e504_update lin3h15_base lin3h15_e504_hist lin3h15_e504_class.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Definition mark ka Q := trailAt (lowD ka 3) (due ka Q).
Lemma first_mark ka Q : (6<=ka)%nat -> mark ka (S Q) 0=due ka Q.
Proof.
 intro K. unfold mark. rewrite written_value by lia. unfold old.
 replace (S Q-1)%nat with Q by lia. reflexivity.
Qed.
Theorem advance_mark ka Q j :
 (6<=ka)%nat -> (j<Q)%nat ->
 mark ka (S Q) (S j)=4*mark ka (S Q) j-3*mark ka Q j.
Proof.
 intros K J. unfold mark. rewrite !written_value by lia. unfold old.
 replace (S Q-S (S j))%nat with (Q-S j)%nat by lia.
 replace (S Q-S j)%nat with (S (Q-S j)) by lia.
 rewrite (due_step ka (Q-S j) K),aged_scale.
 set (x:=due ka (Q-S j)).
 change (muL lam2*aged ka j x+4*kap2K ka=4*(lam2*aged ka j x+kap2K ka)-3*aged ka j x).
 unfold muL. ring.
Qed.
Lemma scan_marks ka Q t j m :
 (6<=ka)%nat -> (j+m<=Q)%nat ->
 trR t (mark ka (S Q) j) (map (gOut t) (map (mark ka Q) (seq j m)))=
 map (mark ka (S Q)) (seq j (S m)).
Proof.
 intros K. revert j. induction m as [|m IH];intros j J;[reflexivity|].
 cbn [seq map trR]. f_equal.
 replace (gOut t (mark ka Q j)+4*mark ka (S Q) j-t) with (mark ka (S Q) (S j))
   by (rewrite advance_mark by lia;unfold gOut;lia).
 apply (IH (S j));lia.
Qed.
Theorem rewrite_row ka Q m P : (6<=ka)%nat -> (m<=Q)%nat ->
 newL P (due ka Q) (writes ka Q m)=writes ka (S Q) (S m).
Proof.
 intros K M. pose proof (scan_marks ka Q (KR P) 0 m K M) as T.
 rewrite first_mark in T by exact K. exact T.
Qed.
Theorem drop_row ka Q m P : (6<=ka)%nat -> (m<=Q)%nat ->
 removelast (newL P (due ka Q) (writes ka Q m))=writes ka (S Q) m.
Proof.
 intros K M. rewrite rewrite_row by assumption. unfold writes.
 rewrite seq_S,map_app. apply removelast_last.
Qed.
End Line.
