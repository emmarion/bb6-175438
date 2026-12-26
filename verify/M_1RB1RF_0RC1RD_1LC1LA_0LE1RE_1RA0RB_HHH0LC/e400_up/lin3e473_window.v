From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e28_cert lin3e364_test lin3e473_res lin3e473_digits.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma digits_window ka a k :
 3<=ka -> 5<=i0K ka ->
 winC (2*S (PK ka)+2) k 11 0 (Z.to_N (predictor ka a))=true ->
 allowed ka a k 11 0.
Proof.
 intros H L T c g B G w W A.
 rewrite <- (predict_child _ _ _ _ H L B G W) in T.
 rewrite Z2N.inj_mod in T by (fold w;lia). exact T.
Qed.
Lemma window7 : allowed 7 1 11 11 0.
Proof.
 apply digits_window;[lia|exact (le_n 5)|]. rewrite prediction7.
 vm_compute. reflexivity.
Qed.
