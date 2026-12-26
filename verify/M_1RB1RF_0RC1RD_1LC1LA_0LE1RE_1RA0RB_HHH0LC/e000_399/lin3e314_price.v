From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e263_age.
Import ListNotations.
From L3 Require Import lin3e289_lower lin3e302_test lin3e312_test.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma zero_result n D z Q r top : result_at n D z Q r top 0=top.
Proof.
 revert D z Q r. induction n as [|n IH];intros D z Q r;[reflexivity|].
 cbn [result_at]. apply IH.
Qed.
Lemma zero_price n ka i mode Q V : prices_fit ka i n mode Q V 0.
Proof.
 revert i mode Q V. induction n as [|n IH];intros i mode Q V.
 - intro H. inversion H.
 - split;[intro H;inversion H|]. apply IH.
Qed.
Lemma price_dec n ka i mode Q V q :
 {prices_fit ka i n mode Q V q}+{~prices_fit ka i n mode Q V q}.
Proof.
 assert (C:forall j z a v k,{local_price ka j z a v k}+{~local_price ka j z a v k}).
 { intros j z a v [|k];[left;intro H;inversion H|].
   unfold local_price,fits_weight. match goal with
   | |- sumbool (_ -> (?x < ?y)%Z) _ => destruct (Z_lt_dec x y) as [B|B]
   end;[left;auto|right;intro H;exact (B (H (Nat.lt_0_succ _)))]. }
 revert i mode Q V q. induction n as [|n IH];intros i mode Q V q;[apply C|].
 destruct (C i mode Q V q) as [H|H];[|right;exact (fun T=>H (proj1 T))].
 destruct (IH (S i) (older mode) (upperTime mode Q) (pass_weight ka i mode Q V) (q/4))
   as [T|T];[left;exact (conj H T)|right;exact (fun U=>T (proj2 U))].
Defined.
