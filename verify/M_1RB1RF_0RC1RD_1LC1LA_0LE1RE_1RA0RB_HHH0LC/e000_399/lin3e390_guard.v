From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e137_cnt lin3e221_loop lin3e228_loop lin3e259_block lin3e283_test lin3e288_table lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e287_level lin3e288_profile lin3e305_chunks lin3e221_next lin3e224_margin lin3e83_law lin3e229_window lin3e245_window lin3e389_date.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition highTable ka := table_at ka 3 (ka+7) (ka+8) 3 0 0 0.
Lemma high_uniform ka : 3<=ka -> lifts ka 3 -> lifts3 ka 3 ->
 uniform 2 (highTable ka).
Proof.
 intros K L M i H. pose proof (standard_uniform ka 3 3 3 2 K L M
   ltac:(intros;lia) i H) as G.
 destruct i as [|[|i]];[exact G|exact G|lia].
Qed.
Lemma span_room n irr A Q j q :
 window (level n) (indexB irr A Q) (waitB irr A Q) j ->
 q<=j -> 2*pairsB irr A (Q+q)<=cntA (S n) irr.
Proof.
 intros [_ [_ W]] L. pose proof (count_gap n irr) as B. cbv zeta in B.
 unfold margin,smallIndex,lin3e83_law.pK,indexB,indexAt,pairsB,pairsAt in *. lia.
Qed.
Lemma call111 d f g e :
 appendRow [d;f;g] e highMode (64+47)<>[].
Proof. discriminate. Qed.
