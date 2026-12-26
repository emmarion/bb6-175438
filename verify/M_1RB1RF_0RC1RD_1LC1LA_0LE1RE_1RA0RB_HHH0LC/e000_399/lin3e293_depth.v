From BusyCoq Require Helper TM.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_live lin3e255_depth lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e273_turn lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e279_rows lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e255_run lin3e257_measured lin3e273_depth lin3e221_loop lin3e264_forecast lin3m2_ahalf lin3e263_live lin3e281_clear lin3e292_room lin3e293_unwind lin3e293_turn lin3e290_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition DirectBlock q :=
 forall n irr l Rt w0 x u y a j w A b Q top c look i span,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=predict i ka d f p A b Q top in
 i<q -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> fees i ka d f p A b Q top ->
 stop_turn ka d f p A b (Q+i) z ->
 compactInv n N l Rt d f p A b Q top c ->
 separation (child_size (layout d f p b (Q+i))) span ->
 WOv (S (S span)) *> 0inf=den Rt 0inf ->
 let ds:=layout d f p b (Q+i) in
 let r:=currentR ka A (Q+i) in
 let answer:=receipt ds (buildAt ds (established A 1 b) (Q+i) r z) r span in
 exists R dst, rebuilt_tail ds span answer R /\ c -[tm]->+ dst /\
   LiveInv n N l R ds A 1 b (Q+i+1) (empty_top z (snd answer)) dst.
Local Opaque compactInv predict stopped_turn fees stop_turn cntA separation LiveInv.
Lemma direct_one : DirectBlock 1.
Proof.
 intros n irr l Rt w0 x u y a j w A b Q top c look i span ka N d f p z
    I0 B L W V J F T H R E.
 subst z. replace i with 0 in * by lia. rewrite Nat.add_0_r in J,T,R |- *.
 assert (Bound:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 destruct (level_stop n irr l Rt w0 x u y a j w A b Q top c Bound T H)
   as (odd & Run & Stop).
 destruct (direct_turn n irr l Rt w0 x u y a j w A b Q top span odd c look
   B R E V J T H Stop) as (right & dst & Z0 & Walk & End).
 exists right,dst. split;[exact Z0|].
 exact (conj (progress_trans _ _ _ _ Run Walk) End).
Qed.
Theorem direct_compose h q :
 Block h -> DirectBlock h -> DirectBlock q -> DirectBlock (h+q).
Proof.
 intros H F G n irr l Rt v x u y a j w A b Q top c look i span ka N d f p z L B C D W J M S0 T R E.
 destruct (Nat.lt_ge_cases i h) as [Small|Large].
 - exact (F n irr l Rt v x u y a j w A b Q top c look i span Small B C D W J M S0 T R E).
 - subst z. set (t:=i-h). replace i with (h+t) in W,J,M,S0,R |- * by (unfold t;lia).
   rewrite predict_add,Nat.add_assoc in S0 |- *. rewrite Nat.add_assoc in J,R.
   destruct (split_fees h t ka d f p A b Q top M) as [M1 M2].
   assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
     by (eapply window_shrink;[exact W|lia|lia]).
   assert (J1:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
   destruct (H n irr l Rt v x u y a j w A b Q top c look B C D W1 J1 M1 T)
      as (mid & Run & I0).
   assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (t+look)).
   { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
     replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
     apply window_tail;[rewrite Nat.add_assoc;exact W|lia]. }
   destruct (G n irr l Rt v x u y a j w A b (Q+h) _ mid look t span ltac:(unfold t;lia)
      B ltac:(lia) D W2 J M2 S0 I0 R E) as (right & dst & Z0 & Short & End).
   exists right,dst. split;[exact Z0|]. exact (conj (progress_trans _ _ _ _ Run Short) End).
Qed.
Definition DirectDepthInv depth := WindowDepthInv depth /\ DirectBlock (turns depth).
Theorem direct_successor depth :
 3<=depth -> DirectDepthInv depth -> DirectDepthInv (S depth).
Proof.
 intros D [H R]. split;[exact (window_successor depth D H)|].
 destruct H as [[_ [_ [[B _] _]]] _].
 rewrite double_turns by exact D. exact (direct_compose _ _ B R R).
Qed.
Theorem direct_induction depth : 3<=depth -> DirectDepthInv depth.
Proof.
 intro D. induction D.
 - exact (conj (window_depths 3 (le_n _)) direct_one).
 - apply direct_successor;assumption.
Qed.
