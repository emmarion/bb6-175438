From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_level lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e309_factors lin3e310_depth lin3e307_dates lin3e312_root lin3e289_level lin3e313_column lin3e313_travel lin3e314_here lin3e314_clock lin3e314_price lin3e314_root lin3e314_miss lin3e314_split.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition SplitBlock depth :=
 forall n irr l Rt v x u y a j w A b m k top c t,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 let P:=block_prices ka A b m Q in
 5<=ka -> 2<=A -> t<=turns depth -> t<cycle_length m -> uniform (S m) D ->
 DatedInv n N l Rt ds A z Q top c ->
 ((forall i,i<=t -> P i) /\ 2*pairsAt A (Q+t)=2*pairsAt A Q+8*t /\
  exists dst, trip t c dst /\
    DatedInv n N l Rt ds A z (Q+t) (output ka v x u y a j w A b m (S k) Q top t) dst)
 \/
 exists q,q<t /\ (forall i,i<=q -> P i) /\ ~P (S q) /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 located (target h D z (Q+q) r) h ds ss Rt mid.
Local Opaque block_prices located DatedInv output reject_height currentR.
Theorem split_block depth : span_test (turns depth) -> SplitBlock depth.
Proof.
 intros Test n irr l Rt v x u y a j w A b m k top c t ka N d f p ds z Q D P K B L W G T.
 assert (Dec:forall i,{P i}+{~P i}).
 { intro i. exact (price_dec (S m) ka 0 (established A 1 b) Q (root_value ka A Q) i). }
 assert (Start:P 0).
 { exact (zero_price (S m) ka 0 (established A 1 b) Q (root_value ka A Q)). }
 destruct (Test P Dec 0 t (Nat.le_0_l _) L Start) as [H|[q [[_ M] [Good Bad]]]].
 - left. split;[intros i I0;exact (H i (conj (Nat.le_0_l _) I0))|].
   split;[unfold pairsAt;lia|].
   exact (paid_prefix n irr l Rt v x u y a j w A b m k top c t
     K B W G (H t (conj (Nat.le_0_l _) (le_n _))) T).
 - right. exists q. split;[exact M|]. split;[intros i I0;exact (Good i (conj (Nat.le_0_l _) I0))|].
   split;[exact Bad|]. split;[unfold pairsAt;lia|].
   exact (arithmetic_miss n irr l Rt v x u y a j w A b m k top c q
     K B ltac:(clear -M W;lia) G (Good q (conj (Nat.le_0_l _) (le_n _))) Bad T).
Qed.
Definition DepthInv depth :=
 SizedDepth depth /\ span_test (turns depth) /\ SplitBlock depth.
Theorem depth_successor depth :
 3<=depth -> DepthInv depth -> DepthInv (S depth).
Proof.
 intros K [Law [Test _]].
 assert (T:span_test (turns (S depth))) by (rewrite double_turns by exact K;exact (test_twice _ Test)).
 exact (conj (sized_successor depth K Law) (conj T (split_block _ T))).
Qed.
Theorem all_depths depth : 3<=depth -> DepthInv depth.
Proof.
 intro K. induction K.
 - exact (conj (all_sized 3 (le_n _)) (conj test_one (split_block 3 test_one))).
 - exact (depth_successor _ K IHK).
Qed.
