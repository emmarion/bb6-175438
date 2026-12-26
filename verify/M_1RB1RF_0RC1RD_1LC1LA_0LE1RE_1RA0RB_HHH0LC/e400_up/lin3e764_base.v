From L3 Require lin3e221_loop lin3e565_tail lin3e584_plan lin3e584_row lin3e617_path lin3e636_base lin3e642_pay lin3e650_root lin3e651_due lin3e653_find lin3e653_site lin3e653_start lin3e654_frame lin3e763_chain lin3e764_clock lin3e764_keep.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e584_row lin3e584_plan lin3e636_base lin3e642_pay lin3e565_tail lin3e650_root lin3e651_due lin3e653_find lin3e653_start lin3e763_chain lin3e654_frame.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e764_keep lin3e653_site lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount horizonX horizonY limitAt lin3e550_first.firstPrice lin3e570_row.rowFund lin3e644_row.rowFacts lin3e583_block.routePaid lin3e38_lvl.PL lin3e39_inst.lamT lin3e632_row.exactRow lin3e647_price.priceStop.
Lemma fourth_date k z : dateZ z (fourthSite k)=date (fourthSite k).
Proof.
 unfold dateZ,date,stampZ,stamp. f_equal. f_equal.
 unfold fourthSite,lowerSite,update.
 repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity.
Qed.
Definition carried n z i a m s :=
 let k:=level n in let D:=windowRows k i in let d:=profile k (S i) in let r:=amount k (S i) in
 visits_left a<=m /\ clockAt D m<=horizonX k /\ due D m /\
 trackedZ z n s (length D) (visitDate D) d r m (callerState n D d r).
Lemma base_carry n z a :
 let k:=level n in k=a+7 ->
 carried n z 0 a (thirdLength (fourthAge k)) (fourthSite k).
Proof.
 intros k E. assert (K:7<=k) by lia.
 destruct (pin_frame n a E) as (L & U & C & B).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength (horizonY k))) as V.
 fold k in L. assert (M:9<=fourthAge k).
 { pose proof (left_enough a). unfold thirdLength in L.
   pose proof (Nat.Div0.mul_div_le (fourthAge k-9) 4). lia. }
 destruct (frame_due k a _ _ _ E (computed_second k K) (computed_third k K) M V) as [X T].
 split;[exact L|]. split;[exact X|]. split;[exact T|]. split;[exact C|].
 intros R w c H P. destruct (B R w c H P) as (dst & Path & Pin).
 exists dst. split;[exact Path|].
 unfold pinnedZ. fold k. rewrite fourth_date. exact Pin.
Qed.
