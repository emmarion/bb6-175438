From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e258_scale lin3e259_block lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e283_test lin3e284_period lin3e284_shelf lin3e287_level lin3e288_class lin3e288_lifts lin3e288_table lin3e289_level lin3e307_dates lin3e312_cycle lin3e312_root lin3e313_peel lin3e313_travel lin3e314_price lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e258_scale lin3e259_block lin3e221_loop lin3e283_scheme lin3e283_test lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_lifts lin3e288_class lin3e287_level lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e307_dates lin3e312_root lin3e289_level lin3e312_cycle lin3e313_peel lin3e313_travel lin3e314_price.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque canPay due_here lin3e273_local.payable.
Lemma must_fit d f ds e z Q r top st t :
 let rows:=d::f::ds in
 TowD rows -> fixedClass d -> TInv rows (st::t) -> Firstd d r (rsOf st) ->
 scheduled rows (st::t) z Q top -> regular d -> lin3e288_lifts.gates d ->
 canPay rows e z Q r top -> due_here d z Q r.
Proof.
 intros rows L K T R X W G Pay. destruct t as [|hi t];[destruct X as [_ X];contradiction|].
 exact (proj1 (proj1 (peel_payment d f ds e st hi t z Q r top L K T R X W G) Pay)).
Qed.
Theorem root_payment n N l Rt v f ds e A z Q top c :
 let ka:=level n in let d:=lowD ka v in let rows:=d::f::ds in
 TowD rows -> regular d -> lin3e288_lifts.gates d ->
 DatedInv n N l Rt rows A z Q top c ->
 canPay rows e z Q (currentR ka A Q) top ->
 due_here d z Q (currentR ka A Q).
Proof.
 intros ka d rows L W G [X T].
 fold ka in X,T. set (ss:=rows_at rows z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 exact (must_fit d f ds e z Q _ top st t L (hres2_K ka ltac:(unfold ka,level;lia))
   (proj1 T) (proj2 (proj1 (proj2 T))) X W G).
Qed.
Lemma paid_prefix n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 5<=ka -> 2<=A -> q<cycle_length m ->
 uniform (S m) (table_at ka v x u y a j w) ->
 block_prices ka A b m Q q ->
 DatedInv n N l Rt ds A z Q top c ->
 exists dst, trip q c dst /\ DatedInv n N l Rt ds A z (Q+q) out dst.
Proof.
 intros ka N d f p ds z Q out K B U G Good T.
 destruct q as [|q].
 - exists c. split;[left;auto|]. unfold out,output. rewrite zero_result,Nat.add_0_r. exact T.
 - destruct (cycle_prefix n irr l Rt v x u y a j w A b m k top c (S q)
     K B (conj (Nat.lt_0_succ _) U) G Good T) as [_ [dst [Path End]]].
   exists dst. split;[right;exact Path|exact End].
Qed.
