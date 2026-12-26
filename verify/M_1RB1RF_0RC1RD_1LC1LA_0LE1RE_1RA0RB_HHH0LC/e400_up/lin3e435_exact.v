From L3 Require lin3e221_loop lin3e228_loop lin3e27_geo lin3e283_scheme lin3e283_test lin3e285_index lin3e287_level lin3e288_table lin3e289_cost lin3e289_lower lin3e290_sizes lin3e303_exact lin3e312_block lin3e374_dates lin3e38_k2 lin3e38_up lin3e390_depth lin3e390_span lin3e390_weights lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow lin3e221_loop lin3e228_loop lin3e283_scheme lin3e283_test lin3e285_index lin3e288_table lin3e289_lower lin3e289_cost lin3e290_sizes lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e287_level lin3e303_exact lin3e312_block lin3e390_span lin3e390_weights lin3e390_depth lin3e27_geo lin3e38_k2.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exact_prices ka irr A Q h z q :=
 dated_prices ka 0 h z Q (vL lam2 (kap2K ka) (remB ka irr A Q)) q.
Lemma last_refused q ds e z Q F top :
 payable_at q ds e z Q F top -> ~payable_at (S q) ds e z Q F top ->
 ~canPay ds e z (Q+q) (F q) (history q ds e z Q F top).
Proof.
 intros P N C. apply N. intros i B.
 destruct (lt_dec i q);[apply P;assumption|replace i with q by lia;exact C].
Qed.
Local Opaque rows_at scheduled TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA history payable_at sized cost_at result_at uniform TowD.
Theorem charge_equiv h n irr l R v x u y a b w A z Q top c j q :
 let ka:=level n in let D:=table_at ka v x u y a b w in
 let ds:=descriptors h D in let r:=remB ka irr A Q in let f:=feedB ka irr A Q in
 2<=A -> TowD ds -> uniform h D -> synced h z Q q ->
 window ka (indexB irr A Q) (waitB irr A Q) (q-1+j) ->
 DatedBoth n irr l R ds A z Q top c ->
 (payable_at q ds (D (S h)) z Q f top <-> exact_prices ka irr A Q h z q) /\
 (exact_prices ka irr A Q h z q ->
   history q ds (D (S h)) z Q f top=outputB h D ka irr z A Q top q).
Proof.
 intros ka D ds r f B T G S0 W [X U].
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (origin_feed ka irr A Q q v j K B W) as F.
 fold ka r in X,U. set (ss:=rows_at ds z Q r top) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 assert (Head:Firstd (D 0) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
 pose proof (hres2_K ka K) as Class.
 pose proof (prefix_cost h D z Q r f top s t q T Class (proj1 U) Head X S0 G F) as [P H].
 pose proof (sizes_exact h D z Q r top s t q T Class (proj1 U) Head X S0 G) as I.
 pose proof (dated_equiv h D z Q r s t top ka 0 q T Class (proj1 U) Head X
       (sync_zero h z Q q S0) (numeric_table ka v x u y a b w)) as J.
 split;[exact (iff_trans P (iff_trans I J))|].
 intro Good. exact (H (proj2 I (proj2 J Good))).
Qed.
