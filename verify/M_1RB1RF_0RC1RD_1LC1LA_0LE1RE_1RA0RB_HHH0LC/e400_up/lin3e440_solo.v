From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_tick lin3e257_measured lin3e287_level lin3e288_table lin3e289_lower lin3e374_dates lin3e390_depth lin3e390_paid lin3e390_span lin3e41_tow lin3e435_exact lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_tick lin3e257_measured lin3e288_table lin3e289_lower lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e287_level lin3e390_span lin3e390_paid lin3e390_depth lin3e435_exact.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled TInv lin3e227_relay.balanceAt cntA lin3e285_index.history lin3e285_index.payable_at lin3e290_sizes.sized cost_at result_at TowD exact_prices lin3e283_test.canPay.
Theorem paid_single n irr l R v A z Q top c j q src :
 let ka:=level n in let D:=table_at ka v 0 0 0 0 0 0 in
 2<=A -> synced 0 z Q q -> exact_prices ka irr A Q 0 z q ->
 2<=j -> window ka (indexB irr A Q) (waitB irr A Q) (q-1+j) ->
 2*pairsB irr A (Q+q)<=cntA (S n) irr ->
 src -[tm]->+ c -> DatedBoth n irr l R [lowD ka v] A z Q top c ->
 exists dst,src -[tm]->+ dst /\
 DatedBoth n irr l R [lowD ka v] A z (Q+q) (outputB 0 D ka irr z A Q top q) dst.
Proof.
 intros ka D B Cl Good L W Count Path Start.
 assert (T:TowD [lowD ka v]).
 { exact (conj (root_ok ka (ka+5) (ka+6) v ltac:(unfold ka,level;lia)) (conj I I)). }
 assert (G:uniform 0 D) by (intros i U;lia).
 destruct (charge_equiv 0 n irr l R v 0 0 0 0 0 0 A z Q top c j q B T G Cl W Start)
    as [I O]. fold ka D in O. rewrite <-(O Good).
 exact (paid_span n irr l R (ka+5) (ka+6) v [] (D 1) A z Q top c j q src
    B T L W Count (fun i=>no_birth 0 D (D 1) z Q q i Cl) (proj2 I Good) Path Start).
Qed.
