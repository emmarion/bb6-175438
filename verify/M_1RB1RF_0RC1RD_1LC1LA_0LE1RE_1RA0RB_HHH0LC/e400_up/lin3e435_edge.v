From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e228_loop lin3e255_run lin3e283_test lin3e287_level lin3e287_test lin3e288_table lin3e289_lower lin3e374_dates lin3e390_depth lin3e390_guard lin3e390_paid lin3e390_span lin3e41_tow lin3e435_exact lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e228_loop lin3e255_run lin3e283_test lin3e287_test lin3e288_table lin3e289_lower lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e287_level lin3e390_span lin3e390_paid lin3e390_depth lin3e435_exact lin3e390_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA lin3e285_index.history lin3e285_index.payable_at lin3e290_sizes.sized cost_at result_at uniform TowD exact_prices canPay.
Theorem first_unpaid h n irr l R v x u y a b w A z Q top c j q src :
 let ka:=level n in let D:=table_at ka v x u y a b w in
 let ds:=descriptors h D in let out:=outputB h D ka irr z A Q top q in
 2<=A -> TowD ds -> uniform h D -> synced h z Q q -> synced h z Q (S q) ->
 exact_prices ka irr A Q h z q -> ~exact_prices ka irr A Q h z (S q) ->
 2<=j -> window ka (indexB irr A Q) (waitB irr A Q) (q+j) ->
 src -[tm]->+ c -> DatedBoth n irr l R ds A z Q top c ->
 ~canPay ds (D (S h)) z (Q+q) (remB ka irr A (Q+q)) out /\
 exists dst,src -[tm]->+ dst /\ DatedBoth n irr l R ds A z (Q+q) out dst.
Proof.
 intros ka D ds out B T G Cl Next Good Bad L W Path Start.
 pose proof (window_shrink _ _ _ _ (q-1+j) W ltac:(lia) ltac:(lia)) as Small.
 destruct (charge_equiv h n irr l R v x u y a b w A z Q top c j q B T G Cl Small Start)
   as [I O].
 destruct (charge_equiv h n irr l R v x u y a b w A z Q top c j (S q) B T G Next
    ltac:(replace (S q-1+j) with (q+j) by lia;exact W) Start) as [J _].
 pose proof (proj2 I Good) as Pay. fold ka D ds out in O. rewrite <-(O Good).
 split.
 - exact (last_refused _ _ _ _ _ _ _ Pay (fun H=>Bad (proj1 J H))).
 - exact (paid_span n irr l R (ka+5) (ka+6) v (row_tail h D) (D (S h)) A z Q top c j q src
   B T L Small (span_room n irr A Q _ q W ltac:(lia))
   (fun i=>no_birth h D (D (S h)) z Q q i Cl) Pay Path Start).
Qed.
