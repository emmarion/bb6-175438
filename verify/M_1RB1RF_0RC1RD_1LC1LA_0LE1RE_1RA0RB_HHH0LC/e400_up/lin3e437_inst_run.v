From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e223_place lin3e263_age lin3e27_geo lin3e283_age lin3e289_lower lin3e302_pure lin3e372_entry lin3e379_lift lin3e392_lift lin3e419_tune lin3e420_clock lin3e420_room lin3e432_six_run lin3e432_window lin3e434_base lin3e434_test lin3e435_six lin3e437_inst lin3e437_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e372_entry lin3e379_lift lin3e392_lift lin3e263_age lin3e419_tune lin3e420_clock lin3e420_room lin3e432_window lin3e434_base lin3e434_test lin3e289_lower lin3e435_six lin3e302_pure lin3e27_geo lin3e437_six.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque vL lamNext factor lam2 muL lin3e38_k2.kap2K lin3e39_inst.lamT lin3e39_inst.kapT upperP lin3e374_dates.remB lin3e313_peel.next_cash lin3e285_index.history lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e288_table.uniform lin3e41_tow.TowD lin3e435_exact.exact_prices lin3e283_test.canPay.
Local Open Scope Z_scope.
Local Transparent lin3e374_dates.remB.
Local Opaque lin3e374_dates.remB lin3e401_six.remSix lam2 lamNext muL lin3e38_k2.kap2K lin3e39_inst.lamT lin3e39_inst.kapT factor upperP.
From L3 Require Import lin3e437_inst.
Theorem actual_second :
 (lamNext lam2*lam2^418)*weight6=
 factor (upperP 6) lam2*muL lam2^417*input_weight 6 6708 1675.
Proof.
 destruct lin3e432_six_run.blank_date_5124 as (_ & _ & _ & l & R & v & u & src & _ & _ & _ & Run & Start).
 assert (C:synced 3 fourMode 592 200) by (vm_compute;repeat split;try lia;try discriminate).
 pose proof (prefix_product 2 false l _ 0 24 fourMode 592 _ src 2 200 c0 ltac:(lia)
   (four_ready 6 0 ltac:(lia)) (four_uniform 6 0 ltac:(lia) (proj2 initial_tests_six)
   front_lifts_six lifts_at_six) (proj1 clocks592) C six_prices ltac:(lia)
   (proj2 (window_5124 205) ltac:(lia)) eq_refl eq_refl eq_refl Run Start) as X.
 cbv zeta in X. change (countAt (source fourMode) (592+200)) with 418%nat in X.
 change (level 2) with 6%nat in X. change (592+200)%nat with 792%nat in X.
 rewrite input792 in X. unfold weight6,secondR. exact X.
Qed.
