From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e223_place lin3e228_loop lin3e255_run lin3e257_measured lin3e259_index lin3e263_age lin3e27_geo lin3e283_age lin3e287_test lin3e288_table lin3e289_lower lin3e302_pure lin3e313_peel lin3e374_dates lin3e38_k2 lin3e390_depth lin3e390_guard lin3e390_paid lin3e390_span lin3e39_inst lin3e419_tune lin3e41_tow lin3e434_base lin3e435_exact lin3e437_six lin3e437_weight lin3r_rules.
From L3 Require Import lin3e288_table.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e39_inst lin3e41_tow lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e287_test lin3e255_run lin3e228_loop lin3e257_measured lin3e259_index lin3e263_age lin3e419_tune lin3e390_span lin3e374_dates lin3e390_depth lin3e435_exact lin3e434_base lin3e289_lower lin3e313_peel lin3e302_pure lin3e390_paid lin3e390_guard lin3e27_geo lin3e38_k2 lin3e437_weight lin3e437_six.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque vL lamNext factor lam2 muL kap2K lamT kapT upperP remB next_cash lin3e285_index.history lin3e283_scheme.scheduled lin3e283_scheme.rows_at TInv lin3e227_relay.balanceAt uniform TowD exact_prices lin3e283_test.canPay.
Theorem prefix_product n irr l R w A z Q top c j q src :
 let ka:=level n in let D:=payTable ka w in let ds:=descriptors 3 D in
 let r:=remB ka irr A (Q+(q+3)) in let t:=countAt (source z) (Q+q) in
 2<=A -> TowD ds -> uniform 3 D -> synced 3 z Q (q+3) ->
 synced 3 z Q q -> exact_prices ka irr A Q 3 z (q+3) ->
 2<=j -> window ka (indexB irr A Q) (waitB irr A Q) (q+3+j) ->
 clockAt (Q+q)=0 -> clockAt (Q+(q+3))=3 ->
 countAt (source z) (Q+(q+3))=t+2 ->
 src -[tm]->+ c -> DatedBoth n irr l R ds A z Q top c ->
 ((lamNext lam2*lam2^Z.of_nat t)*vL (lamT 1) (kapT ka 1)
 (next_cash (lowD ka 3) z (Q+(q+3)) r)=
 factor (upperP ka) lam2*muL lam2^Z.of_nat (t-1)*vL lam2 (kap2K ka) (remB ka irr A (Q+q)))%Z.
Proof.
 intros ka D ds r t B T G Cl C Good L W X Y Z0 Path Start.
 pose proof (window_shrink _ _ _ _ (q+3-1+j) W ltac:(lia) ltac:(lia)) as Small.
 pose proof (window_shrink _ _ _ _ (q-1+j) W ltac:(lia) ltac:(lia)) as S.
 pose proof (proj2 (proj1 (charge_equiv 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   A z Q top c j (q+3) B T G Cl Small Start)) Good) as Pay.
 destruct (paid_span n irr l R (ka+5) (ka+6) 3 (row_tail 3 D) (D 4) A z Q top c j q src
   B T L S (span_room n irr A Q _ q W ltac:(lia))
   (fun i=>no_birth 3 D (D 4) z Q q i C) (fun i H=>Pay i ltac:(lia)) Path Start) as [dst [_ End]].
 pose proof (same_column ka irr A z Q q 3 j ltac:(unfold ka,level;lia) B W X Y Z0) as F.
 unfold feedB in F. unfold r. rewrite F.
 pose proof (input_product n irr l R 3 (D 1) [D 2;D 3] A z (Q+q) _ dst T End X) as E. cbv zeta in E. exact E.
Qed.
Local Open Scope Z_scope.
Definition weight6 := vL (lamT 1) (kapT 6 1) (secondR 2).
Local Transparent remB.
Lemma input792 :
 vL lam2 (kap2K 6) (remB 6 false 24 792) = input_weight 6 6708 1675.
Proof. unfold input_weight,remB. reflexivity. Qed.
Local Opaque remB lam2 lamNext muL kap2K lamT kapT factor upperP.
