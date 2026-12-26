From L3 Require lin3e223_place lin3e224_cross lin3e229_hit lin3e255_tick lin3e257_gate lin3e274_return lin3e288_class lin3e288_reserve lin3e38_fin lin3e41_tow lin3e42_fast lin3e513_tight lin3e557_hit lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h16_e507_bill lin3h16_e507_seq lin3h17_e516_origin lin3h17_e557_band lin3h17_e557_hit lin3h17_e595_gate lin3x15_pay.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e288_reserve lin3e42_fast lin3e288_class lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_cross lin3e255_tick lin3e38_fin lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e274_return lin3e557_hit lin3e513_tight lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h16_e507_bill lin3h16_e507_seq lin3h17_e557_band lin3h17_e516_origin lin3h17_e557_hit lin3h17_e595_gate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation charge_window := (@lin3h16_e507_bill.charge_window LINE_).
Local Notation rise_mark := (@lin3h17_e516_origin.rise_mark LINE_).
Local Notation long_hit := (@lin3h17_e557_hit.long_hit LINE_).
Local Notation regular_payment := (@lin3h17_e595_gate.regular_payment LINE_).
Lemma regular_lands ka d :
 (7<=ka)%nat -> (lin3x15_pay.anyDate ka d)%nat -> gateRange ka d ->
 let x:=exitPay ka (2*d+3) (S (S d)) in
 let h:=lin3x15_pay.payWidth ka d in
 lands (root ka h h 3) x (fee ka d) /\ 4*hitValue (upperP ka) x (Z.of_N (fee ka d))<=p4 (qHigh ka).
Proof.
 intros K S0 T x h. pose proof (long_hit ka d x ltac:(lia) T) as E.
 pose proof T as (_ & B & _ & [C U] & [_ W]).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 pose proof (hit_band (upperP ka) _ _ x (proj1 (regA_PL ka 1 ltac:(lia))) B C
    ltac:(lia) ltac:(unfold x;lia)) as A.
 assert (I:4*hitValue (upperP ka) x (Z.of_N (fee ka d))<=p4 (qHigh ka)).
 { rewrite E. unfold realHit. apply tight_hit;[exact (proj1 (regA_PL ka 1 ltac:(lia)))| | |unfold x;lia].
   - pose proof (proj1 B) as X. replace (2*d+1)%nat with (S d+d)%nat in X by lia. rewrite rise_mark in X by lia. exact X.
   - replace (2*d+2)%nat with (S d+S d)%nat in C by lia. rewrite rise_mark in C by lia. exact C. }
 split;[|exact I].
 replace (2*d+1)%nat with (S d+d)%nat in A by lia.
 replace (2*d+2)%nat with (S d+S d)%nat in A by lia.
 assert (L0:(6<=ka)%nat) by lia. rewrite !rise_mark in A by exact L0.
 fold (realHit ka d x) in A. destruct (@lin3x15_pay.all_payment LINE_ ka d K) as (L & H).
 unfold lands. cbv zeta.
 change (dP (root ka h h 3)) with (upperP ka).
 rewrite E. split;[exact (proj1 A)|]. split;[exact (proj2 A)|].
 exact (eq_trans (charge_window ka d h h 3 x L0 L (proj1 A)) H).
Qed.
Lemma regular_gate ka d G :
 (7<=ka)%nat -> (lin3x15_pay.anyDate ka d)%nat -> gateRange ka d -> rich (upperP ka) G ->
 let y:=exitPay ka in let x:=y (2*d+3)%nat (S (S d)) in
 (4100<=fee ka d)%N /\
 exists h, enough (root ka h h 3) x (fee ka d)
   (save (upperP ka) G (y (2*d)%nat d) (y (2*d+1)%nat (S d))).
Proof.
 intros K W0 R F y x.
 pose proof (proj1 (regular_lands _ _ K W0 R)) as L. set (h:=lin3x15_pay.payWidth ka d) in *.
 destruct R as (A & [B _] & Y & [C _] & [X _]).
 assert (D:LvD (root ka h h 3)) by (apply root_ok;lia).
 pose proof (max_width _ D) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 pose proof (regA_PL ka 1 ltac:(lia)) as S0.
 split;[exact (cost_floor _ _ _ D B C)|].
 exists h. split;[exact L|]. split.
 - exact (rich_gap (upperP ka) G (y (2*d)%nat d) (y (2*d+1)%nat (S d)) S0 F A ltac:(unfold y;lia)).
 - exact (return_reserve (upperP ka) (M2K ka) x (fee ka d) S0 M X (proj1 (proj2 L))).
Qed.
End Line.
