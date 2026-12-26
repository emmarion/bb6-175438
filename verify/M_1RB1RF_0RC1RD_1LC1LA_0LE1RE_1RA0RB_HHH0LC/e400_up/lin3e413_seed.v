From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e230_cost lin3e42_fast lin3e41_tow lin3e20_zone lin3e257_div lin3e261_birth.
Import ListNotations.
From L3 Require Import lin3e297_threshold lin3e257_gate lin3e257_forget lin3e288_class lin3e258_forecast lin3e273_local lin3e297_interval lin3e299_loose lin3e391_range lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma forecast_room d r v :
 let P:=dP d in
 RegA P -> phaseR v=3%nat -> payable d r v ->
 gap_at P v-8*p4 (S (Pnx P))<=forecast d r v.
Proof.
 intros P R F Pay.
 destruct v as [[[j G] [g|]] [gf|]];try discriminate.
 destruct Pay as (_ & (A & B & _) & _).
 pose proof (bill_interval P (outR d r j) g R A B) as [L U].
 change (thirdGap P gf-8*p4 (S (Pnx P))<=
    thirdGap P gf-bill P (outR d r j) g/15). lia.
Qed.
Lemma seed_upper e u :
 let P:=dP e in
 RegA P -> LvD e -> 2048*p4 (P+P)<=u -> seedRoom e u.
Proof.
 intros P R D U.
 pose proof (cost_merge P (dM e) R (max_width e D)) as A.
 pose proof (proj1 (costs_positive P (proj1 R))).
 rewrite <-p4plus in A.
 pose proof (toll_room P (proj1 R)) as T.
 pose proof (compare_p4 (S P) (P+P) ltac:(pose proof (proj1 (proj1 R));lia)).
 pose proof (four_pos (P+P)). unfold seedRoom. fold P. lia.
Qed.
Theorem wide_seed d e r v h :
 let P:=dP d in let Q:=dP e in
 RegA P -> RegA Q -> LvD e -> Pnx P=Q ->
 (Q+Q+7<=h)%nat -> p4 (S h)<=2*gap_at P v ->
 phaseR v=3%nat -> payable d r v ->
 seedRoom e (forecast d r v).
Proof.
 intros P Q R S0a D E B Gap Full Pay.
 pose proof (forecast_room d r v R Full Pay) as F. cbv zeta in F. fold P in F. rewrite E in F.
 pose proof (compare_p4 (Q+Q+7) h B) as A. rewrite p4plus in A.
 change (p4 7) with 16384 in A. rewrite fourS in Gap.
 pose proof (compare_p4 (S Q) (Q+Q) ltac:(pose proof (proj1 (proj1 S0a));lia)).
 pose proof (four_pos (Q+Q)).
 apply (seed_upper e _ S0a D). fold Q. lia.
Qed.
