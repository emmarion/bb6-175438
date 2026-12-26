From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e42_fast lin3e221_loop lin3e251_deposit lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e258_forecast lin3e283_scheme lin3e388_link lin3e389_date lin3e390_guard lin3e394_scale lin3e401_scale lin3e409_rows lin3e392_tune lin3e257_gate lin3e257_forget lin3e20_zone lin3e391_column lin3e412_wide lin3e413_seed lin3e261_pay lin3e261_birth lin3e261_last lin3e267_class lin3e391_margin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reserve_after n p :
 let ka:=level n in let Q:=Pnx (front4 ka) in
 branch n=false -> far_scale (acrossSize n) p ->
 Q+Q+7<=height (threeD ka 3) (returnSize n) p.
Proof.
 intros ka Q H (A & B & C).
 change (Q+Q+7<=S (p+S (acrossSize n))).
 pose proof (proj1 (return_spacing n H)) as L. fold ka in L.
 rewrite (across_size n H) in B |- *.
 change (outgoing n) with (S Q) in B |- *. unfold Q,Pnx in *. lia.
Qed.
Lemma scheduled_markers d f g ss top :
 scheduled [d;f;g] ss highMode 175 top ->
 phaseR top=3 /\ markers top=4.
Proof.
 intro H. destruct ss as [|s [|t [|u tail]]];cbn [scheduled] in H;try tauto.
 destruct H as (_ & _ & (_ & Phase & Count) & _ & <-). exact (conj Phase Count).
Qed.
Definition joins_next d e x v :=
 joins d e [outR d x (markers v-1)] (Z.to_N (payment d x v)-2)%N=true.
Lemma seed_test ka w e Q r v :
 let D:=highTable ka in let d:=tuned ka w in let f:=D 3 in
 let x:=column_input 2 D highMode Q r in
 3<=ka -> Pnx (front4 ka)+Pnx (front4 ka)+7<=e ->
 phaseR v=3 -> markers v=4 ->
 wide_request ka w D Q r e v ->
 seedRoom f (forecast d x v) /\ (birthOK d f x v <-> joins_next d f x v).
Proof.
 intros D d f x K B Phase Count (_ & Pay & Gap & _).
 pose proof (wide_seed d f x v e (regA_PL ka 3 K) (regA_PL ka 4 K)
   (fifth_ok ka (ka+11) (ka+12) 3 K) eq_refl B Gap Phase Pay) as Seed.
 split;[exact Seed|]. unfold birthOK,joins_next. rewrite Count. split;[tauto|intro J;split;[lia|exact (conj Seed J)]].
Qed.
