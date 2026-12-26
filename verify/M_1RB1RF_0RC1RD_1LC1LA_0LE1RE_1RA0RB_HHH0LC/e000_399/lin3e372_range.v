From L3 Require lin3e197_dash lin3e201_apply lin3e209_supply lin3e20_zone lin3e213_train lin3e216_room lin3e217_train lin3e218_return lin3e221_loop lin3e222_child lin3e222_guard lin3e223_place lin3e224_cross lin3e224_guard lin3e225_path lin3e225_short lin3e226_space lin3e226_train lin3e227_upper lin3e228_free lin3e229_facts lin3e230_cost lin3e230_fire lin3e230_tight lin3e232_short lin3e232_upper lin3e233_train lin3e359_end lin3e35_kap lin3e366_join lin3e366_train lin3e371_drain lin3e371_end lin3e38_fin lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e227_upper.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e221_loop lin3e229_facts lin3e224_cross lin3e371_drain lin3e371_end lin3e213_train lin3e225_short lin3e224_guard lin3e216_room lin3e366_join lin3e359_end lin3e38_fin lin3e35_kap lin3e20_zone lin3e209_supply lin3e233_train lin3e222_child lin3e222_guard lin3e366_train lin3e226_space lin3e226_train lin3e225_path lin3e218_return lin3e217_train lin3e201_apply lin3e197_dash lin3e230_tight lin3e230_cost lin3e230_fire lin3e232_short lin3e232_upper lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shortScale n e :=
 let ka:=level n in exitSize n<=e /\ e+3<=third ka.
Lemma regular_scale n : shortScale n (throughD (level n) (depthD (level n))).
Proof.
 pose proof (proj1 (proj2 (older_sizes n))) as D.
 pose proof (proj1 (proj2 (lin3e201_apply.sizes n))) as S0a.
 unfold lin3e197_dash.wide in S0a.
 unfold shortScale,exitSize,trainExit,childP,depth,third,throughD,endHeight,
   depthD,sizeD,z3,above,childWidth,spanD,next_size,end_size,tsize,qHigh,upperP,Pnx,PK,level. lia.
Qed.
Lemma irregular_scale n : shortScale n (exitSize n).
Proof.
 split;[lia|]. pose proof (lin3e225_short.far_scales n).
 unfold exitSize,trainExit,childP,third,qHigh,upperP,Pnx in *. lia.
Qed.
Local Open Scope Z_scope.
Lemma scale_sep n e : shortScale n e ->
 let ka:=level n in
 2*(16*p4 e+32*p4 (upperP ka))<p4 (third ka).
Proof.
 intros (B & J) ka.
 assert (R:(S (S (upperP ka))<=e)%nat) by (unfold exitSize,trainExit,qHigh in B;unfold ka;lia).
 pose proof (compare_p4 (S (S (S e))) (third ka) ltac:(fold ka in J;lia)) as L.
 pose proof (compare_p4 _ _ R) as M.
 rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (upperP ka)). lia.
Qed.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque upperP lin3e38_up.newLv bigSix thirdGap.
Lemma price_short n e y a r s :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 shortScale n e -> Z.of_nat y<=16*p4 e -> upperOK ka a -> UpPre ka r st -> fits ka r st ->
 tooShort ka (putL ka s (putL ka r st)).
Proof.
 intros ka st Scale Y (_ & _ & (_ & X) & _) H F.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (proj1 (high_last ka r st K H F)) as (_ & V & _).
 assert (B:4*a<=4^Z.of_nat (upperP ka)) by (pose proof (lvk2_K ka K) as H0;destruct H0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _);clear - X D;lia).
 pose proof (frozen_upper _ y _ _ K B V) as M. cbv zeta in M.
 pose proof (scale_sep _ _ Scale) as E. cbv zeta in E. fold ka in E.
 change (2*thirdGap (upperP ka) (frozen (upperP ka) y a (highLast ka r st))<p4 (third ka)).
 clear - M E Y. lia.
Qed.
