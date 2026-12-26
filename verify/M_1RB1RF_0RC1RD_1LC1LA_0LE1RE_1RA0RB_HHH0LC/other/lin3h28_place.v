From L3 Require lin3e41_cyc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e227_upper lin3e230_cost lin3e38_sz lin3e42_fast lin3e20_zone lin3e213_train lin3e214_end lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e257_gate lin3e93_sweep lin3e503_direct lin3e274_fee lin3e274_gap lin3e525_tick lin3e537_cross lin3e299_loose.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma loose_row P v :
 lin3e299_loose.loose P v=lin3e34_tr.lvOf P ([],sixGap P,Some (Z.to_N (v-tollL P)),None).
Proof. reflexivity. Qed.
Lemma birth_top d r rs g gf :
 let u:=lastPaid (dP d) r rs in
 budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,Some gf) ->
 merge_test (dP d) (dD0 d) u -> lin3e257_gate.enough d u g gf ->
 tollL (Pnx (dP d))<=further (dP d) u g gf ->
 0<=further (dP d) u g gf ->
 Rise (dP d) r [lin3e34_tr.lvOf (dP d) (rs,sixGap (dP d),Some g,Some gf)]
  [lin3e34_tr.lvOf (dP d) (afterCarry (dP d) r rs g);lin3e299_loose.loose (Pnx (dP d)) (further (dP d) u g gf)].
Proof.
 intros u B R M E T Z0.
 refine (RiseCarry d r rs g gf [] _ B R M E _).
 apply RiseTop;[unfold Pnx;lia|exact Z0|fold u;lia].
Qed.
Lemma ready_long w g :
 (4100<=g)%N -> lin3e34_tr.MRof (dP w) (dM w)+4<=Z.of_N g ->
 readyGap w ([],sixGap (dP w),Some g,None).
Proof. intros A B. unfold readyGap,lin3e34_tr.GI. repeat split;[exact A|exact B]. Qed.
Lemma loose_merge w x v :
 let g:=Z.to_N (v-tollL (dP w)) in
 loneAdmission w x -> (4100<=g)%N -> lin3e34_tr.MRof (dP w) (dM w)+4<=Z.of_N g ->
 Rise (dP w) x [lin3e299_loose.loose (dP w) v] [lin3e34_tr.lvOf (dP w) (lin3e41_cyc.mgS (dP w) x [] g)].
Proof.
 intros g (B & M) A L. rewrite loose_row.
 exact (RiseMerge w x [] g [] B (ready_long w g A L) M).
Qed.
Lemma long_ready P M t b :
 RegA P -> 4*M<=4^Z.of_nat P -> (P+P+7<=t)%nat -> p4 t<=3*b ->
 lin3e34_tr.MRof P M+4<=b /\ 4100<=b.
Proof.
 intros D H L B.
 pose proof (cost_merge _ _ D H) as Mg.
 assert (K:0<=KR P+tollL P).
 { unfold tollL. rewrite (KR_R P (proj1 D)),(UK_R P (proj1 D)).
   pose proof (L_A P (proj1 D)). pose proof (n_A P (proj1 D)).
   pose proof (A_big P (proj1 D)). lia. }
 pose proof (compare_p4 _ _ L) as C. rewrite !p4plus in C. change (p4 7) with 16384 in C.
 pose proof (four_pos P). assert (1<=p4 P*p4 P) by nia. lia.
Qed.
Lemma row_exit_gap P t x b :
 RegA P -> 0<=x -> 4*x<=4^Z.of_nat P ->
 (P+P+7<=t /\ t+3<=Pnx P)%nat ->
 p4 t<=3*Z.of_nat b -> Z.of_nat b<=96*p4 t ->
 0<thirdGap P (savedGap P x b) /\ 2*thirdGap P (savedGap P x b)<p4 (S (Pnx P)).
Proof.
 intros R X0 X [L U] B A.
 pose proof (saved_margin P t b x R X L B).
 pose proof (four_pos t).
 pose proof (lin3e274_fee.exact_gap _ x b R ltac:(lia)).
 pose proof (overhead_pos _ _ R X0).
 pose proof (compare_p4 _ _ U) as D. rewrite p4plus in D. change (p4 3) with 64 in D.
 rewrite fourS. lia.
Qed.
