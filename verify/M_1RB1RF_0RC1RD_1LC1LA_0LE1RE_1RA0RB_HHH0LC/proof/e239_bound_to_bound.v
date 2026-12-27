(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From L3 Require Import d31_to_e16_pi e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e39_to_w08_pow m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e239_space.
Import lin3e34_tr lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_tight lin3e236_fresh lin3e236_turns lin3e236_deposit
 lin3e236_back lin3e38_sz lin3e232_upper lin3e42_fast lin3e230_cost lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi lin3e38_up.newLv lin3e224_cross.bigSix
 lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Lemma issued_upper ka i t rs y a h :
 (3<=ka)%nat -> ready4 ka i t rs y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h ->
 Z.of_nat h<=Z.of_nat y+32*p4 (upperP ka).
Proof.
 intros K ((A & B) & (C & D) & _) (g & gf & rho & m & s & inc & E & ((R & _) & _) & _ & V).
 destruct (proj1 (high_last _ _ _ K A B)) as (_ & _ & X).
 destruct (proj1 (high_last _ _ _ K C D)) as (_ & Y & _).
 pose proof (frozen_upper ka y _ _ K X Y) as U.
 assert (L:RegSz (front3 ka)) by exact (proj1 (regA_PL ka 2 K)).
 pose proof (proj1 (expense_limit _ _ L R)) as P.
 apply (f_equal (fun st:lst => snd st)) in E.
 change (Some (frozen (upperP ka) y
  (highLast ka (balanceAt ka i t) (freshL rs y))
  (highLast ka (balanceAt ka (nextEight i) (twoExtra t)) (lin3e228_free.advance ka i t (freshL rs y))))=Some gf) in E.
 injection E as J. cbv zeta in U. eapply Z.le_trans;[|exact U]. rewrite V.
 transitivity (thirdGap (upperP ka) gf);[unfold upperCost;lia|rewrite <- J; apply Z.le_refl].
Qed.
End lin3e239_space.

Module lin3e239_bound.
Import lin3e223_place lin3e236_turns lin3e236_back lin3e239_space lin3e239_band lin3e238_cross lin3e234_scale lin3e93_sweep String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU
 lin3e230_fire.third even3 lin3e236_deposit.depositSize issued triple stored3 lin3e236_push.after3 lin3e236_fresh.freshL ready4 lin3e228_two.twoTurns
 lin3e229_facts.fits lin3e229_facts.highLast lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 even4.
Lemma space64 rs a b h : (Z.of_N a<=4*p4 (even3 1))%Z ->
 ready4 5 49 10 rs (N.to_nat a) ->
 issued 5 73 16 (triple 5 49 10 rs (N.to_nat a)) b h ->
 (2*Z.of_nat h<=p4 (even4 5))%Z.
Proof.
 intros H A B.
 pose proof (issued_upper 5 49 10 rs _ b h ltac:(clear;lia) A B) as G.
 apply (fourth_space 1). change (Z.of_nat h<=4*p4 (even3 1)+32*p4 (upperP 5))%Z.
 clear - G H. lia.
Qed.
End lin3e239_bound.
