From L3 Require lin3e216_room lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_fire lin3e230_tight lin3e236_back lin3e236_deposit lin3e236_fresh lin3e236_turns lin3e237_value lin3e257_div lin3e348_mod lin3e348_residue lin3e34_tr lin3e350_issue lin3e38_lvl lin3e39_inst lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_fire lin3e230_tight lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_back lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi lin3e38_up.newLv lin3e224_cross.bigSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
From L3 Require Import lin3e350_issue lin3e348_mod lin3e348_residue lin3e257_div lin3e237_value lin3e39_inst lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Lemma upper_issue ka i t rs y a h e :
 (3<=ka)%nat -> ready4 ka i t rs y ->
 (upperP ka+upperP ka+7<=e)%nat -> p4 e<=Z.of_nat y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h ->
 Z.of_nat h mod 4=(Z.of_nat y-2) mod 4.
Proof.
 intros K ((A & B) & (C & D) & _) Q Y (g & gf & rho & m & s & inc & E & M & _ & V).
 destruct (proj1 (high_last _ _ _ K A B)) as (_ & X & _).
 destruct (proj1 (high_last _ _ _ K C D)) as (_ & T & U).
 pose proof (proj2 (measured_data _ _ _ _ _ _ _ M)) as P.
 assert (N:Z.of_nat (upperP ka) mod 4=0) by
   (change (Z.of_nat (PL ka 1) mod 4=0);destruct (PL_mod4 ka 0);lia).
 assert (H:Z.of_nat (front3 ka) mod 4=0) by
   (change (Z.of_nat (PL ka 2) mod 4=0);destruct (PL_mod4 ka 1);lia).
 assert (Zero:upperCost (front3 ka) s mod 4=0).
 { match type of P with context [price3 _ ?x g] =>
   pose proof (bill_four (upperP ka) x g (regA_PL ka 1 K)) as F end.
   unfold bill in F. change (third ka) with (S (front3 ka)) in P.
   unfold upperCost. clear - P F H. lia. }
 apply (f_equal (fun st:lst => snd st)) in E.
 change (Some (frozen (upperP ka) y
  (highLast ka (balanceAt ka i t) (freshL rs y))
  (highLast ka (balanceAt ka (nextEight i) (twoExtra t)) (lin3e228_free.advance ka i t (freshL rs y))))=Some gf) in E.
 injection E as J. rewrite <- J in V.
 pose proof (save_mod _ _ _ _ (regA_PL ka 1 K) N (fresh_rich _ _ _ Q Y) X T U) as S.
 assert (Min:2<=Z.of_nat y) by
   (pose proof (compare_p4 1 e ltac:(lia)) as L;change (p4 1) with 4 in L;lia).
 rewrite V. transitivity (Z.of_N (N.of_nat (y-2)) mod 4);[|lia].
 rewrite Zminus_mod,Zero,Z.sub_0_r,Z.mod_mod by lia. exact S.
Qed.
