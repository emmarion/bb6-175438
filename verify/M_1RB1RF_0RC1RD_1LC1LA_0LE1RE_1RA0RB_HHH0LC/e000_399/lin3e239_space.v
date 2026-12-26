From L3 Require lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_cost lin3e230_tight lin3e232_upper lin3e236_back lin3e236_deposit lin3e236_fresh lin3e236_turns lin3e34_tr lin3e38_sz lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_tight lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_back lin3e38_sz.
Import ListNotations.
From L3 Require Import lin3e232_upper lin3e42_fast lin3e230_cost lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi lin3e38_up.newLv lin3e224_cross.bigSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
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
