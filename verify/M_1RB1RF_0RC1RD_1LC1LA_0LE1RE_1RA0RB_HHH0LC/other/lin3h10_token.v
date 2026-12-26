From Coq Require Import Bool List Arith Lia ZArith NArith.
From L3 Require Import lin3e306_descend.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e42_fast lin3e306_gap lin3e306_contact lin3e240_guard lin3e216_room lin3e213_train lin3e246_credit lin3e242_fall lin3e242_limit lin3e539_limit lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Lemma credit_mass q p D B : credit4 q p D B=credit4 q p D 0+Z.of_nat B.
Proof. unfold credit4. cbv zeta. rewrite !Nat2Z.inj_add. cbn [Nat.add]. lia. Qed.
Theorem frozen_upper C p x v :
 let q:=PEof C in let h:=lin3e306_descend.left_gap C v in
 RegA C -> 0<=x -> 4*x<=4^Z.of_nat C -> scales4 q p -> contact_info C x v ->
 credit4 q p (lin3e306_gap.deficit C x h) (contact_mass C x h)<=11*p4 (finalSize q p).
Proof.
 intros q h R A B S0a [[D U] _]. fold q h in D,U.
 pose proof (point_bound C x h R A B D) as M. fold q in M.
 pose proof (lin3e240_guard.wake_band q _ ltac:(destruct S0a;lia) D U) as W.
 pose proof (credit_upper q p _ 0 S0a W ltac:(pose proof (four_pos q);lia)) as T.
 pose proof (compare_p4 (S (S (S (S q)))) (finalSize q p) ltac:(unfold finalSize,scales4 in *;lia)) as G.
 rewrite !fourS in G. rewrite credit_mass. lia.
Qed.
