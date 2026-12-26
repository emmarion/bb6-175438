From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e16_child lin3e19_cert lin3e27_merge lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e237_value.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition carry_on d :=
 let P:=dP d in
 carF (dlam d) (dkap d) (dM d) (KR P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (4*Z.of_nat (2*S P+2)+8) (5*4^Z.of_nat (2*S P+2))
  (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P)
  (Z.of_nat (debc (pc3 P))+U16' P) (2*S P+2)%nat (dkc d) (djc d) (dkk d).
Lemma carry_tick d e ds v rs G g gf xs a r st rest out :
 carry_on d v rs g gf=Some (xs,Z.of_N a,r) ->
 tick (e::ds) r (st::rest) out ->
 (B0of (dP d) (dM d)<=Z.of_N (a-2))%Z ->
 tick (d::e::ds) v ((rs,G,Some g,Some gf)::st::rest) ((xs,(a-2)%N,None,None)::out).
Proof.
 intros C H B.
 pose proof (token_independent _ _ _ _ _ _ a H) as U.
 unfold tick. cbn [upT] in U |- *. unfold upSd at 1. unfold upSP at 1. unfold upSF at 1.
 match goal with |- context [match ?car with Some _ => _ | None => _ end] =>
   let ty:=type of car in unify ty (option (list Z * Z * Z));
   change car with (carry_on d v rs g gf) end.
 rewrite C,U,(proj2 (Z.leb_le _ _) B). reflexivity.
Qed.
