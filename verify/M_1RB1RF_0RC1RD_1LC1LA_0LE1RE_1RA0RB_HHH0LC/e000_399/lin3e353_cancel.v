From L3 Require lin3e190_merge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_contact lin3e98_frz0 lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e234_down lin3e234_scale lin3e236_deposit lin3e233_pass lin3e16_child lin3m2_ahalf lin3k_phi lin3e351_mass lin3e353_cells lin3d31_orbit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cancel_cells p : 1<=p ->
 (lin3e213_contact.base (S p)+lin3e190_merge.bias [] (S p) tE
  -Z.of_nat (cOv (S p))-Z.of_nat (Nfz p)=
   -(8*Z.of_nat (Lp p)+4*Z.of_nat p+20))%Z.
Proof.
 intro H. unfold lin3e213_contact.base,evenF. rewrite psiE_cells.
 unfold cE. rewrite <-lin3d31_orbit.phiE_N. cbn [N.to_nat].
 pose proof (whole_cells p H). lia.
Qed.
Theorem overflow_sum n I b a B :
 let q:=even3 n in let p:=depositSize n in let g:=evenRemain n I b in
 (0<Z.of_nat g)%Z ->
 (Z.of_N a=5+Z.of_nat (B+olen1 (lastObj (span3 n) b))+evenValue n I b+
   lin3e190_merge.bias [] q tE)%Z ->
 ((Z.of_N a+Z.of_nat g-Z.of_nat (Nfz p)) mod 4=(Z.of_nat B+Z.of_nat b) mod 4)%Z.
Proof.
 intros q p g G E.
 assert (P:1<=p) by (unfold p,depositSize;lia).
 pose proof (cancel_cells _ P) as C.
 assert (Q:q=S p) by exact (proj2 (proj2 (deposit_scale n))).
 rewrite <- Q in C. unfold g,evenRemain in G |- *. fold q in G |- *.
 pose proof (object_mod (span3 n) b) as T.
 rewrite Nat2Z.inj_add in E. lia.
Qed.
