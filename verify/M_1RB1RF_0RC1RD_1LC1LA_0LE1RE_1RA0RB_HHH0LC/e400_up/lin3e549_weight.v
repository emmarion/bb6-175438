From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e39_sz lin3e237_value lin3e259_origin.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e27_merge lin3e302_pure lin3e27_law lin3e16_child lin3e227_upper lin3m2_ahalf.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nextCore d := T4G (dlam d) (dkap d).
Definition upMass d := vL (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Opaque KR PEc OGc CD.
Lemma pass_mass d x G u :
 2<=dlam d ->
 15*G=income d x+60 ->
 15*u=15*G+linkPhi d (nextCore d x) ->
 upMass d u=factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Proof.
 intros D B R. set (l:=dlam d) in *. set (k:=dkap d) in *. set (P:=dP d).
 assert (I:15*(G+2-6)=income d x) by lia.
 pose proof (sh0G_next l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) x (G+2) I) as E.
 replace (G+2-2) with (G) in E by ring.
 unfold nextCore,linkPhi in R. cbv zeta in R. fold P l k in R.
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (T4G l k x) (G) u (FF_LfG P) E R) as H.
 rewrite vL_T4G in H.
 apply (Z.mul_reg_l _ _ (lamNext l));[pose proof (lamNext_ge l D);lia|].
 rewrite (Z.mul_comm (factor _ _)),Z.mul_assoc.
 rewrite (Z.mul_comm (_ * _) (factor _ _)).
 unfold factor,upMass. fold P l k. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 exact H.
Qed.
