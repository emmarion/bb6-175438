From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e19_cert.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_link lin3e39_inst lin3e39_sz lin3e41_tow lin3e259_origin lin3e227_upper lin3e16_child.
Import ListNotations.
From L3 Require Import lin3e237_value lin3e27_merge lin3e27_law lin3m2_ahalf lin3e302_pure lin3e262_exact.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition issued d u X := 15*(X-6)=income d u.
Definition head_after d u := T4G (dlam d) (dkap d) u.
Definition balance_new d u X :=
 (15*Z.of_N (Z.to_N X-2)+linkPhi d (head_after d u))/15.
Local Opaque KR PEc OGc CD.
Lemma issued_shift d u X :
 issued d u X -> 2<=X ->
 let G:=(Z.to_N X-2)%N in let x:=head_after d u in
 lamNext (dlam d)*15*(Z.of_N G-4)=
 (income d 1-income d 0)*(x-tauG (dlam d) (dkap d))+lamNext (dlam d)*income d 0.
Proof.
 intros H L G x. replace (Z.of_N G) with (X-2) by (unfold G;lia).
 exact (sh0G_next _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
Theorem issued_weight d u X :
 let P:=dP d in let l:=dlam d in let k:=dkap d in
 2<=l -> issued d u X -> 2<=X ->
 vL (lamNext l) (kapLv l k P) (balance_new d u X)=factor P l*vL l k u.
Proof.
 intros P l k Pos H L. set (G:=(Z.to_N X-2)%N).
 set (x:=head_after d u). set (a:=balance_new d u X).
 pose proof (issued_shift d u X H L) as B.
 assert (R:15*a=15*Z.of_N G+linkPhi d x).
 { unfold a,balance_new. symmetry. apply Z.div_exact;[lia|apply link_exact]. }
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) x (Z.of_N G) a (FF_LfG P) B R) as A.
 apply Z.mul_reg_l with (lamNext l);[pose proof (lamNext_ge l Pos);lia|].
 unfold factor. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 replace (lamNext l*(multiplier l (128*4^Z.of_nat P) (4^Z.of_nat (pc3 P+2))*vL l k u))
   with (multiplier l (128*4^Z.of_nat P) (4^Z.of_nat (pc3 P+2))*vL l k x)
   by (unfold x,head_after;rewrite vL_T4G;fold l k;ring).
 exact A.
Qed.
