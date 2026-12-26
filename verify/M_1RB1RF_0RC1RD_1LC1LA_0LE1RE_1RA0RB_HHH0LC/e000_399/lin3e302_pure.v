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
From L3 Require Import lin3e302_slope lin3e237_value lin3e27_merge lin3e27_law lin3m2_ahalf.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition multiplier l A F := spread l*slope l A F.
Local Opaque lamNext EXG phiG tauG kapN slope spread.
Lemma link_pure l k K U A O E Z0 C D F p J V B Lf x G u :
 let X:=EXG l k K U A O E D F p in let Y:=phiG l k K U A O E Z0 C D F J V B in
 let N:=kapN l k K U O E Z0 C p J V B Lf in
 F=3*Lf+1 ->
 Sh0G l k K U A O E D F p x G -> 15*u=15*G+Y x ->
 lamNext l*vL (lamNext l) N u=multiplier l A F*vL l k x.
Proof.
 intros X Y N T S0 R.
 pose proof (hkapG l k K U A O E Z0 C D F p J V B Lf T) as H.
 unfold Y in R. rewrite phiG_aff in R.
 pose proof (cancel (lamNext l) (tauG l k) G u x (X 0) (X 1-X 0) (Y 0) (Y 1-Y 0) N
    (slope l A F) S0 R H (difference l k K U A O E Z0 C D F p J V B)) as W.
 rewrite shift_const in W. rewrite W. unfold multiplier. ring.
Qed.
Definition factor P l :=
 multiplier l (128*4^Z.of_nat P) (4^Z.of_nat (2*P+5)).
Local Opaque KR PEc OGc CD.
Theorem link_weight d e rs G u :
 linked0 d e rs G u ->
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 lamNext l*vL (lamNext l) (kapLv l k P) u=
    factor P l*vL l k (last rs 0).
Proof.
 intros [B [R _]] l k P.
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (last rs 0) (Z.of_N G) u (FF_LfG P) B R) as H.
 unfold factor. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 exact H.
Qed.
