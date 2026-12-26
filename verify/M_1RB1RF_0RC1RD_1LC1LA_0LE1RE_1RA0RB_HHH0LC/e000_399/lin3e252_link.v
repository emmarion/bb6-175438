From L3 Require lin3b1_jump lin3e16_child lin3e19_cert lin3e227_upper lin3e236_deposit lin3e237_value lin3e252_cycle lin3e27_geo lin3e27_law lin3e27_merge lin3e39_inst lin3e39_link lin3e39_sz lin3e41_fin lin3e9_unit lin3m2_ahalf lin3r13_psi lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e237_value lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e252_cycle lin3e39_sz.
Local Open Scope Z_scope.
Definition synced4 ka :=
 let P:=front3 ka in
 Sh0G lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition signed4 ka u G := 15*G+cost4 ka u.
Definition next4 ka := T4G lam3 (kap3K ka).
From L3 Require Import lin3e41_fin.
Local Open Scope Z_scope.
Local Opaque kapLv.
Lemma kap4_eq ka : kapT ka 2=kapLv lam3 (kap3K ka) (front3 ka).
Proof. rewrite (kapT_S ka 1). reflexivity. Qed.
Lemma lam4_eq : lamT 2=lamNext lam3.
Proof. exact (lamT_S 1). Qed.
Local Opaque lin3e35_kap.PK KR lam3 kap3K OGc PEc psi CD FF cOv LpN U16' debc cQ kapN.
Lemma signed_step4 ka u G X r :
 synced4 ka u G -> 15*r=signed4 ka u G -> 15*(X-6)=give4 ka u ->
 signed4 ka (next4 ka u) (X-2)=15*((lamT 2)*r+(kapT ka 2)).
Proof.
 intros S0a R H. set (P:=front3 ka) in *.
 pose proof (link_eqG lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (FF_LfG P)) as U.
 rewrite kap4_eq,lam4_eq,kapLv_unf. fold (front3 ka). fold P. unfold tollL, final3, phi3, odd3, pc3 in U.
 exact (eq_sym (U u G r X S0a R H)).
Qed.
