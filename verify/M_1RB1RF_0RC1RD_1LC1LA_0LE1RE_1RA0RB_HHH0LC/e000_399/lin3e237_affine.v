From L3 Require lin3b1_jump lin3e16_child lin3e19_cert lin3e223_place lin3e227_relay lin3e227_upper lin3e236_back lin3e236_deposit lin3e236_push lin3e236_turns lin3e237_cycle lin3e237_value lin3e27_geo lin3e27_law lin3e27_merge lin3e38_k2 lin3e39_inst lin3e39_link lin3e39_sz lin3e9_unit lin3m2_ahalf lin3r13_psi lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e38_k2 lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e223_place lin3e227_upper lin3e227_relay lin3e236_turns lin3e236_deposit lin3e236_back lin3e236_push lin3e237_value lin3e237_cycle lin3e39_sz.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition synced ka :=
 let P:=upperP ka in
 Sh0G lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition signed3 ka u G := 15*G+cost3 ka u.
Definition next3 ka := T4G lam2 (kap2K ka).
Lemma issued_sync ka i t rs y a h :
 let rs':=after3 ka i t rs y in let st:=triple ka i t rs y in
 (3<=ka)%nat -> rs<>[] -> ready4 ka i t rs y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) st a h ->
 (2<=a)%N /\ last rs' 0=next3 ka (last rs 0) /\
 15*(Z.of_N a-6)=give3 ka (last rs 0) /\
 synced ka (last rs' 0) (Z.of_N a-2).
Proof.
 intros rs' st K R H (g & gf & rho & m & s & inc & S0a & M & -> & _).
 destruct (cycle_values _ _ _ _ _ K R H) as (L & U). fold st in U.
 pose proof (measured_data _ _ _ _ _ _ _ M) as (A & B).
 assert (G:trainGap st=g) by (rewrite S0a;reflexivity).
 rewrite G in U.
 pose proof (proj1 (U _ _ A B)) as E.
 split;[unfold deposit,bigToken;lia|]. split;[exact L|]. split;[exact E|].
 unfold rs'. rewrite L. exact (sh0G_next _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.
Local Opaque lin3e35_kap.PK KR lam2 kap2K OGc PEc psi CD FF cOv LpN U16' debc cQ kapN.
Lemma signed_step ka u G X r :
 synced ka u G -> 15*r=signed3 ka u G -> 15*(X-6)=give3 ka u ->
 signed3 ka (next3 ka u) (X-2)=15*(lam3*r+kap3K ka).
Proof.
 intros S0a R H. set (P:=upperP ka) in *.
 pose proof (link_eqG lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (FF_LfG P)) as U.
 rewrite kap3K_eq, kapLv_unf. fold (upperP ka). fold P. unfold tollL, final3, phi3, odd3, pc3 in U.
 exact (eq_sym (U u G r X S0a R H)).
Qed.
