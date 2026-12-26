From L3 Require lin3e267_class lin3e270_range lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_tow lin3e525_tick lin3e570_ready lin3e570_row lin3e93_sweep lin3ex6_next lin3ex6u_c_h50_bridge lin3ex6u_c_h52_entry lin3ex6u_c_i27_rect lin3ex6u_c_i35_chain lin3ex6u_c_x03_v_h63_point lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_band lin3h32_line lin3h36_four lin3i31_slack lin3i35_chain lin3x17_row lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e34_tr lin3e302_pure lin3h17_e546_gate lin3e525_tick lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_band lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e267_class lin3e270_range lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i31_slack.
Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation PL := lin3e38_lvl.PL.
From L3 Require Import lin3i35_chain.
Theorem four_exact ka w a b w' c0 x U3 K3 U' U5 K5 B :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e W x U3 K3 -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
 (12+4*U5<=U3)%nat -> (6+2*U5<=K3)%nat -> (K5<=U5)%nat -> (4<=U5)%nat -> (1<=K5)%nat -> 1<=B ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) U5 K5*(cfL (lamT 2) 4 1*c0)))<=wt U' ->
 2^40*lamT 2^8*(B*(cfL (lamT 3) 4 1*(cfL (lamT 2) 4 1*c0)))<=wt U' ->
 rowRect e5 W5 (childClock e (x 0%nat)) U5 K5 /\
 1024*B*(cfL (lamT 3) 4 1*W5)<=(lamT 3-1)*(4^Z.of_nat (PL ka 3))^4.
Proof.
 intros e e5 P W W5 K HU HU9 R C0 D0 H3 HK3 HK5 HU4 HK1 HB Top TopB.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3ex6u_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3ex6u_c_x03_v_h63_point.four_point ka w a b w' c0 x U3 K3 4 (rowList e (x 0%nat) 5) G U' U5 K5) as T.
 cbv zeta in T. fold e e5 P W in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W5 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 destruct (T K HU HU9 R C0 D0 (lin3ex6u_c_h50_bridge.ladder_list e W x U3 K3 R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0 HK5 Top)
   as (R1 & Pt).
 assert (Ch:lin3e41_tow.ChD e e5) by exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' ltac:(lia)).
 assert (R1':rowRect e5 W5 (childClock e (x 0%nat)) U5 K5).
 { apply (lin3ex6u_c_i35_chain.rect_clock e e5 W5 _ (x 0%nat) U5 K5 Ch R1).
   exact (lin3ex6u_c_h52_entry.xin_clock e W x U3 K3 R 0%nat 0%nat G ltac:(lia) ltac:(lia)). }
 split;[exact R1'|].
 pose proof (lin3ex6u_c_h50_bridge.ladder_list e5 W5 _ U5 K5 R1' 4) as L1.
 pose proof (lin3ex6u_c_h50_bridge.list_length e5 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e5 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B ltac:(lia) HU4 HK1 HB TopB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Local Open Scope nat_scope.
Local Close Scope nat_scope.
Theorem tower_exact ka w J mm U' (x:nat->Z) :
 let e:=e4 ka w in
 let W5:=factor (dP e) (lamT 2)*(cfL (lamT 2) 4 1*W4 ka (coefAt 4 1)) in
 (9<=ka<=ka)%nat -> (J<=190+ka)%nat -> (27*4^(S (S J))+15*J<=147*mm)%nat -> (13*4^(S (S J))+mm<=U')%nat ->
 RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e (W4 ka (coefAt 4 1)) x (52*4^J-4) (26*4^J-2) ->
 forall j, (j<=J)%nat ->
 lin3ex6u_c_i27_rect.rectInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfN J) (KfN J) (BfN J) j.
Proof.
 intros e W5 K HJ Hm HU RL1 RL2 R3.
 pose proof (pow4_one J) as P1.
 assert (E0:(4^(J-0)=4^J)%nat) by (rewrite Nat.sub_0_r;reflexivity).
 destruct (four_exact ka w 0 0 0 (coefAt 4 1) x (52*4^J-4) (26*4^J-2) U' (UfN J 0) (KfN J 0) (BfN J 0)
   K RL1 RL2 R3 (Z.lt_le_incl _ _ (coef_pos 4 1)) (lin3x34_cap.deep_unit 4 1 ltac:(lia) ltac:(lia))
   ltac:(unfold UfN;rewrite E0;lia) ltac:(unfold UfN;rewrite E0;lia)
   ltac:(unfold UfN,KfN;rewrite E0;lia) ltac:(unfold UfN;rewrite E0;lia) ltac:(unfold KfN;rewrite E0;lia)
   (bn_one J 0) (root_cornerN J mm U' Hm HU) (root_slackN J mm U' Hm HU)) as (R4 & Sm).
 apply (lin3ex6u_c_i35_chain.chain_exact ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfN J) (KfN J) (BfN J) J ltac:(lia) ltac:(lia) ltac:(lia)).
 - split;[exact R4|exact Sm].
 - intros j Hj. exact (step_exact ka _ _ _ _ _ _ _ _ J j Hj).
 - exact (lin3ex6_next.carried_first ka w ltac:(lia)).
Qed.
