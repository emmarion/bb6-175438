From L3 Require lin3e221_loop lin3e288_reserve lin3e34_tr lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e570_ready lin3e570_row lin3e93_sweep lin3ex6_open lin3ex6u_c_h50_bridge lin3ex6u_c_h52_entry lin3ex6u_c_h53_three lin3ex6u_c_x03_v_h42_four lin3h12_route lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3h12_route lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e514_deficit lin3e34_tr lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows lin3h36_four lin3e570_row lin3e570_ready.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation ka9 := (level 5).
Local Notation am0 := (@lin3h22_values.amountAt true ka9 0).
Local Notation up9 := (dP (e2 ka9)).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Theorem three_clock ka w U2 K2 U3 K3 U' :
 9<=ka<=ka -> RL ka (4*U'+24) -> RL ka (4*(U'+9)+24) ->
 lin3ex6_open.openReady ka ->
 rowRect (e2 ka) (W2 ka) (amF ka) U2 K2 -> 16+4*U3<=U2 -> 6+2*U3<=K2 ->
 K3<=U3 -> (cfL (lamT 2) U3 K3*coefAt 4 1<=wt U')%Z ->
 rowRect (e4 ka w) (W4 ka (coefAt 4 1)) (childClock (e2 ka) (@lin3h22_values.amountAt true ka 0)) U3 K3.
Proof.
 intros K HU HU9 Lf R2 H2 HK2 HK Top.
 set (G:=Z.to_N (Z.max (4096*(p4 (upstairs ka)*p4 (upstairs ka))) (B0of (upstairs ka) (dM (e2 ka))))).
 pose proof (lin3ex6u_c_h50_bridge.list_length (e2 ka) (amF ka) 5) as Len. change (5/2) with 2 in Len.
 pose proof (lin3ex6u_c_x03_v_h42_four.three_from_two ka w U2 K2 4 (rowList (e2 ka) (@lin3h22_values.amountAt true ka 0) 5) G U3 K3 U' K HU HU9 Lf R2
   (lin3ex6u_c_h50_bridge.ladder_list (e2 ka) (W2 ka) (amF ka) U2 K2 R2 4)) as T.
 rewrite Len in T. specialize (T ltac:(lia) ltac:(lia) ltac:(lia)).
 assert (Ri:rich (upstairs ka) G) by (unfold rich,G;lia).
 assert (G0:readyGap (e2 ka) (rowList (e2 ka) (@lin3h22_values.amountAt true ka 0) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. change (dP (e2 ka)) with (upstairs ka). unfold G. lia. }
 apply (lin3ex6u_c_h53_three.rect_ext _ _ _ _ _ _ (T Ri G0 HK ltac:(lia) Top)).
 intros n Hn.
 exact (lin3ex6u_c_h52_entry.xin_clock (e2 ka) (W2 ka) (amF ka) U2 K2 R2 0 n G ltac:(lia) ltac:(lia)).
Qed.
