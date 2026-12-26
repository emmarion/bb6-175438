From L3 Require lin3e267_law lin3e272_lift lin3e288_reserve lin3e34_tr lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e570_ready lin3e570_row lin3e93_sweep lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h42_four lin3h42_rect lin3h50_bridge lin3h52_entry.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e514_deficit lin3e34_tr lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e41_fin lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e267_law lin3h32_rows lin3h36_four lin3h42_rect lin3h42_four lin3e570_row lin3e570_ready lin3h50_bridge lin3h52_entry.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3h42_rect.rowRect.
Lemma rect_ext e W x x' U K : rowRect e W x U K -> (forall u, u<=U -> x u=x' u) -> rowRect e W x' U K.
Proof.
 intros (A & B & C & D & E & F & G) H. refine (conj A (conj B (conj C (conj D (conj E (conj _ G)))))).
 intros u Hu. rewrite <-(H u Hu). exact (F u Hu).
Qed.
Theorem three_clock ka w U2 K2 U3 K3 U' :
 9<=ka<=17 -> RL ka (4*U'+24) -> RL ka (4*(U'+9)+24) ->
 lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 rowRect (e2 ka) (W2 ka) (amF ka) U2 K2 -> 16+4*U3<=U2 -> 6+2*U3<=K2 ->
 K3<=U3 -> (cfL (lamT 2) U3 K3*coefAt 4 1<=wt U')%Z ->
 rowRect (e4 ka w) (W4 ka (coefAt 4 1)) (childClock (e2 ka) (@lin3h22_values.amountAt true ka 0)) U3 K3.
Proof.
 intros K HU HU9 Lf R2 H2 HK2 HK Top.
 set (G:=Z.to_N (Z.max (4096*(p4 (upstairs ka)*p4 (upstairs ka))) (B0of (upstairs ka) (dM (e2 ka))))).
 pose proof (lin3h50_bridge.list_length (e2 ka) (amF ka) 5) as Len. change (5/2) with 2 in Len.
 pose proof (lin3h42_four.three_from_two ka w U2 K2 4 (rowList (e2 ka) (@lin3h22_values.amountAt true ka 0) 5) G U3 K3 U' K HU HU9 Lf R2
   (lin3h50_bridge.ladder_list (e2 ka) (W2 ka) (amF ka) U2 K2 R2 4)) as T.
 rewrite Len in T. specialize (T ltac:(lia) ltac:(lia) ltac:(lia)).
 assert (Ri:rich (upstairs ka) G) by (unfold rich,G;lia).
 assert (G0:readyGap (e2 ka) (rowList (e2 ka) (@lin3h22_values.amountAt true ka 0) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. change (dP (e2 ka)) with (upstairs ka). unfold G. lia. }
 apply (rect_ext _ _ _ _ _ _ (T Ri G0 HK Top)).
 intros n Hn.
 exact (xin_clock (e2 ka) (W2 ka) (amF ka) U2 K2 R2 0 n G ltac:(lia) ltac:(lia)).
Qed.
