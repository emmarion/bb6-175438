From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_z09_fold e197_to_e213_contact e52_to_e53_q3 e558_to_h89_step e774_to_xf2_cut
 e77_to_perf_ta e84_to_e714_step m1_to_m2_reent.
From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3b1_jump lin3e93_sweep lin3f07_parent.
Import lin3r_round lin3t_round lin3b1_jump lin3w_episodes lin3e44_reach lin3e93_sweep lin3e714_reserve lin3f07_parent lin3e52_even lin3m2_ahalf
 lin3e77_real lin3e197_span lin3h09_side lin3f83_class.
Import ListNotations.
Local Open Scope nat_scope.
Lemma far_blank d s g g' R : farSide d s g 0inf R -> farSide d s g' 0inf R.
Proof.
 unfold farSide. destruct d;intro H.
 - unfold behind in *. rewrite (lin3e44_reach.zeros_blank g) in H. rewrite (lin3e44_reach.zeros_blank g'). exact H.
 - rewrite (lin3e44_reach.zeros_blank g) in H. rewrite (lin3e44_reach.zeros_blank g'). exact H.
Qed.
Theorem irr_blank n Fb d s g g' Q z c :
 irrFar n Fb d s g 0inf Q z c -> irrFar n Fb d s g' 0inf Q z c.
Proof.
 intros (F & R & H & A). split;[exact F|]. exists R. split;[exact (far_blank d s g g' R H)|exact A].
Qed.
Lemma dead_split w r : deadTail w r = rs [T1;T0] ([S0]^^w *> r).
Proof.
 unfold deadTail. change (T1::T0::repeat Tp w) with ([T1;T0]++repeat Tp w).
 rewrite <-lin3w_episodes.rs_rep_nil,!rs_flat. unfold flat. rewrite flat_map_app,Str_app_assoc. reflexivity.
Qed.
Theorem dead_behind h y Iv g : endTail (K1,[h],y,Iv) = rs [T1;T0] (behind y g 0inf).
Proof.
 cbn [endTail]. rewrite dead_split. unfold behind. rewrite (lin3e44_reach.zeros_blank g). reflexivity.
Qed.
Theorem frozen_word y Iv : 2<=y -> endTail (KE,[],y,Iv) = WOv y *> 0inf.
Proof.
 intro H. cbn [endTail kT tc]. destruct y as [|[|p]];try lia. replace (S (S p)-1) with (S p) by lia.
 rewrite lin3e77_real.WOv_fzB by lia. reflexivity.
Qed.
Theorem tail_table9 r X kd hd y b st g :
 2<=y -> lin3e714_reserve.margin r X kd hd y b st -> kinds8 kd hd ->
 (kd=KV /\ hd=0 /\ endTail st=lin3e52_even.fzV y 0inf) \/
 (kd=K1 /\ hd=1 /\ endTail st=rs [T1;T0] (behind y g 0inf)) \/
 (kd=KE /\ hd=0 /\ endTail st=WOv y *> 0inf).
Proof.
 intros Y [F _] K. destruct st as [[[k Hd] q] Iv]. destruct F as (-> & Len & -> & _).
 destruct K as [[-> ->]|[[-> ->]|[-> ->]]].
 - left. destruct Hd;[|discriminate]. repeat split.
 - right. left. destruct Hd as [|h [|]];try discriminate. split;[reflexivity|]. split;[reflexivity|]. apply dead_behind.
 - right. right. destruct Hd;[|discriminate]. split;[reflexivity|]. split;[reflexivity|]. apply frozen_word. exact Y.
Qed.
