From L3 Require lin3e20_zone lin3e271_full lin3e27_geo lin3e288_reserve lin3e34_tr lin3e38_k2 lin3e40_l3 lin3e41_fin lin3e41_tow lin3e503_direct lin3e514_deficit lin3e522_exact lin3e525_tick lin3e554_guard lin3e93_sweep lin3ex6u_c_h22_general lin3ex6u_c_h22_values lin3h15_base lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h22_general lin3h22_values lin3h24_two lin3h30_ladder lin3x15_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e503_direct lin3e554_guard lin3e40_l3 lin3e41_fin lin3e271_full lin3e20_zone lin3e514_deficit lin3e34_tr lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact lin3e525_tick lin3h22_values lin3h22_general lin3h24_two lin3h30_ladder.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Opaque lin3e39_inst.lam3 wt lin3e39_inst.kap3K kap2K due lin3e302_pure.factor coefAt.
Lemma ladder_good ka U u rs : forall k, ladder ka u k rs -> (3*(k+length rs)<=2*u+5)%nat -> (u+k+length rs<=S U)%nat ->
 Forall (lin3ex6u_c_h22_general.goodValue ka U) rs.
Proof.
 induction rs as [|a rs IH];intros k L H1 H2;[constructor|].
 cbn [length] in *. destruct L as [A L]. constructor;[|exact (IH _ L ltac:(lia) ltac:(lia))].
 exists (coefAt u k). split;[exact A|]. split;[|exact (lin3x17_row.occurs_coef u k ltac:(lia))].
 split;[exact (coef_low u k)|]. pose proof (coef_high u k ltac:(lia)). pose proof (wt_mono (u+k) U ltac:(lia)). lia.
Qed.
Lemma good_budgeted ka U r rs :
 (7<=ka<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 Forall (lin3ex6u_c_h22_general.goodValue ka U) rs -> Forall (lin3ex6u_c_h22_general.goodValue ka U) (newL (upstairs ka) r rs) ->
 budgeted (d3K ka 0 0 0) r rs.
Proof.
 intros K S0 H Hd Frs Fnew.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (V:forall v, lin3ex6u_c_h22_general.goodValue ka U v -> lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
   merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v) by (intros v Gv;exact (lin3ex6u_c_h22_general.value_tests_at ka U v K S0 H Hd Gv)).
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split.
 - eapply Forall_impl;[|exact Frs]. intros v Gv. exact (proj1 (V v Gv)).
 - eapply Forall_impl;[|exact Fnew]. intros v Gv. destruct (V v Gv) as (X & Y & _). exact (conj X Y).
Qed.
Local Opaque hold ownOf keep save train_cost lin3e237_amount.budget3 lin3e504_age.aged lin3e257_exit.exitR.
Theorem quarter_states ka U u rs G t :
 (7<=ka<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 ladder ka u 0 rs -> (3*length rs<=2*u+3)%nat -> (u+length rs+4<=U)%nat ->
 readyGap (d3K ka 0 0 0) (rs,G,None,None) ->
 let C:=upstairs ka in
 let x1:=amountAt ka (S u) in let x2:=amountAt ka (S (S u)) in let x3:=amountAt ka (S (S (S u))) in
 let rs1:=newL C x1 rs in let a:=lastPaid C x1 rs in
 let rs2:=removelast (newL C x2 rs1) in let b:=lastPaid C x2 rs1 in
 let rs3:=newL C x3 rs2 in let c:=lastPaid C x3 rs2 in
 exists z1 z2,
  Rise C x1 (lvOf C (rs,G,None,None)::t) z1 /\ Rise C x2 z1 z2 /\
  Rise C x3 z2 (lvOf C (rs3,sixGap C,Some (train_cost C b c),Some (save C G a b))::t) /\
  readyGap (d3K ka 0 0 0) (rs3,sixGap C,Some (train_cost C b c),Some (save C G a b)) /\
  ladder ka (S (S (S u))) 0 rs3 /\ length rs3=S (S (length rs)).
Proof.
 intros K S0 H Hd L Hn0 HU G0 C x1 x2 x3 rs1 a rs2 b rs3 c.
 assert (Hn:(length rs<=S u)%nat) by lia. assert (K6:(6<=ka)%nat) by lia. assert (K7:(7<=ka)%nat) by lia.
 assert (PL:forall Q, (Q<=4*U+24)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q (4*U+24) K6 HQ H)).
 assert (A1:massAt ka (wt (S u)) x1) by exact (lin3ex6u_c_h22_values.amount_value ka (S u) K7 S0 (PL (4*S (S (S u))+3)%nat ltac:(lia))).
 assert (A2:massAt ka (wt (S (S u))) x2) by exact (lin3ex6u_c_h22_values.amount_value ka (S (S u)) K7 S0 (PL (4*S (S (S (S u)))+3)%nat ltac:(lia))).
 assert (A3:massAt ka (wt (S (S (S u)))) x3) by exact (lin3ex6u_c_h22_values.amount_value ka (S (S (S u))) K7 S0 (PL (4*S (S (S (S (S u))))+3)%nat ltac:(lia))).
 assert (L1:ladder ka (S u) 0 rs1) by exact (ladder_new ka u C x1 rs Hn A1 L).
 assert (N1:length rs1=S (length rs)) by apply newL_length.
 assert (L2':ladder ka (S (S u)) 0 (newL C x2 rs1)) by (apply ladder_new;[lia|exact A2|exact L1]).
 assert (N2':length (newL C x2 rs1)=S (S (length rs))) by (rewrite newL_length,N1;reflexivity).
 assert (L2:ladder ka (S (S u)) 0 rs2) by exact (ladder_cut _ _ _ _ L2').
 assert (N2:length rs2=S (length rs)) by (unfold rs2;rewrite cut_length,N2';lia).
 assert (L3:ladder ka (S (S (S u))) 0 rs3) by (apply ladder_new;[lia|exact A3|exact L2]).
 assert (N3:length rs3=S (S (length rs))) by (unfold rs3;rewrite newL_length,N2;reflexivity).
 pose proof (ladder_good ka U u rs 0 L ltac:(lia) ltac:(lia)) as F0.
 pose proof (ladder_good ka U _ rs1 0 L1 ltac:(lia) ltac:(lia)) as F1.
 pose proof (ladder_good ka U _ _ 0 L2' ltac:(lia) ltac:(lia)) as F2'.
 pose proof (ladder_good ka U _ rs2 0 L2 ltac:(lia) ltac:(lia)) as F2.
 pose proof (ladder_good ka U _ rs3 0 L3 ltac:(lia) ltac:(lia)) as F3.
 pose proof (good_budgeted ka U x1 rs K S0 H Hd F0 F1) as B1.
 pose proof (good_budgeted ka U x2 rs1 K S0 H Hd F1 F2') as B2.
 pose proof (good_budgeted ka U x3 rs2 K S0 H Hd F2 F3) as B3.
 pose proof (proj2 (proj2 (lin3ex6u_c_h22_general.value_tests_at ka U _ K S0 H Hd (proj1 (Forall_forall _ _) F2' _ (newL_last C x2 rs1))))) as M.
 set (d:=d3K ka 0 0 0) in *.
 destruct (place_state d x1 rs G None t B1 G0) as (R1 & G1).
 destruct (merge_state d x2 rs1 _ t B2 G1 M) as (R2 & G2).
 destruct (place_state d x3 rs2 _ _ t B3 G2) as (R3 & G3).
 eexists _,_. rewrite (save_keep C G a b),(cost_hold C b c).
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. split;[exact G3|]. split;[exact L3|exact N3].
Qed.
End Line.
