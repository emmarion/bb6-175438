(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e122_to_i44_rear e131_to_f79_base e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit
 e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e39_to_w48_pow e407_to_e490_ten e415_to_e415_join
 e445_to_i49_final e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate e556_to_i44_tape e702_to_xd9_head e768_to_ya5_kstop
 e772_bounds_to_bounds e9_to_e16_pi exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep h90_to_h90_root h95_to_xx3_read.
From L3 Require lin3yb1_mnum.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xf3_root.
Import lin3e223_place lin3e20_zone lin3e525_tick lin3e672_lean lin3e259_index lin3e573_order lin3h16_e512_turn.
Local Opaque lin3h15_e504_hist.due.
Local Notation firstOverL := lin3h68_root.firstOverL.
Theorem edge_band b k C : 6<=k -> firstOverL b k C -> C mod 2=1 -> (15*lin3e772_index.chargeAt (upperP k) (@lin3yb1_mnum.lx b k C)<=352*4^Z.of_nat (upperP k))%Z ->
 lin3x05_three.mergePriceL b k C.
Proof.
 intros K F Odd Hi. assert (C1:1<=C) by (pose proof (Nat.div_mod_eq C 2);lia). destruct (@lin3yb1_mnum.lx_nums b k C K F C1) as (_ & _ & _ & _ & X0).
 split;[exact Odd|]. exact (lin3x05_three.edge_at k (@lin3yb1_mnum.lx b k C) ltac:(lia) (@lin3yb1_mnum.lx_res b k C K F C1) X0 Hi).
Qed.
(* At date 4m+15 both origins leave a fee and a saved word.
   A visit of row two pays the merge and leaves one refund. *)
Section Third.
Variables (b:lin3h15_base.Line) (k m:nat).
Local Notation P := (upperP k).
Local Notation DL := (2*m+4).
Local Notation D := (DL+2).
Local Notation C := (2*D+3).
Local Notation d := (lin3e257_measured.lowD k 3).
Local Notation r := (@lin3h15_e504_hist.due b k 0).
Local Notation rfd t := (@lin3h17_e512_turn.refund b k t).
Local Notation fee := (@lin3h16_e507_seq.fee b k D).
Local Notation word := (@lin3h16_e512_turn.far b k D (rfd DL)).
Local Notation x := (@lin3h15_e505_pay.exitPay b k C (S (S D))).
Lemma third_row : @lin3x03_quiet.quietRow b k (2*D) (startRow D (rfd DL)) 3=
 (S (S D),sixGap P,Some fee,Some word).
Proof.
 rewrite lin3x03_quiet.quiet_three. apply lin3h16_e512_turn.last_shape.
Qed.
Theorem edge_walk U T :
 6<=k -> firstOverL b k C ->
 (15*lin3e772_index.chargeAt P (@lin3yb1_mnum.lx b k C)<=352*4^Z.of_nat P)%Z ->
 (4100<=fee)%N -> walks (Pnx P) (further P x fee word) [] U [] T ->
 lin3e716_turn.slotWalk d r C (markerAt 2 C) (sixGap P) (Some fee) (Some word) U (trailRuns [rfd D] T).
Proof.
 intros K F Hi Stock Act.
 assert (Odd:C mod 2=1) by (replace C with (1+(2*m+7)*2) by lia;rewrite Nat.Div0.mod_add;reflexivity).
 pose proof (edge_band b k C K F Odd Hi) as Price.
 assert (M:markerAt 2 C=S (S D)) by (unfold markerAt;symmetry;apply (Nat.div_unique _ 2 _ 0);lia).
 assert (XE:valueAt d r C (S (S D))=x).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(lin3h70_root.bottom_cashL b k C ltac:(lia)). reflexivity. }
 pose proof (@lin3x93_route.over_edge b k (S m)) as Route. cbv zeta in Route.
 replace (lin3e549_bounds.callDate (S m)) with C in Route by (unfold lin3e549_bounds.callDate;lia).
 replace (lin3e557_fields.rootAge (S m)) with D in Route by (unfold lin3e557_fields.rootAge;lia).
 unfold lin3yb1_mnum.lx in Hi. rewrite M,XE in Hi. specialize (Route ltac:(lia) F Hi).
 pose proof (@lin3xf3_amount.over_thirdL b k (S m) ltac:(lia) ltac:(apply (proj1 F);lia)) as Gap.
 replace (2*S (S m)+2) with D in Gap by lia. replace (2*S m+2) with DL in Gap by lia.
 pose proof (lin3xb1_mid.mid_walkC b k C fee word U T
   ltac:(lia) F Price Stock) as Step.
 cbv zeta in Step. rewrite M,XE in Step.
 destruct (Step Route Gap Act) as (Up & New). rewrite M. eexists. exists T.
 split;[exact Up|exact (lin3e716_fields.root_kept d r (S C) _ _ _ _ T New)].
Qed.
End Third.
End lin3xf3_root.

Module lin3xv7_slot.
(* At C = 3 mod 4 below the threshold, the root ends in one gap.
   The bound on the token is just enough to read that gap. *)
Import Individual62 lin3e20_zone lin3e27_law lin3e38_sz lin3e42_fast lin3e257_div lin3e271_full lin3e722_price lin3e105_skel lin3e724_tok lin3e93_sweep
 lin3e223_place lin3e669_origin lin3e671_law lin3e259_index lin3e720_land lin3e668_law lin3e505_pay lin3e557_fields lin3e714_train lin3e549_second
 lin3e549_bounds lin3e507_seq lin3e38_k2.
Local Open Scope Z_scope.
Local Opaque p4 lin3e671_law.rootDate.
Theorem edge_token P b c x : RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c -> 0<=x -> x mod 4=3 -> 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 let v:=token P x (train_cost P b c)-2 in p4 P<=v<=64*p4 (Pnx P) /\ v mod 4=3.
Proof.
 intros R M B C X0 S0 X v.
 destruct (token_line P b c x R M B C ltac:(lia) S0) as (U & D & _ & L).
 specialize (L ltac:(lia)). fold v in U,L,D.
 pose proof (lin3f27_link.p4_nonneg (Pnx P)). split;[lia|exact D].
Qed.
(* the same as a gap of the tape *)
Theorem edge_gap P b c x : RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c -> 0<=x -> x mod 4=3 -> 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 let G:=lin3e768_pass.backGap P x (train_cost P b c) in rN G=3%nat /\ p4 P<=Z.of_N G<=64*p4 (Pnx P).
Proof.
 intros R M B C X0 S0 W G. destruct (edge_token P b c x R M B C X0 S0 W) as (Gb & Gm). pose proof (lin3f27_link.p4_nonneg P) as N0.
 assert (E:Z.of_N G=token P x (train_cost P b c)-2) by (unfold G,lin3e768_pass.backGap;lia). split;[|rewrite E;exact Gb].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite E. exact Gm.
Qed.
(* After row two returns, the refund is the same single gap on
   both tapes. Its two earlier prices are still within the limit. *)
Local Open Scope nat_scope.
Theorem read_refund b k C d h mg :
 let P:=upperP k in let x:=@lin3yb1_mnum.lx b k C in
 6<=k -> 1<=d -> C=2*d+3 -> lin3h68_root.firstOverL b k C ->
 (15*lin3e772_index.chargeAt P x<=352*4^Z.of_nat P)%Z ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3xv7_root.readP h mg P (fun X=>trailRuns [@lin3h17_e512_turn.refund b k d] X) lin3f27_link.FE 1.
Proof.
 intros P x K D E F H R0 R1.
 destruct (@lin3yb1_mnum.lx_nums b k C K F ltac:(lia)) as (Rg & _ & M & X3 & X0).
 pose proof (@lin3h99_price.early_gen b k (2*d+1) ltac:(lia) ltac:(lia)
   (proj1 F (2*d+1) ltac:(lia))) as B.
 pose proof (@lin3h99_price.early_gen b k (2*d+2) ltac:(lia) ltac:(lia)
   (proj1 F (2*d+2) ltac:(lia))) as C2.
 replace (markerAt 2 (2*d+1)) with (S d) in B by (unfold markerAt;apply (Nat.div_unique _ 2 _ 0);lia).
 replace (markerAt 2 (2*d+2)) with (S d) in C2 by (unfold markerAt;apply (Nat.div_unique _ 2 _ 1);lia).
 pose proof (edge_gap P _ _ x (lin3i43_rslot.reg_rootG k ltac:(lia)) M B C2 X0 X3 H) as Gap.
 unfold x in Gap. rewrite (@lin3h99_price.price_at b k C ltac:(lia)),E in Gap.
 replace (markerAt 2 (2*d+3)) with (S (S d)) in Gap by (unfold markerAt;apply (Nat.div_unique _ 2 _ 0);lia).
 intros y s Y Lim En. exact (lin3xx3_fit.gap_step false h mg P (@lin3h17_e512_turn.refund b k d) 3 y s
   R0 ltac:(pose proof (proj1 Rg);unfold P;lia) (proj1 Gap) (proj2 Gap) Y ltac:(lia) En).
Qed.
End lin3xv7_slot.
