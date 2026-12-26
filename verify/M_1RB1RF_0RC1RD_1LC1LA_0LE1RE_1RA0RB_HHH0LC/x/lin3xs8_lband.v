From L3 Require lin3e134_tok lin3e221_blocks lin3e221_full lin3e257_budget lin3e257_measured lin3e259_index lin3e308_gate lin3e308_test lin3e368_origin lin3e395_band lin3e594_prefix lin3e659_bound lin3e664_solid lin3e672_lean lin3e695_base lin3e707_token lin3e716_iter lin3e716_rear lin3e716_turn lin3e729_slots lin3f27_fold lin3f27_link lin3h70_root lin3h92_meter lin3h94_tail lin3i38_kept lin3i39_rows lin3i47_metfront lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_site lin3x07_cross lin3x07_fcap lin3x07_ffold lin3x07_fser lin3x07_ftail lin3x07_site.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e227_relay lin3h05_origin lin3e137_cnt lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
From L3 Require lin3x14_turn lin3x07_four lin3xs8_full lin3xs8_band lin3e308_factor lin3w08_flag lin3e787_stop lin3w48_c_y01g_num lin3y01h_cap.
Local Open Scope nat_scope.
(* lin3xs8_lband (gen_line.py): LINE route, the band 75/11 < R <= 160 of the full MergeFour merge: price, valuation, computed test over the line meter.  Level a variable.  Not a statement that the machine never halts. *)
Section Four.
Variable n : nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Definition fullLine : Prop := lin3xs8_full.mergeFull ka jj dd.
Definition fullPrice : Prop :=
 lin3e221_full.mergeOK ka jj dd /\ lin3e221_full.mergeOK ka (jj+2) (S dd) /\ lin3e221_blocks.enables ka (jj+4) (S dd) /\
 lin3e221_blocks.enables ka (jj+6) (S (S dd)) /\
 (75*Yq ka (jj+6) (2+S (S dd))<11*2^pK ka /\ 2^pK ka<=160*Yq ka (jj+6) (2+S (S dd)))%Z.
Lemma full_of_price : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> fullPrice -> fullLine.
Proof.
 intros K0 FD (A & B & C & D & Lo & Hi).
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+6) (S (S dd)) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K0;lia) _ _ V) as E.
 assert (P0:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 split;[|split;[exact V|]].
 - split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|]. intro M.
   pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+6) (S (S dd)) ltac:(clear - K0;lia) V) M) as P.
   unfold lin3e308_gate.amount in P. clear - P Hi P0. lia.
 - destruct (lin3v04_band.deficit_Y ka (jj+6) (2+S (S dd)) ltac:(clear - K0;lia) ltac:(clear;lia) E) as (z & Z0 & Uz & H3 & ->).
   rewrite Z0 in Lo.
   pose proof (proj1 (lin3e134_tok.A_big ka ltac:(clear - K0;lia))) as Ab.
   pose proof (lin3e134_tok.u_le ka ltac:(clear - K0;lia)) as Ul.
   apply (lin3xs8_band.full_arith (2^pK ka) (5*z+2)).
   + clear - Ab. lia.
   + clear - Uz. lia.
   + exact Lo.
   + rewrite H3. pose proof (Z.mul_nonneg_nonneg (2^pK ka) (5*z+2) ltac:(clear - P0;lia) ltac:(clear - Uz;lia)) as Q1.
     clear - Q1 Ul Uz P0. idtac. lia.
Qed.
End Four.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Theorem line_full_price n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 75*(266864896*y)<11*2^pK k -> 2^pK k<=160*(266864896*y) -> fullPrice n.
Proof.
 intros k Q y K FD Y A B. unfold fullPrice. fold k. fold Q. change (1021^2*256) with 266864896 in *.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & D1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|split;[|split]]].
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite C1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite D1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+6) (2+S (S t))=1021^2*2^8*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^2*2^8) with 266864896. split;[exact A|exact B].
Qed.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
From L3 Require Import lin3y01h_cap.
Definition fullLineT (k:nat) (Q:Z) : bool := lin3w48_c_y01g_num.firstT k Q &&& lin3w48_c_y01g_num.underT k Q (75*266864896+1) 11 &&& lin3w48_c_y01g_num.overT k Q (160*266864896) 1.
Theorem full_line_ok N Q : 9<=level N -> lin3w48_c_y01g_num.turnT (level N) Q=true -> fullLineT (level N) Q=true -> fullLine N.
Proof.
 intros K T H. assert (K7:7<=level N) by (clear - K;lia).
 unfold fullLineT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (lin3w48_c_y01g_num.band_base N Q T) as (E & Y & P).
 apply (lin3w48_c_y01g_num.under_ok _ _ Q E Y (75*266864896+1) 11 ltac:(discriminate) ltac:(discriminate)) in A.
 apply (lin3w48_c_y01g_num.over_ok _ _ Q E Y (160*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 apply (full_of_price N K7 (lin3w48_c_y01g_num.first_ok N Q K7 T F)).
 apply (line_full_price N K7 (lin3w48_c_y01g_num.first_ok N Q K7 T F) P);revert A B P;generalize (lin3h92_meter.measuredL (level N) (lastTurnL (level N))) (2^lin3e83_law.pK (level N))%Z;clear;intros;lia.
Qed.
