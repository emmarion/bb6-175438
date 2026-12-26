(* lin3ya8_z_xu4_line: lin3xu4_line over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e134_tok lin3e221_blocks lin3e224_class lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3f27_link lin3h92_meter lin3h94_tail lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_tape lin3xs6_z_x07_site lin3x07_short lin3xh4_strail lin3e134_tok.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require lin3xh4_pass lin3w60_band lin3xu4_site lin3ya8_z_xu4_route lin3ya3_z_xt6_route lin3e709_walk lin3v20_room.
Import lin3h92_meter lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop.
From L3 Require Import lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3y01g_cap lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu4_line.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Short.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition twoWord : Prop :=
 lin3e221_blocks.enables ka jj dd /\ lin3e221_blocks.enables ka (jj+2) (S dd) /\
 (2401*Yq ka (jj+2) (2+S dd)<=472*2^pK ka)%Z /\ (11*2^pK ka<75*Yq ka (jj+2) (2+S dd))%Z.
Lemma date_large : lin3h05_origin.first_dateO true ka<=QL -> lin3e224_class.largeExp ka jj dd.
Proof. exact (lin3v20_tail4.large_line true n QL). Qed.
Lemma word_bandL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoWord -> lin3xu4_site.wordBandO n true QL.
Proof.
 intros K FD (_ & _ & Hi & Lo). unfold lin3xu4_site.wordBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Lo,Hi.
 split.
 - exact (lin3xh4_pass.edge_mid _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Lo).
 - exact (lin3w60_band.edge_sw_hi _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Hi).
Qed.
Lemma word_specL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoWord ->
 lin3e787_stop.stopSpec ka jj dd lin3e787_stop.MergeTwo.
Proof.
 intros K FD (A & B & _ & Lo). cbv beta iota zeta delta [lin3e787_stop.stopSpec].
 split;[exact A|]. split;[exact B|]. intro M.
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P.
 assert (0<2^pK ka)%Z by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 clear - P Lo H. lia.
Qed.
Lemma word_sizeL Ev Lc : lin3ya8_z_xu4_route.wordW (lin3ya3_z_xt6_route.route_even true n Ev Lc) (lin3h94_tail.turnsLeftO true (S n) hh) (S dd)=lin3xh4_pass.qeShort2 n.
Proof.
 unfold lin3ya8_z_xu4_route.wordW,lin3ya3_z_xt6_route.route_even,lin3xh4_pass.qeShort2,lin3xh4_strail.endPar. cbn [lin3ya3_z_xt6_route.rt_w lin3ya3_z_xt6_route.rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
 rewrite Ev,Lc. change (S (S kk)) with hh. destruct (Nat.even (lin3h94_tail.turnsLeftO true (S n) hh)) eqn:E;cbn [xorb];ring_simplify;lia.
Qed.
Theorem pass_wordF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoWord ->
 lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.F1 (lin3xh4_pass.qeShort2 n).
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof (word_specL K FD B) as Test.
 destruct (lin3xu4_site.tail_word_line true n FbN QL Rr c FD Count Room2 Fit Test (word_bandL K FD B) Bs)
   as (v & g & rest & Rt & mid & Run & Pay & Bv & Bg & Rg & H & At & Wp).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 pose proof (lin3ya8_z_xu4_route.word_route true n (lin3ya3_z_xt6_route.route_even true n Ev Lc) FbN QL v g rest Rt Rr) as T. cbv zeta in T.
 specialize (T FD Room2 Test U2 Pay Bv Bg Rg H Wp).
 destruct (T mid At) as (dst & Run2 & Md).
 unfold lin3ya8_z_xu4_route.wordP in Md. rewrite word_sizeL in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 exact Md.
Qed.
End Short.
Local Open Scope Z_scope.
Local Opaque pK P0K Yq Z.pow lastTurnL.
Local Open Scope bool_scope.
Definition wordT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (2401*1021) 472 &&& overT k Q (75*1021-1) 11.
Section Num.
Variables (n:nat) (Q:Z).
Hypothesis K : (9<=level n)%nat.
Hypothesis T : turnT (level n) Q=true.
Theorem word_ok : wordT (level n) Q=true -> (first_dateO true (level n)<=lastTurnL (level n))%nat /\ twoWord n.
Proof.
 intro H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold wordT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (2401*1021) 472 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (75*1021-1) 11 ltac:(discriminate) ltac:(discriminate)) in B.
 pose proof (first_ok n Q K7 T F) as Fd. split;[exact Fd|].
 apply (line_two_word n K7 Fd P);revert A B P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia.
Qed.
Theorem pass_word : (level n mod 4=1)%nat -> wordT (level n) Q=true ->
 lin3xs6_z_x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) lin3f27_link.F1 (lin3xh4_pass.qeShort2 n) /\ (lin3x07_short.qeShort n<=lin3xh4_pass.qeShort2 n<=lin3x07_short.qeShort n+8)%nat.
Proof. intros K41 H. destruct (word_ok H) as (Fd & B). exact (conj (pass_wordF n K41 K Fd B) (lin3xh4_pass.size_short2 n)). Qed.
End Num.
End WidthS.
