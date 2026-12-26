(* lin3xh4_pass: the short merge as a STOP of the last turn: 352 < c <= 412, no condition on the parity of the last turn (from lin3x07_short, lin3x11_turn), and its numeric test shortT2 *)
From L3 Require lin3e134_tok lin3e221_blocks lin3e224_class lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3f27_link lin3h92_meter lin3h94_tail lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_tape lin3x07_site lin3x07_short lin3x28_full lin3x31_line lin3xh4_ser lin3xh4_ssite lin3xh4_strail lin3e308_factor lin3e134_tok lin3w08_flag lin3w48_c_y01g_num lin3w48_c_y01g_fast lin3w48_c_w11_tests.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
(* the lower edge of the short merge, 352 = 2400*11/75 in units of 4^PK/15; lin3v04_band.edge_low is the same step at 360 *)
Lemma edge_mid (a u z A:Z) : (1024<=a -> 0<=u<=a -> 0<=z ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 -> 11*a<75*(5*z+2) -> 352*(16*(a*a*a*a))<15*A)%Z.
Proof.
 intros Ha Hu Hz HA H. destruct (lin3v04_band.edge_pos a u z A Ha Hu Hz HA) as (P3 & P4 & P5 & P6 & P7). set (Y:=(5*z+2)%Z) in *.
 assert (H1:(a*a*a*(11*a+1)<=a*a*a*(75*Y))%Z) by (apply Z.mul_le_mono_nonneg_l;[exact P3|clear - H;lia]).
 replace (a*a*a*(11*a+1))%Z with (11*(a*a*a*a)+a*a*a)%Z in H1 by ring.
 replace (a*a*a*(75*Y))%Z with (75*(a*a*a*Y))%Z in H1 by ring.
 set (q3:=(a*a*a*Y)%Z) in *. set (q2:=(a*a*Y)%Z) in *. set (q1:=(a*Y)%Z) in *.
 set (d4:=(a*a*a*a)%Z) in *. set (d3:=(a*a*a)%Z) in *. clearbody q3 q2 q1 d4 d3. lia.
Qed.
Section Short.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition qeShort2 : nat := 3*PK ka+lin3xh4_strail.endPar (Nat.even u2)+u2*(PK ka+3)+S dd.
Definition twoShort2 : Prop :=
 lin3e221_blocks.enables ka jj dd /\ lin3e221_blocks.enables ka (jj+2) (S dd) /\
 (601*Yq ka (jj+2) (2+S dd)<=103*2^pK ka)%Z /\ (11*2^pK ka<75*Yq ka (jj+2) (2+S dd))%Z.
Lemma date_large : lin3h05_origin.first_dateO true ka<=QL -> lin3e224_class.largeExp ka jj dd.
Proof. exact (lin3v20_tail4.large_line true n QL). Qed.
Lemma short_bandO2 : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoShort2 -> lin3xh4_ssite.shortBandO2 n true QL.
Proof.
 intros K FD (_ & _ & Hi & Lo). unfold lin3xh4_ssite.shortBandO2. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Lo,Hi.
 split.
 - exact (edge_mid _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Lo).
 - exact (lin3v04_band.edge_high _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Hi).
Qed.
Lemma short_spec2 : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoShort2 ->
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
Theorem pass_shortF2 : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoShort2 ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 qeShort2.
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof (short_spec2 K FD B) as Test.
 destruct (lin3xh4_ssite.tail_shortO2 true n FbN QL Rr c FD Count Room2 Fit Test (short_bandO2 K FD B) Bs)
   as (v & g & rest & Rt & mid & Run & Pay & Bv & Bg & Rg & H & At & Wp).
 pose proof B as (_ & Two & _ & _).
 pose proof (proj2 (proj2 Test)) as NoPay.
 destruct (lin3xh4_ser.series_shortO2 true n QL v FD Room2 Two NoPay Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _) & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3xh4_strail.short_exitO2 true n FbN hh _ (S dd) v g rest Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
   ltac:(unfold lin3e227_relay.twoExtra;clear;lia) ltac:(clear - Sm;lia) U2 Bv Bg Rg Wp H At) as (dst & Run2 & Md).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 exact Md.
Qed.
(* the size: the old short size for an even last turn, one more for an odd one *)
Lemma size_short2 : lin3x07_short.qeShort n<=qeShort2<=lin3x07_short.qeShort n+8.
Proof. unfold lin3x07_short.qeShort,qeShort2,lin3xh4_strail.endPar. generalize (u2*(PK ka+3)). clear. intro. destruct (Nat.even u2);lia. Qed.
End Short.

Local Open Scope Z_scope.
Import lin3h92_meter lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop.
Local Opaque pK P0K Yq Z.pow lastTurnL.
Theorem line_two_short2 n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 601*(1021*y)<=103*2^pK k -> 11*2^pK k<75*(1021*y) ->
 twoShort2 n.
Proof.
 intros k Q y K FD Y A B. unfold twoShort2. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|]].
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+2) (2+S t)=1021^1*2^0*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^1*2^0) with 1021. split;[exact A|exact B].
Qed.
From L3 Require Import lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3w48_c_w11_tests lin3y01g_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
Local Open Scope bool_scope.
(* the numeric test of the stop: first LEVEL value, second the last turn.  No condition on the level mod 8.  352 < c <= 412 with c = 15*deficit/4^PK. *)
Definition shortT2 (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (601*1021) 103 &&& overT k Q (75*1021-1) 11.
Section Num.
Variables (n:nat) (Q:Z).
Hypothesis K : (9<=level n)%nat.
Hypothesis T : turnT (level n) Q=true.
Theorem short2_ok : shortT2 (level n) Q=true -> (first_dateO true (level n)<=lastTurnL (level n))%nat /\ twoShort2 n.
Proof.
 intro H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold shortT2 in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (601*1021) 103 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (75*1021-1) 11 ltac:(discriminate) ltac:(discriminate)) in B.
 pose proof (first_ok n Q K7 T F) as Fd. split;[exact Fd|].
 apply (line_two_short2 n K7 Fd P);revert A B P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia.
Qed.
Theorem pass_short2 : (level n mod 4=1)%nat -> shortT2 (level n) Q=true ->
 lin3x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) lin3f27_link.F1 (qeShort2 n) /\ (lin3x07_short.qeShort n<=qeShort2 n<=lin3x07_short.qeShort n+8)%nat.
Proof. intros K41 H. destruct (short2_ok H) as (Fd & B). exact (conj (pass_shortF2 n K41 K Fd B) (size_short2 n)). Qed.
End Num.
