From L3 Require lin3xu9_two lin3e134_tok lin3e221_blocks lin3e224_class lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3f27_link lin3h92_meter lin3h94_tail lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_tape lin3x07_site lin3x07_short lin3x28_full lin3x31_line lin3xh4_ser lin3xh4_ssite lin3xh4_strail lin3e308_factor lin3e134_tok lin3w08_flag lin3w48_c_y01g_num lin3w48_c_y01g_fast lin3w48_c_w11_tests.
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
From L3 Require lin3xh4_pass lin3w60_band lin3xu9_site lin3xu9_route lin3xt6_route lin3e709_walk lin3v20_room.
(* lin3xu9_line: THE LINE (1 mod 4), 352 < 15 A/X <= 511.17 (MergeTwo above the full child, and CrossTwo with the cascade), through the route law lin3xu9_two.any_drops at route_even true.
   No condition on the parity of the last turn.  Same front and same exit size as lin3xh4_pass (qeShort2), so the line's checkers take it where they take shortT2.  Numeric test: dropT. *)
Section Short.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition twoDrop : Prop :=
 lin3e221_blocks.enables ka jj dd /\ (19208*Yq ka (jj+2) (2+S dd)<=4091*2^pK ka)%Z /\ (11*2^pK ka<75*Yq ka (jj+2) (2+S dd))%Z.
Lemma date_large : lin3h05_origin.first_dateO true ka<=QL -> lin3e224_class.largeExp ka jj dd.
Proof. exact (lin3v20_tail4.large_line true n QL). Qed.
Lemma drop_bandL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoDrop -> lin3xu9_site.dropBandO n true QL.
Proof.
 intros K FD (_ & _ & Lo). unfold lin3xu9_site.dropBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Lo.
 exact (lin3xh4_pass.edge_mid _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Lo).
Qed.
Lemma drop_specL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoDrop -> lin3xu9_two.dropStop ka jj dd.
Proof.
 intros K FD Bd. pose proof (drop_bandL K FD Bd) as Lo352. destruct Bd as (A & Hi & Lo).
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e787_stop.crossing_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) as C. unfold lin3e308_gate.amount in C.
 destruct (Z_lt_le_dec (5*Yq ka (jj+2) (2+S dd)) (2^pK ka)) as [L|L];[left|right].
 - split;[|exact Lo352]. cbv beta iota zeta delta [lin3e787_stop.stopSpec]. split;[exact A|]. split;[exact (proj2 C L)|]. intro M.
   pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P. unfold lin3e308_gate.amount in P.
   assert (0<2^pK ka)%Z by (apply Z.pow_pos_nonneg;unfold pK;clear;lia). clear - P Lo H. lia.
 - split;[|exact Hi]. cbv beta iota zeta delta [lin3e787_stop.stopSpec]. split;[exact A|]. intro T. pose proof (proj1 C T) as Q. clear - Q L. lia.
Qed.
Lemma drop_sizeL Ev Lc : lin3xu9_route.dropsW (lin3xt6_route.route_even true n Ev Lc) (lin3h94_tail.turnsLeftO true (S n) hh) (S dd)=lin3xh4_pass.qeShort2 n.
Proof.
 unfold lin3xu9_route.dropsW,lin3xt6_route.route_even,lin3xh4_pass.qeShort2,lin3xh4_strail.endPar. cbn [lin3xt6_route.rt_w lin3xt6_route.rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
 rewrite Ev,Lc. change (S (S kk)) with hh. destruct (Nat.even (lin3h94_tail.turnsLeftO true (S n) hh)) eqn:E;cbn [xorb];ring_simplify;lia.
Qed.
Theorem pass_dropF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoDrop ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 (lin3xh4_pass.qeShort2 n).
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof (drop_specL K FD B) as Test.
 destruct (lin3xu9_two.any_line n FbN QL Rr c K FD Count Room2 Fit Test Bs)
   as (v & vs & g & p & rest & Rt & mid & Run & Pay & Bv & Rear & At).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 pose proof (lin3xu9_two.any_drops true n (lin3xt6_route.route_even true n Ev Lc) FbN QL v vs g p rest Rt Rr) as T. cbv zeta in T.
 specialize (T FD Room2 Test U2 Pay Bv Rear).
 destruct (T mid At) as (dst & Run2 & Md).
 unfold lin3xu9_route.dropsP in Md. rewrite drop_sizeL in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 exact Md.
Qed.
End Short.

Local Open Scope Z_scope.
Import lin3h92_meter lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop.
Local Opaque pK P0K Yq Z.pow lastTurnL.
Theorem line_two_drop n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 19208*(1021*y)<=4091*2^pK k -> 11*2^pK k<75*(1021*y) ->
 twoDrop n.
Proof.
 intros k Q y K FD Y A B. unfold twoDrop. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+2) (2+S t)=1021^1*2^0*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^1*2^0) with 1021. split;[exact A|exact B].
Qed.
From L3 Require Import lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3w48_c_w11_tests lin3y01g_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
Local Open Scope bool_scope.
(* the numeric test of the stop: first LEVEL value, second the last turn.  No condition on the level mod 8.  352 < c <= 511.17 with c = 15*deficit/4^PK. *)
Definition dropT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (19208*1021) 4091 &&& overT k Q (75*1021-1) 11.
Section Num.
Variables (n:nat) (Q:Z).
Hypothesis K : (9<=level n)%nat.
Hypothesis T : turnT (level n) Q=true.
Theorem drop_ok : dropT (level n) Q=true -> (first_dateO true (level n)<=lastTurnL (level n))%nat /\ twoDrop n.
Proof.
 intro H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold dropT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (19208*1021) 4091 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (75*1021-1) 11 ltac:(discriminate) ltac:(discriminate)) in B.
 pose proof (first_ok n Q K7 T F) as Fd. split;[exact Fd|].
 apply (line_two_drop n K7 Fd P);revert A B P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia.
Qed.
Theorem pass_drop : (level n mod 4=1)%nat -> dropT (level n) Q=true ->
 lin3x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) lin3f27_link.F1 (lin3xh4_pass.qeShort2 n) /\ (lin3x07_short.qeShort n<=lin3xh4_pass.qeShort2 n<=lin3x07_short.qeShort n+8)%nat.
Proof. intros K41 H. destruct (drop_ok H) as (Fd & B). exact (conj (pass_dropF n K41 K Fd B) (lin3xh4_pass.size_short2 n)). Qed.
End Num.
