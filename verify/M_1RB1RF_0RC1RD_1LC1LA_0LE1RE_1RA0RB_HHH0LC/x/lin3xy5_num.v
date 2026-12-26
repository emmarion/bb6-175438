From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e83_law lin3e92_inv lin3v04_band lin3w59_read.
From Coq Require Import List Arith ZArith Lia.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope Z_scope.
From L3 Require lin3e224_class lin3e525_relay lin3w60_band lin3v04_band lin3e699_guard lin3e699_bound lin3e699_space lin3e308_gate lin3e308_test lin3e308_factor lin3e134_tok lin3e368_origin lin3xu9_site lin3ya5_price lin3ya5_lift lin3e701_range lin3e35_kap lin3e787_stop lin3e699_pin.
From L3 Require lin3ya5_num lin3xw2_lift lin3xw2_room lin3e123_tg lin3e774_residue lin3e93_sweep lin3xw6b_cover lin3e92_crossz lin3xu9_site.
From L3 Require lin3xx5_rest lin3xx5_lift lin3xx5_core lin3xw2_num lin3xx5_num lin3h92_meter.
(* lin3xy5_num: THE SHORT WORD OF THE FOURTH MERGE IS DECIDED, WITH THE DATE AND THE MEASURED EXPONENT AS ARGUMENTS.  a = 2^pK.
   drop_at    : at any date (i, d) with the stop test MergeFour, amount m = 2^s * o, o odd, 2 pK / 5 <= s, and the band 11 a <= 75 N4 m, 5 N4 m < a:
                lin3xx5_lift.exactOK for the merge's deficit and the exact gap `produced` (lin3xx5_core.exact_core).  lin3xx5_num.drop_exact is the case of the ordinary origin.
   meas_formL : the line: measuredL k q = 1479 cqK 1021^(2q+6) 2^(78+16q).   v_bandL : its band gives pK <= 199 + 2k + 36q.
   drop_exactL: drop_at at the line's date (17+8(q+2), 2+2(q+2)), k >= 9.
   No level cap, no number width.  Not a statement that the machine never halts. *)
Local Notation N4 := (1021*256*1021).
Local Notation measuredL := lin3h92_meter.measuredL.
Local Transparent pK Yq lin3e35_kap.P0K.
Definition exactBand (a Y:Z) : Prop := 11*a<=75*Y /\ 5*Y<a.
Theorem drop_at b k i d m s o : (7<=k)%nat -> (7<=i)%nat -> lin3e224_class.largeExp k i d -> lin3e787_stop.stopSpec k i d lin3e787_stop.MergeFour ->
 lin3e308_gate.amount k i d=m -> m=2^s*o -> Z.odd o=true -> 0<=s -> 2*pK k/5<=s -> exactBand (2^pK k) (N4*m) ->
 lin3xx5_lift.exactOK k b (lin3e701_range.deficit k (i+6) (2+S (S d))) (lin3e222_pair.produced k i d).
Proof.
 intros K I7 LE Sp U Hm Od S0 Sv (Lo & Hi). pose proof Sp as (_ & M2 & E4 & En & _).
 pose proof (lin3e308_test.four_valid _ _ _ LE (i+6)%nat (S (S d)) ltac:(lia)) as V.
 destruct (lin3e308_factor.four_amounts k _ _ ltac:(lia) LE) as (_ & _ & A6 & _). rewrite U in A6.
 assert (E:expOK (i+6) (2+S (S d))) by (clear - V;red in V;unfold lin3e92_crossz.valOK,expOK in *;lia).
 pose proof (lin3xx5_rest.produced_form k i d ltac:(lia) LE (proj1 M2) E4) as PF. cbv zeta in PF. rewrite U in PF.
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S d)) ltac:(lia) ltac:(lia) E) as (z & Z0 & Zn & H3 & EX). cbv zeta in H3.
 change (Yq k (i+6) (2+S (S d))) with (lin3e308_gate.amount k (i+6) (S (S d))) in Z0. rewrite A6 in Z0.
 pose proof (lin3xx5_num.def_alg _ _ _ _ H3) as Hc. rewrite <-Z0 in Hc.
 pose proof (lin3xu9_site.cross_room k _ _ ltac:(lia) E En) as Top.
 set (a:=2^pK k) in *.
 pose proof (u_le k ltac:(lia)) as Hu. fold a in Hu.
 assert (Lo':11*a<75*(5*z+2)).
 { pose proof (lin3xw2_num.pow_three (pK k) ltac:(unfold pK;lia)) as M. fold a in M. rewrite <-Z0. clear - Lo M. assert (11*a<>75*(N4*m)) by (intro Q;apply M;clear - Q;lia). lia. }
 assert (Big2:1024<=a) by (pose proof (lin3xw2_num.scale_a k ltac:(lia));lia).
 assert (Bt:352*(16*(a*a*a*a))<15*lin3e701_range.deficit k (i+6) (2+S (S d))) by (exact (lin3ya5_num.edge_above a _ z _ Big2 Hu Zn H3 352 ltac:(lia) ltac:(clear - Lo';lia))).
 rewrite EX in Top. fold a in EX.
 pose proof (lin3ya5_lift.produced_sharp k i d ltac:(lia) M2 E4) as Wl.
 assert (M0:0<=m) by (clear - Lo Big2;lia).
 assert (Ex:lin3e774_residue.scale (lin3e35_kap.PK k)=16*(a*a*a*a)) by exact EX.
 assert (Bd:352*lin3e774_residue.scale (lin3e35_kap.PK k)<15*lin3e701_range.deficit k (i+6) (2+S (S d))<=480*lin3e774_residue.scale (lin3e35_kap.PK k)).
 { rewrite Ex. clear -Bt Top. lia. }
 clear Top Bt Lo' Z0 H3 A6 U V LE Sp En E4 M2.
 exact (lin3xx5_core.exact_core k b _ _ m s o K PF Hc Bd Wl Hm Od S0 Sv M0 Hi).
Qed.
Lemma meas_formL k q : let x:=Z.of_nat q in measuredL k q=(1479*lin3e83_law.cqK k*1021^(2*x+6))*2^(78+16*x).
Proof.
 intro x. unfold lin3h92_meter.measuredL,lin3e83_law.Yq. rewrite lin3e83_law.p2_pow. fold x.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46.
 change lin3e27_geo.lam2 with (2^16*1021^2).
 replace (Z.of_nat (q+2)) with (x+2) by (unfold x;lia).
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia.
 replace (2*x+6) with (2*(x+2)+2) by ring. replace (78+16*x) with (16*(x+2)+46) by ring.
 rewrite (Z.pow_add_r 1021 (2*(x+2)) 2) by lia. rewrite (Z.pow_add_r 2 (16*(x+2)) 46) by lia. ring.
Qed.
Lemma v_bandL k x : (3<=k)%nat -> 0<=x -> 2^pK k<=7*(N4*((1479*lin3e83_law.cqK k*1021^(2*x+6))*2^(78+16*x))) -> pK k<=199+2*Z.of_nat k+36*x.
Proof.
 intros K X0 M. pose proof (lin3xx5_core.v_band k x (90+16*x) K X0 eq_refl) as V.
 assert (E1:1021^(2*x+9)=1021^3*1021^(2*x+6)) by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
 assert (E2:2^(90+16*x)=2^12*2^(78+16*x)) by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
 assert (C0:0<=lin3e83_law.cqK k) by (unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (P1:0<=1021^(2*x+6)) by (apply Z.pow_nonneg;lia). assert (P2:0<=2^(78+16*x)) by (apply Z.pow_nonneg;lia).
 rewrite E1,E2 in V. set (g:=lin3e83_law.cqK k*1021^(2*x+6)*2^(78+16*x)).
 assert (G0:0<=g) by (unfold g;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];assumption).
 replace (1479*lin3e83_law.cqK k*(1021^3*1021^(2*x+6))*(2^12*2^(78+16*x))) with (1479*1021^3*2^12*g) in V by (unfold g;ring).
 replace (1479*lin3e83_law.cqK k*1021^(2*x+6)*2^(78+16*x)) with (1479*g) in M by (unfold g;ring).
 clear - V M G0. change (1021^3) with 1064332261 in V. change (2^12) with 4096 in V. assert (H:2^pK k<=7*(1479*1064332261*4096*g)) by lia. specialize (V H). lia.
Qed.
Theorem drop_exactL b k q : (9<=k)%nat -> let d:=(2+2*(q+2))%nat in lin3e224_class.largeExp k (17+8*(q+2)) d ->
 lin3e787_stop.stopSpec k (17+8*(q+2)) d lin3e787_stop.MergeFour -> exactBand (2^pK k) (N4*measuredL k q) ->
 lin3xx5_lift.exactOK k b (lin3e701_range.deficit k (17+8*(q+2)+6) (2+S (S d))) (lin3e222_pair.produced k (17+8*(q+2)) d).
Proof.
 intros K9 d LE Sp B. pose proof (meas_formL k q) as MF. cbv zeta in MF. pose proof B as (Lo & Hi).
 assert (A0:0<2^pK k) by (apply Z.pow_pos_nonneg;[reflexivity|unfold pK;clear;lia]).
 assert (VB:=v_bandL k (Z.of_nat q) ltac:(clear - K9;lia) ltac:(clear;lia) ltac:(rewrite <-MF;clear - Lo Hi A0;lia)).
 pose proof (lin3e92_crossz.pK_big k ltac:(clear - K9;lia)) as PB.
 refine (drop_at b k (17+8*(q+2))%nat d (measuredL k q) (78+16*Z.of_nat q) (1479*lin3e83_law.cqK k*1021^(2*Z.of_nat q+6)) ltac:(clear - K9;lia) ltac:(clear;lia) LE Sp (lin3h92_meter.meter_formulaL k (q+2)) _ (lin3xx5_core.odd_o k (2*Z.of_nat q+6) ltac:(clear;lia)) ltac:(clear;lia) _ B).
 - rewrite MF. ring.
 - apply Z.div_le_upper_bound;[lia|]. clear - VB PB K9. lia.
Qed.
