(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper
 e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e227_to_e335_child e239_to_e506_start
 e259_to_i38_budget e26_to_e485_digits e308_factor_to_test e30_to_e40_chk e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e38_to_e772_index
 e39_to_e365_tight e39_to_w08_pow e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e708_to_x04_series
 e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e774_to_e775_short e774_to_xu8_good e775_law_to_law e775_to_w45_switch e775_to_xu2_fall
 e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor exk_to_xt9_core f11_to_f80_f12_child
 f14_to_v04_gain f15_to_w59_price h92_to_x75_band h94_to_x28_fser m1_to_m2_reent v04_band_to_bsite v07_to_xb8_zeron v08_to_xs8_ladmarg v16_to_xt6_lser
 w45_to_w59_tail xd0_to_zg_restnum xd9_to_xv3_route xs8_to_xx5_walk xu9_to_ya5_route xv3_to_ya5_walk xw2_to_xw2_room.
From L3 Require lin3xw6b_core lin3xx5_rest.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation quadGap := lin3ya5_lift.quadGap.

Module lin3xw2_lift.
(* The gap of the fourth merge from above: gapTight = quadGap and 150 w <= 40961 X^2, X = 4^PK; produced_upper gives it for the produced gap.  The site itself takes the exact gap: lin3xx5_lift.base_exact. *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e525_tick
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok
 lin3e212_merge lin3e213_pair lin3e448_cross lin3e701_range lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget lin3e17_ret lin3d40_bridge
 lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base lin3e93_sweep lin3e775_clock
 lin3e775_finish lin3xh4_merge lin3xt9_core lin3e774_land lin3e775_base lin3e775_law lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu9_res lin3xu9_cast
 lin3xu9_mark lin3xu9_visit lin3xu9_price lin3ya5_price lin3e92_crossz lin3e221_blocks lin3e92_inv lin3xv3_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation produced := lin3e222_pair.produced.
Local Opaque KR lin3e570_row.rowIn.
Definition gapTight ka w : Prop := quadGap ka w /\ 150*Z.of_nat w<=40961*(scale (PK ka)*scale (PK ka)).
Theorem produced_upper ka i t : (3<=ka)%nat -> lin3e224_class.largeExp ka i t -> lin3e221_full.mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) -> enables ka (i+6) (S (S t)) ->
 valOKh ka (i+6) (2+S (S t)) -> 1048576<=2^lin3e83_law.pK ka -> 1000000*Z.of_nat (PK ka)<=scale (PK ka) ->
 150*Z.of_nat (produced ka i t)<=40961*(scale (PK ka)*scale (PK ka)).
Proof.
 intros K LE ((V & C) & Vh & _) (V4 & D4) E6 V6 Ha PX.
 pose proof (lin3e222_pair.computed_gap ka i t K (conj V C) (conj V4 D4)) as W. unfold lin3e222_guard.cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V. change (2+S t)%nat with (S (2+t)) in *.
 assert (X2:expOK (i+2) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (unfold expOK,valOK in *;lia).
 pose proof (lin3w58_rest.gap_sharp ka K) as GS. cbv zeta in GS.
 destruct (lin3e308_factor.four_amounts ka i t K LE) as (A2 & A4 & A6 & _).
 apply (proj1 (lin3e787_stop.crossing_amount ka (i+6) (S (S t)) K V6)) in E6. rewrite A6 in E6.
 destruct (lin3w58_rest.rem_price ka (i+2) (S (2+t)) K ltac:(lia) X2) as (_ & Q2). destruct (lin3w58_rest.rem_price ka (i+4) (S (2+t)) K ltac:(lia) X4) as (_ & Q4). cbv zeta in Q2,Q4.
 change (lin3e83_law.Yq ka (i+2) (S (2+t))) with (lin3e308_gate.amount ka (i+2) (S t)) in Q2. change (lin3e83_law.Yq ka (i+4) (S (2+t))) with (lin3e308_gate.amount ka (i+4) (S t)) in Q4.
 rewrite A2 in Q2. rewrite A4 in Q4.
 assert (Xa:scale (PK ka)=16*(2^lin3e83_law.pK ka*2^lin3e83_law.pK ka*2^lin3e83_law.pK ka*2^lin3e83_law.pK ka)).
 { unfold lin3e774_residue.scale. change 16 with (2^4). change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by (clear;lia). rewrite <-!Z.pow_add_r by (unfold lin3e83_law.pK;(clear;lia)). f_equal. unfold PK,lin3e83_law.pK. lia. }
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) in W by (unfold c;ring).
 fold (scale (PK ka)) in W,GS. set (X:=scale (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *. assert (P0:0<=P) by (unfold P;lia).
 set (m:=lin3e308_gate.amount ka i t) in *. set (a:=2^lin3e83_law.pK ka) in *. rewrite W. clear W.
 assert (a2:0<=a*a) by (apply Z.mul_nonneg_nonneg;lia). assert (a3:0<=a*a*a) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H3:a*a*a*(5*(1021*256*1021*m))<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:a*a*(5*(1021*256*1021*m))<=a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H4:a*a*a*1048576<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (a*a*a*(5*(1021*256*1021*m))) with (5*1021*256*1021*(a*a*a*m)) in H3 by ring. replace (a*a*(5*(1021*256*1021*m))) with (5*1021*256*1021*(a*a*m)) in H2 by ring.
 replace (a*a*a*(1021*m)) with (1021*(a*a*a*m)) in Q2 by ring. replace (a*a*(1021*m)) with (1021*(a*a*m)) in Q2 by ring.
 replace (a*a*a*(256*1021*m)) with (256*1021*(a*a*a*m)) in Q4 by ring. replace (a*a*(256*1021*m)) with (256*1021*(a*a*m)) in Q4 by ring.
 assert (Xx:32600*x<=X) by lia. assert (Yy:y<=X) by lia.
 assert (XB:1000000<=X) by lia.
 clear Q2 Q4 H2 H3 H4 E6 A2 A4 A6 Xa a2 a3 Ha.
 assert (M1:X*(32600*x)<=X*X) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M2:1000000*P*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;(clear - P PX X XB;lia)).
 assert (M3:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (X*(32600*x)) with (32600*(X*x)) in M1 by ring. replace (1000000*P*X) with (1000000*(P*X)) in M2 by ring.
 generalize dependent (X*X). generalize dependent (X*x). generalize dependent (P*X). intros. lia.
Qed.
End lin3xw2_lift.

Module lin3xw2_route.
(* the exit of the two frozen words with too little room, for any route lin3xt6_route.Route.
   rungW, rungP : the exit, KV, digit rt_x, residue 3. The laws are lin3xx5_route.rung_routem and rung_landm. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3xu9_route.
Local Open Scope nat_scope.
Local Notation lastSide := lin3e709_walk.lastSide.
Local Opaque trailIndex measured previousGaps.
Definition rungW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+4*PK (level n)+12+(if lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition rungP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (rungW RT u t) 3 e.
End lin3xw2_route.

Module lin3xx5_far.
(* The cells behind the stop's short word, exactly, and how close they can come to a rung cut.  Pure integers, no level.
   a = 2^pK, X = 16 a^4, m = the pair's amount = t0 o (t0 = 2^s, o odd), a = 8 t0 al (2^(s+3) divides a), Y6 = N4 m, 5 Y6 < a.
   rest_exact : 60 r = 61440 X^2 - 1920 X - 2400 a - 6400 u - 360 P - 1820 + 1021 B m (1025 - 33456000 X),  B = Bp a.
   far_cut    : for need = (128 U X^2 - 8)/3 + delta, d = need - r and any cut c L with 3 L = 8 t0 be - 1:
                |180 (d - c L) - 3 S - 60 c| >= 4 t0,  S = 6400 u + 360 P + 1660 + 60 delta  (2-adic: the odd part 3*1021*1025*o survives).
   far_zero   : |d| >= X once t0 >= 8 (the a^4-part of d is X G with G = 512 t0 (odd + 2 W)). *)
Import lin3xx5_rest.
Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Lemma abs_ge t q : 1<=Z.abs q -> Z.abs t<=Z.abs (t*q).
Proof. intro H. rewrite Z.abs_mul. assert (0<=Z.abs t) by lia. nia. Qed.
Lemma odd_ab k W n : n mod 2=1 -> 1<=Z.abs (n*(2*k+1)+2*W).
Proof. intro N. pose proof (Z.div_mod n 2 ltac:(lia)). rewrite N in H. lia. Qed.
Lemma bp_bound a : 1<=a -> 0<=Bp a<=40320*(a*a*a).
Proof.
 intro A. unfold Bp. assert (A2:1<=a*a) by nia. assert (A3:a*a<=a*a*a) by nia. assert (A4:a<=a*a) by nia. lia.
Qed.
Section Far.
Variables a X P u m t0 o j al U de w c r : Z.
Hypothesis HX : X=16*(a*a*a*a).
Hypothesis Hw : 60*w=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(u*X)-2400*a-6400*u-1164.
Hypothesis Hc : 15*c=Bp a*(N4*m)-480*a-1280*u-292.
Hypothesis Hr : 15*r=15*w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76).
Lemma rest_exact : 60*r=61440*(X*X)-1920*X-2400*a-6400*u-360*P-1820+1021*Bp a*m*(1025-33456000*X).
Proof.
 replace (60*r) with (4*(15*r)) by ring. rewrite Hr.
 replace (4*(15*w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76))) with (60*w-360*P-960-128*X*(15*c)+45056*(X*X)+304) by ring.
 rewrite Hw,Hc. ring.
Qed.
Hypothesis Hm : m=t0*o.
Hypothesis Ho : o=2*j+1.
Hypothesis Ha : a=8*t0*al.
Definition dN (need:Z) := need-r.
Hypothesis T0 : 0<=t0.
Theorem far_cut need L be cc : 3*need=128*U*(X*X)-8+3*de -> 3*L=8*t0*be-1 ->
 4*t0<=Z.abs (180*(dN need-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc).
Proof.
 intros Hn HL. pose proof rest_exact as RE. unfold dN.
 set (W:=-3*1021*1025*t0*o*80*al*(480*(a*a)+24*a-1)+3*1021*33456000*16*t0*o*Bp a*al*(a*a*a)+3*(2560*U-61440)*256*al*(a*a*a*a*a*a*a)
   +5760*16*al*(a*a*a)+7200*al-60*cc*be).
 assert (E:180*(need-r-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc=4*t0*(3*1021*1025*o+2*W)).
 { assert (E1:180*(need-r-cc*L)=60*(3*need)-3*(60*r)-60*cc*(3*L)) by ring. rewrite E1,Hn,HL,RE. clear E1.
   unfold W. clear -HX Hm Ha. rewrite HX,Hm. unfold Bp. rewrite Ha. ring. }
 rewrite E,Ho. replace (Z.abs (4*t0)) with (4*t0) in |- * by (symmetry;apply Z.abs_eq;(clear - T0; lia)).
 pose proof (abs_ge (4*t0) _ (odd_ab j W (3*1021*1025) eq_refl)) as A. rewrite Z.abs_eq in A by (clear - T0; lia). exact A.
Qed.
Hypothesis T8 : 8<=t0.
Hypothesis Al : 1<=al.
Hypothesis Hsz : 5*(N4*m)<a.
Hypothesis M0 : 0<=m.
Theorem far_zero need : 1024<=a -> 3*need=128*U*(X*X)-8+3*de -> 0<=U<=4 -> Z.abs (6400*u+360*P+1660+60*de)<=a ->
 X<=Z.abs (dN need).
Proof.
 intros AB Hn Hu Hs. pose proof rest_exact as RE. unfold dN.
 assert (A1:1<=a) by (rewrite Ha;clear -T8 Al;nia).
 set (W:=1021*20910000*t0*o*al*(480*(a*a)+24*a-1)+(320*U-7680)*al*(a*a*a)).
 set (G:=(2560*U-61440)*16*(a*a*a*a)+1021*33456000*Bp a*m).
 assert (EG:G=512*t0*(-1021*261375*o+2*W)).
 { unfold G,W. clear -Hm Ha. rewrite Hm. unfold Bp. replace (a*a*a*a) with (a*(a*a*a)) by ring. rewrite Ha. ring. }
 assert (GB:512*t0<=Z.abs G).
 { rewrite EG,Ho. pose proof (abs_ge (512*t0) _ (odd_ab j W (-1021*261375) eq_refl)) as A. rewrite Z.abs_eq in A by (clear - AB Al HX Ha Hc Hm Ho Hr Hw RE;lia). exact A. }
 assert (E:60*(need-r)=X*G-1021*1025*Bp a*m+1920*X+2400*a+(6400*u+360*P+1660+60*de)).
 { assert (E1:60*(need-r)=20*(3*need)-60*r) by ring. rewrite E1,Hn,RE. unfold G. clear -HX. rewrite HX. ring. }
 pose proof (bp_bound a A1) as B0.
 assert (Q1:Bp a*m<=40320*(a*a*a)*m) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Q2:(a*a*a)*(5*(N4*m))<=(a*a*a)*a) by (apply Z.mul_le_mono_nonneg_l;[clear -A1;nia|lia]).
 assert (Q3:0<=Bp a*m) by (apply Z.mul_nonneg_nonneg;lia).
 assert (X0:0<=X) by (rewrite HX;clear -A1;nia).
 assert (XG:X*(512*t0)<=X*Z.abs G) by (apply Z.mul_le_mono_nonneg_l;(clear - G GB X0;lia)).
 assert (X8:X*4096<=X*(512*t0)) by (apply Z.mul_le_mono_nonneg_l;(first [clear - T8 X0; lia | clear - X0; lia | clear - T8; lia | lia])).
 assert (Xa:2400*a+a<=X) by (rewrite HX;clear -AB;assert (a*1024<=a*(a*a*a)) by (apply Z.mul_le_mono_nonneg_l;nia);nia).
 assert (AX:Z.abs (X*G)=X*Z.abs G) by (rewrite Z.abs_mul;f_equal;apply Z.abs_eq;lia).
 replace (a*a*a*a) with ((a*a*a)*a) in HX by ring.
 replace (40320*(a*a*a)*m) with (40320*((a*a*a)*m)) in Q1 by ring.
 replace ((a*a*a)*(5*(N4*m))) with (5*N4*((a*a*a)*m)) in Q2 by ring.
 replace (1021*1025*Bp a*m) with (1021*1025*(Bp a*m)) in E by ring.
 clear -E Q1 Q2 Q3 XG X8 Xa AX HX Hs X0.
 generalize dependent (X*Z.abs G). generalize dependent (X*G). generalize dependent (Bp a*m). generalize dependent (a*a*a*m). intros. clear - AX E HX Hs Q1 Q2 Q3 X8 XG Xa;lia.
Qed.
End Far.
End lin3xx5_far.

Module lin3xx5_route.
(* The two frozen words with too little room, for any route, with rungRearm (lin3xx5_room.rungOKm, margin rungMarg). The exit is lin3xw2_route.rungP. *)
(* what stands behind the head: one gap, the short word on a rung of side b, the older word *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3xu9_route.
Local Open Scope nat_scope.
Local Notation olderRuns := lin3f01_enter.olderRuns.
Local Notation lastSide := lin3e709_walk.lastSide.
Local Opaque trailIndex measured previousGaps.
Definition rungRearm ka (b:bool) (g:N) rest (R Rr:list run) : Prop :=
 (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (2*PK ka+3) *> [S0]^^rest *> den Rr 0inf /\ lin3xx5_room.rungOKm ka b rest.
Theorem rung_routem o n (RT:Route o n) Fb h a t v g rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> rungRearm ka (lastSide (rt_f RT) u) g rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t v (trailRuns ([]++[g]) R) (lin3xw2_route.rungP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv (Bg & Rg & HR & Ro) RP RN.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3xx5_walk.rung_walkm (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v _ g rest G0 d0 X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bg Rg Ro RP D0)
   as (w & obj & len & e & Step & W & M & Eq). rewrite RN in M.
 exists obj,len,e. split;[exact Step|]. split.
 - unfold lin3xw2_route.rungP,lin3xw2_route.rungW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+4*PK ka+12+(if lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Theorem rung_landm o n (RT:Route o n) Fb Q v g rest G0 R Rr :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S (S (S k))) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeFour -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> rungRearm ka (lastSide (rt_f RT) u) g rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a (S (S d)) v (trailRuns ([]++[g]) R) (lin3xw2_route.rungP RT u (S (S d))) Rr.
Proof.
 intros ka k j d h a u L Room2 Test U4 Pay Bv Rear RP RN. pose proof Test as (_ & _ & _ & En & NoPay).
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line o n Q L) (j+6) (S (S d)) ltac:(clear;lia)) as V2.
 destruct (lin3x07_fser.series_liftO o n Q v L Room2 En NoPay V2 Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
 cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
 pose proof (count_smallO o n) as Cs. fold ka in Cs.
 exact (rung_routem o n RT Fb h a (S (S d)) v g rest G0 R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear RP RN).
Qed.
End lin3xx5_route.

Module lin3xx5_quad.
(* What stands behind the stop when the short word has too little room, under rungOKm (rearAnym), and the landing of the route there (quad_land_anym). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3xu9_route.
Local Open Scope nat_scope.
Local Notation olderRuns := lin3f01_enter.olderRuns.
Local Notation sideR := lin3ya5_route.sideR.
Local Notation quadP := lin3ya5_route.quadP.
Local Opaque trailIndex measured previousGaps.
Definition rearAnym ka (b:bool) (vs:list N) (g:N) p rest (R Rr:list run) : Prop :=
 lin3ya5_lift.dropsRearB ka b vs g p rest R Rr \/ (vs=[] /\ p=2*PK ka+2 /\ lin3xx5_route.rungRearm ka b g rest R Rr).
Theorem quad_land_anym o n (RT:Route o n) Fb Q v vs g p rest G0 R Rr :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S (S (S k))) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeFour -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> rearAnym ka (sideR RT u) vs g p rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a (S (S d)) v (trailRuns (vs++[g]) R) (quadP RT u (S (S d))) Rr.
Proof.
 intros ka k j d h a u L Room2 Test U4 Pay Bv [Rear|(-> & _ & Rear)] RP RN.
 - exact (lin3ya5_route.quad_land o n RT Fb Q v vs g p rest G0 R Rr L Room2 Test U4 Pay Bv Rear RP RN).
 - exact (lin3xx5_route.rung_landm o n RT Fb Q v g rest G0 R Rr L Room2 Test U4 Pay Bv Rear RP RN).
Qed.
End lin3xx5_quad.

Module lin3xx5_lift.
(* The fourth merge's shorter child with the exact gap. The hypothesis is on the exact pair (c, w) of deficit and gap.
   pay_rung : the word on a rung with the margin rungMarg (lin3xx5_room.rungOKm).   pay_bill : the word paid from side b, from billN (no band on c).
   base_exact : exactOK b c w for the merge's deficit c and any gap w (gapTight): the drop ends, the rear is lin3xx5_quad.rearAnym. *)
(* The gap behind the merge, exactly: X = 4^PK, c = the merge's deficit, w = the gap; 15 E = 480 X c - 11264 X^2 - 76 is the short word's even value (lin3xu3_num.even_form at the lowest start).
   billN : E + 8 LpN b + 12 + 4^P0K <= w: the word is paid from side b (lin3ya5_price.billB at n = P).
   rungNx: r = w - 16 - 6 PK - E is on a rung of the ladder with margin rungMarg (lin3xx5_room.rungNm).
   exactOK: 352 X < 15 c <= 480 X and: lin3ya5_lift.sideBand, or billN, or rungNx. *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e525_tick
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok
 lin3e212_merge lin3e213_pair lin3e448_cross lin3e701_range lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget lin3e17_ret lin3d40_bridge
 lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base lin3e93_sweep lin3e775_clock
 lin3e775_finish lin3xh4_merge lin3xt9_core lin3e774_land lin3e775_base lin3e775_law lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu9_res lin3xu9_cast
 lin3xu9_mark lin3xu9_visit lin3xu9_price lin3ya5_price lin3e92_crossz lin3e221_blocks lin3e92_inv lin3xv3_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation sideBand := lin3ya5_lift.sideBand.
Local Notation gapTight := lin3xw2_lift.gapTight.
Local Opaque KR lin3e570_row.rowIn.
Definition rungN15 ka c w (r:Z) : Prop := let X:=scale (PK ka) in 15*r=15*Z.of_nat w-15*(6*Z.of_nat (PK ka)+16)-(480*(X*c)-11264*(X*X)-76).
Definition rungNx ka b c w : Prop := exists r,rungN15 ka c w r /\ 0<=r /\ lin3xx5_room.rungNm ka b r.
Definition billN ka (b:bool) c (w:nat) : Prop := let X:=scale (PK ka) in
 480*(X*c)-11264*(X*X)-76+40*(16*lin3xw2_room.unitB b*(X*X)-1)+15*(12+p4 (P0K ka))<=15*Z.of_nat w.
Definition exactOK ka b c w : Prop := let X:=scale (PK ka) in 352*X<15*c<=480*X /\ (15*c<sideTop b*X \/ 472*X<15*c \/ billN ka b c w \/ rungNx ka b c w).
Definition dropEndAnym ka b := lin3xu9_lift.dropEndG (lin3xx5_quad.rearAnym ka b) ka.
Theorem pay_rung ka b x w : (3<=ka)%nat -> 24*scale (PK ka)<chargeAt (PK ka) x -> 15*chargeAt (PK ka) x<=472*scale (PK ka) -> rungNx ka b (chargeAt (PK ka) x) w -> gapTight ka w ->
 forall ws q n T v i m,fallsTo (PK ka) 0 x ws q n T v -> -T<=8*scale (PK ka) -> bill q n T true (T+scale (S q)) i m ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ (q+n+2=2*PK ka+2 /\ lin3xx5_room.rungOKm ka b (Z.to_nat (Z.of_nat w-4-shortCost q n T)))%nat.
Proof.
 intros K Lo Hi (r & Er & R0 & Rn) ((W & Wh & W4) & Wu) ws q n T v i m Fl T8 Bi. set (P:=PK ka) in *. pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (scale_pos P) as Xp. destruct (fall_top P x ws q n T v ltac:(lia) Lo Fl) as (-> & ET & ->).
 pose proof (lin3v08_short.short_cost_form P T (lin3e39_sz.chP ka K)) as SF. pose proof (even_form P P T ltac:(lia)) as Ef. pose proof (even_mod4 P P T) as Em. pose proof (cost_pos _ _ _ _ _ Bi) as Sc.
 set (sc:=shortCost P P T) in *. set (E:=shortE P P T) in *.
 assert (Ex:15*E=480*(scale P*chargeAt P x)-11520*(scale P*scale P)+256*(scale P*scale P)-76) by (rewrite Ef,ET;ring).
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)).
 assert (Rr:r=Z.of_nat w-4-sc) by (unfold rungN15 in Er;cbv zeta in Er;fold P in Er;clear - Er Ex SF;lia). subst r.
 assert (Sc2:sc<=Z.of_nat w-4) by lia.
 assert (M4:(rest mod 4=3)%nat).
 { apply Nat2Z.inj. rewrite Nat2Z.inj_mod. unfold rest. rewrite Z2Nat.id by lia. change (Z.of_nat 4) with 4. change (Z.of_nat 3) with 3.
   pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D1. rewrite W4 in D1. pose proof (Z.div_mod E 4 ltac:(lia)) as D2. rewrite Em in D2.
   pose proof (lin3f14_gap.scale_four ka K) as P4. fold P in P4. pose proof (Nat.div_mod_eq P 4) as D3. rewrite P4 in D3. clear - SF D1 D2 D3. lia. }
 split;[lia|]. split;[lia|]. split;[exact M4|unfold rest;rewrite Z2Nat.id by lia;exact Rn].
Qed.
Theorem pay_bill ka b x w : (3<=ka)%nat -> 24*scale (PK ka)<chargeAt (PK ka) x -> billN ka b (chargeAt (PK ka) x) w -> quadGap ka w ->
 forall ws q n T v i m,fallsTo (PK ka) 0 x ws q n T v -> -T<=8*scale (PK ka) -> bill q n T true (T+scale (S q)) i m ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ wordPriceB ka b (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros K Lo Bn (W & Wh & W4) ws q n T v i m Fl T8 Bi. destruct (lin3xu9_lift.size_nums ka K) as (Big & _ & _ & Y & _). set (P:=PK ka) in *.
 pose proof (scale_pos P) as Xp. destruct (fall_top P x ws q n T v ltac:(lia) Lo Fl) as (-> & ET & ->).
 refine (payB_of_bill ka b P P T i m w ltac:(lia) ltac:(lia) Bi _ Y Wh W4).
   pose proof (even_form P P T ltac:(lia)) as Ef.
   unfold billB. cbv zeta.
   set (L:=Z.of_N (LpN (if b then P+P+2-1 else P+P+2)%nat)).
   assert (HL:3*L=(if b then 16 else 64)*(scale P*scale P)-1).
   { unfold L. rewrite LpN_Z. fold (scale (S (if b then P+P+2-1 else P+P+2)%nat)). destruct b.
     - replace (S (P+P+2-1)) with (2+(P+P))%nat by (clear - Big; lia). rewrite !scale_add. change (scale 2) with 16. lia.
     - replace (S (P+P+2)) with (3+(P+P))%nat by lia. rewrite !scale_add. change (scale 3) with 64. lia. }
   unfold billN in Bn. cbv zeta in Bn. fold P in Bn. rewrite ET in Ef|-*. unfold lin3xw2_room.unitB in Bn.
   set (XX:=scale P*scale P) in *.
   assert (Ex:15*shortE P P (24*scale P-chargeAt P x)=480*(scale P*chargeAt P x)-11520*XX+256*XX-76) by (rewrite Ef;unfold XX;ring).
   clear Ef. destruct b;cbv iota in HL,Bn;(clear - Bn Ex HL; lia).
Qed.
Theorem base_exact ka b i t : (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 forall l w R,gapTight ka w -> exactOK ka b (deficit ka i (2+t)) w ->
 exists j,(j<=1)%nat /\ dropEndAnym ka b j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data l w R W (Bd & Cs).
 assert (Sd:sideBand b (scale (PK ka)) (deficit ka i (2+t)) \/ (sideTop b*scale (PK ka)<=15*deficit ka i (2+t)<=472*scale (PK ka) /\ (billN ka b (deficit ka i (2+t)) w \/ rungNx ka b (deficit ka i (2+t)) w))).
 { destruct (Z_lt_le_dec (15*deficit ka i (2+t)) (sideTop b*scale (PK ka))) as [S|S];[left;split;[exact Bd|left;exact S]|].
   destruct (Z_lt_le_dec (472*scale (PK ka)) (15*deficit ka i (2+t))) as [S2|S2];[left;split;[exact Bd|right;exact S2]|].
   right. split;[lia|]. destruct Cs as [C|[C|C]];[lia|lia|exact C]. }
 destruct Sd as [Sd|(Rg & Cs2)].
 { destruct (lin3ya5_lift.base_dropsB ka b i t K V Data Sd l w R (proj1 W)) as (j & J & hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & A4 & A5).
   exists j. split;[exact J|]. exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. exact (conj A1 (conj A2 (conj A3 (conj (or_introl A4) A5)))). }
   assert (Pos:0<scale (PK ka)) by apply scale_pos. assert (Lo:24*scale (PK ka)<deficit ka i (2+t)) by (unfold sideTop in Rg;destruct b;lia). destruct (lin3xu9_lift.size_nums ka K) as (Big & _).
 assert (St:onStrip (PK ka) 0 (remT ka i (2+t))).
 { destruct (lin3xu9_lift.strip_two (PK ka) (remT ka i (2+t)) ltac:(lia) Bd) as (j & J & St & J0). destruct j as [|j];[exact St|exfalso]. destruct St as (St & _). unfold lowStart in St. cbn [raise] in St. replace (S (PK ka-1)) with (PK ka) in St by lia. rewrite scaleS in St.
   change (24*scale (PK ka)-chargeAt (PK ka) (remT ka i (2+t))) with (24*scale (PK ka)-deficit ka i (2+t)) in St. pose proof (raise_nonneg j (PK ka-1)). lia. }
 pose proof (fun Pr=>lin3xu9_lift.base_ends Pr ka i t 0 w K V Data ltac:(lia) St (proj2 Bd) (lin3ya5_lift.quad_size ka w K (proj1 W))) as Go. exists 0%nat. split;[lia|].
 destruct Cs2 as [Bn|Rn].
 - destruct (Go (wordPriceB ka b) (pay_bill ka b _ w K Lo Bn (proj1 W)) l R) as (hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & A4 & A5).
   exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. exact (conj A1 (conj A2 (conj A3 (conj (or_introl A4) A5)))).
 - destruct (Go (fun p rest=>p=2*PK ka+2 /\ lin3xx5_room.rungOKm ka b rest)%nat (pay_rung ka b _ w K Lo (proj2 Rg) Rn W) l R) as (hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & (_ & _ & _ & G1 & G2 & Dn & Pp & Ro) & A5).
   exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. destruct vs;[|discriminate]. split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[|exact A5]. right. split;[reflexivity|]. split;[exact Pp|].
   unfold lin3xx5_route.rungRearm. split;[exact G1|]. split;[exact G2|]. split;[|exact Ro]. rewrite Dn,Pp. replace (S (2*PK ka+2)) with (2*PK ka+3)%nat by lia. reflexivity.
Qed.
End lin3xx5_lift.

Module lin3xx5_core.
(* The exact gap decides the short word.  a = 2^pK, X = 4^PK = 16 a^4, m = the pair's amount = 2^s o (o odd), Y6 = N4 m, c the merge's deficit, w the gap.
   exact_core : from the closed forms (lin3xx5_rest.produced_form, the deficit's form) and 2^(2 pK / 5) <= 2^s, 5 Y6 < 2^pK:
                lin3xx5_lift.exactOK: the side band of lin3ya5_lift, or the word is paid (billN), or the word lies on a rung with margin rungMarg (rungNx).
                d = need - rest: |d| >= X (lin3xx5_far.far_zero), and d stays (4 2^s - 3|S| - 60 c)/180 away from every cut c LpN w (far_cut).
   exp_poly, meas_form (measured = 1479 cqK 1021^(2q+7) 2^(82+16q)), odd_o, v_band: the numbers for the instances. *)
(* the pair's amount as c 2^v *)
Import lin3b1_jump lin3xx5_rest lin3xx5_far lin3xx5_room lin3xx5_lift.
Local Open Scope Z_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation measured := lin3e699_pin.measured.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation scale := lin3e774_residue.scale.
Local Notation PK := lin3e35_kap.PK.
Local Notation P0K := lin3e35_kap.P0K.
Local Notation N4 := (1021*256*1021).
Lemma w_form k : let x:=Z.of_nat (lastTurn k) in
 1021*256*1021*measured k (lastTurn k)=(1479*lin3e83_law.cqK k*1021^(2*x+9))*2^(90+16*x).
Proof.
 intro x. unfold lin3e699_pin.measured,lin3e83_law.Yq. rewrite lin3e83_law.p2_pow. fold x.
 change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50.
 change lin3e27_geo.lam2 with (2^16*1021^2).
 replace (Z.of_nat (lastTurn k+2)) with (x+2) by (unfold x;lia).
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia.
 replace (2*x+9) with (2*(x+2)+5) by ring. replace (90+16*x) with (16*(x+2)+58) by ring.
 rewrite (Z.pow_add_r 1021 (2*(x+2)) 5) by lia. rewrite (Z.pow_add_r 2 (16*(x+2)) 58) by lia.
 assert (E1:1021^5=1021*1021*1021^3) by reflexivity. assert (E2:2^58=256*2^50) by reflexivity. rewrite E1,E2. ring.
Qed.
(* exponential beats the eighth power *)
Lemma exp_poly n : 640<=n -> 2^38*n^8<=2^(2*n/5).
Proof.
 intro N. set (x:=Z.to_nat (n/10)).
 assert (Xe:Z.of_nat x=n/10) by (unfold x;rewrite Z2Nat.id;[reflexivity|apply Z.div_pos;lia]).
 pose proof (Z.div_mod n 10 ltac:(lia)) as D. pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as Mb.
 assert (X64:(64<=x)%nat) by lia.
 pose proof (lin3e123_tg.pow4_grow x X64) as G. rewrite lin3e93_sweep.p4_eq in G. change (2^43) with 8796093022208 in G.
 assert (E4:4^Z.of_nat x*4^Z.of_nat x=2^(4*Z.of_nat x)).
 { rewrite <-Z.pow_add_r by (clear - Mb X64 x; lia). change 4 with (2^2) at 1 2. rewrite <-Z.pow_mul_r by lia. f_equal. lia. }
 assert (M:2^(4*Z.of_nat x)<=2^(2*n/5)) by (apply Z.pow_le_mono_r;[lia|];apply Z.div_le_lower_bound;lia).
 set (y:=Z.of_nat x+2) in *.
 assert (Y0:0<=y^4) by (apply Z.pow_nonneg;(clear - Mb N X64 Xe x y;lia)).
 assert (Sq:(8796093022208*y^4)*(8796093022208*y^4)<=(2*4^Z.of_nat x)*(2*4^Z.of_nat x)) by (apply Z.mul_le_mono_nonneg;lia).
 assert (Ny:n<=10*y) by (clear - Mb N X64 Xe x y;lia).
 assert (N8:n^8<=(10*y)^8) by (apply Z.pow_le_mono_l;lia).
 replace ((10*y)^8) with (100000000*(y^4*y^4)) in N8 by ring.
 replace ((8796093022208*y^4)*(8796093022208*y^4)) with (77371252455336267181195264*(y^4*y^4)) in Sq by ring.
 replace ((2*4^Z.of_nat x)*(2*4^Z.of_nat x)) with (4*(4^Z.of_nat x*4^Z.of_nat x)) in Sq by ring. rewrite E4 in Sq.
 change (2^38) with 274877906944. (clear - M Mb N N8 Sq x y; lia).
Qed.
(* the measured amount, 2-adically *)
Lemma meas_form k q : let x:=Z.of_nat q in measured k q=(1479*lin3e83_law.cqK k*1021^(2*x+7))*2^(82+16*x).
Proof.
 intro x. unfold lin3e699_pin.measured,lin3e83_law.Yq. rewrite lin3e83_law.p2_pow. fold x.
 change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50.
 change lin3e27_geo.lam2 with (2^16*1021^2).
 replace (Z.of_nat (q+2)) with (x+2) by (unfold x;rewrite Nat2Z.inj_add;reflexivity).
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia.
 replace (2*x+7) with (2*(x+2)+3) by ring. replace (82+16*x) with (16*(x+2)+50) by ring.
 rewrite (Z.pow_add_r 1021 (2*(x+2)) 3) by lia. rewrite (Z.pow_add_r 2 (16*(x+2)) 50) by lia. ring.
Qed.
Lemma odd_o k e : 0<e -> Z.odd (1479*lin3e83_law.cqK k*1021^e)=true.
Proof.
 intro E. rewrite !Z.odd_mul. rewrite Z.odd_pow by lia.
 unfold lin3e83_law.cqK,lin3e83_law.uK. destruct k as [|k].
 - reflexivity.
 - replace (4^Z.of_nat (S k)) with (2*(2*4^Z.of_nat k)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   replace (87+30*(2*(2*4^Z.of_nat k))) with (1+2*(43+60*4^Z.of_nat k)) by ring. rewrite Z.odd_add_mul_2. reflexivity.
Qed.
(* the band 2^pK <= 7 Y6 bounds the 2-adic valuation from below *)
Lemma v_band k x v : (3<=k)%nat -> 0<=x -> v=90+16*x -> 2^pK k<=7*((1479*lin3e83_law.cqK k*1021^(2*x+9))*2^v) -> pK k<=109+2*Z.of_nat k+20*x+v.
Proof.
 intros K X0 Ev M.
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. clear - H;lia. }
 assert (B2:1021^(2*x+9)<=2^(20*x+90)).
 { replace (20*x+90) with (10*(2*x+9)) by ring. rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (P1:0<1021^(2*x+9)) by (apply Z.pow_pos_nonneg;lia).
 assert (P2:0<lin3e83_law.cqK k) by (unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (P3:0<2^v) by (apply Z.pow_pos_nonneg;lia).
 assert (B3:7*((1479*lin3e83_law.cqK k*1021^(2*x+9))*2^v)<=2^14*2^(2*Z.of_nat k+5)*2^(20*x+90)*2^v).
 { pose proof (lin3xw6b_core.mle (lin3e83_law.cqK k) (2^(2*Z.of_nat k+5)) (1021^(2*x+9)) ltac:(lia) B1).
   pose proof (lin3xw6b_core.mle (1021^(2*x+9)) (2^(20*x+90)) (2^(2*Z.of_nat k+5)) ltac:(apply Z.pow_nonneg;lia) B2).
   assert (0<=2^(2*Z.of_nat k+5)*2^(20*x+90)) by (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (7*(1479*lin3e83_law.cqK k*1021^(2*x+9))<=2^14*2^(2*Z.of_nat k+5)*2^(20*x+90)) by (change (2^14) with 16384;lia).
   replace (7*((1479*lin3e83_law.cqK k*1021^(2*x+9))*2^v)) with ((7*(1479*lin3e83_law.cqK k*1021^(2*x+9)))*2^v) by ring.
   apply lin3xw6b_core.mle;lia. }
 rewrite <-!Z.pow_add_r in B3 by (clear - Ev K X0;lia).
 assert (2^pK k<=2^(14+(2*Z.of_nat k+5)+(20*x+90)+v)) by lia.
 apply Z.pow_le_mono_r_iff in H;[(clear - H;lia)|(clear;lia)|(clear - Ev K X0;lia)].
Qed.
Lemma X_a ka : scale (PK ka)=16*(2^pK ka*2^pK ka*2^pK ka*2^pK ka).
Proof.
 unfold lin3e774_residue.scale. change 16 with (2^4). change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
 assert (0<=pK ka) by (unfold lin3e83_law.pK;lia). rewrite <-!Z.pow_add_r by lia. f_equal. unfold PK,lin3e83_law.pK. lia.
Qed.
Lemma p0_a ka : p4 (P0K ka)=2^pK ka*2^pK ka.
Proof. rewrite lin3e93_sweep.p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by (unfold lin3e83_law.pK;lia). f_equal. unfold lin3e83_law.pK. lia. Qed.
Lemma marg_poly ka : 16<=pK ka -> rungMarg ka<=2^31*pK ka^8.
Proof.
 intro H. unfold rungMarg,lin3e707_train.ceiling. assert (E:Z.of_nat ((4*P0K ka+16)^2)=(4*pK ka+16)^2) by (unfold lin3e83_law.pK;rewrite Nat2Z.inj_pow;f_equal;lia).
 rewrite E. assert (B:(4*pK ka+16)^2+2<=32*pK ka^2) by nia.
 assert (B4:((4*pK ka+16)^2+2)^4<=(32*pK ka^2)^4) by (apply Z.pow_le_mono_l;nia).
 replace ((32*pK ka^2)^4) with (1048576*pK ka^8) in B4 by ring. (clear - B4; lia).
Qed.
Theorem exact_core ka b c (w:nat) m s o : (6<=ka)%nat -> let a:=2^pK ka in let X:=scale (PK ka) in
 60*Z.of_nat w=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(lin3e83_law.uK ka*X)-2400*a-6400*lin3e83_law.uK ka-1164 ->
 15*c=Bp a*(N4*m)-480*a-1280*lin3e83_law.uK ka-292 ->
 352*X<15*c<=480*X -> 4096*(X*X)<=15*Z.of_nat w ->
 m=2^s*o -> Z.odd o=true -> 0<=s -> 2*pK ka/5<=s -> 0<=m -> 5*(N4*m)<a ->
 exactOK ka b c w.
Proof.
 intros K a X Hw Hc (Lo & Hi) Wl Hm Od S0 Sv M0 Hsz.
 assert (HX:X=16*(a*a*a*a)) by apply X_a. pose proof (p0_a ka) as P0. fold a in P0.
 assert (Pe:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,lin3e83_law.pK;lia).
 pose proof (lin3e92_crossz.uK_l ka ltac:(lia)) as U1. pose proof (lin3e92_crossz.pK_l ka) as Pl.
 assert (U7:4^6<=lin3e83_law.uK ka) by (unfold lin3e83_law.uK;apply Z.pow_le_mono_r;lia). change (4^6) with 4096 in U7.
 assert (PB:31399<=pK ka) by lia.
 assert (EP:2^38*pK ka^8<=2^s).
 { pose proof (exp_poly (pK ka) ltac:(lia)) as G. assert (2^(2*pK ka/5)<=2^s) by (apply Z.pow_le_mono_r;lia). lia. }
 assert (MP:rungMarg ka<=2^31*pK ka^8) by (apply marg_poly;lia).
 assert (Pp:0<=pK ka^8) by (apply Z.pow_nonneg;lia).
 assert (Pq:pK ka<=pK ka^8).
 { clear -PB. replace (pK ka^8) with (pK ka*pK ka^7) by ring. assert (0<pK ka^7) by (apply Z.pow_pos_nonneg;lia). nia. }
 assert (T0:0<2^s) by (apply Z.pow_pos_nonneg;(clear - S0;lia)).
 assert (O1:1<=o).
 { destruct (Z_lt_le_dec o 1) as [Q|Q];[|exact Q]. exfalso. assert (o<=0) by lia.
   assert (o=0 \/ o<0) as [->|Q2] by lia;[discriminate|]. assert (2^s*o<0) by (clear -T0 Q2;nia). lia. }
 assert (Sp:s+30<pK ka).
 { assert (A1:2^s*2^30<=5*(N4*m)) by (rewrite Hm;clear -T0 O1;nia). rewrite <-Z.pow_add_r in A1 by (clear - S0;lia).
   apply (Z.pow_lt_mono_r_iff 2);[(clear;lia)|unfold lin3e83_law.pK;(clear;lia)|]. fold a. lia. }
 set (al:=2^(pK ka-s-3)).
 assert (Ha:a=8*2^s*al).
 { unfold a,al. change 8 with (2^3). rewrite <-!Z.pow_add_r by (clear - S0 Sp;lia). f_equal. ring. }
 assert (Al:1<=al) by (unfold al;assert (2^0<=2^(pK ka-s-3)) by (apply Z.pow_le_mono_r;(clear - Sp;lia));(clear - H;lia)).
 assert (T8:8<=2^s) by (assert (2^3<=2^s) by (apply Z.pow_le_mono_r;(clear - PB Pl Sp Sv;lia));(clear - H;lia)).
 destruct (Z.odd_spec o) as [Ho _]. destruct (Ho Od) as (j & Hoj). clear Ho.
 assert (T10:1024<=2^s) by (assert (2^10<=2^s) by (apply Z.pow_le_mono_r;(clear - PB Pl Sp Sv;lia));(clear - H;lia)).
 assert (Ab:1024<=a) by (rewrite Ha;clear -T10 Al;nia).
 assert (SA:2^s<=a) by (rewrite Ha;clear -T8 Al;nia).
 unfold exactOK. cbv zeta. fold X. split;[lia|].
 destruct (Z_lt_le_dec (15*c) (lin3ya5_price.sideTop b*X)) as [Sd|Sd];[left;exact Sd|]. right.
 destruct (Z_lt_le_dec (472*X) (15*c)) as [Sd2|Sd2];[left;exact Sd2|]. right.
 set (P:=Z.of_nat (PK ka)) in *.
 set (E:=lin3e775_walk.shortE (PK ka) (PK ka) (24*X-c)).
 pose proof (lin3xv3_price.even_form (PK ka) (PK ka) (24*X-c) ltac:(unfold PK;(clear - PB Sp;lia))) as Ef. fold E in Ef. fold X in Ef.
 replace (X*(24*X-c)) with (24*(X*X)-X*c) in Ef by ring.
 set (r:=Z.of_nat w-16-6*P-E).
 assert (Hr:15*r=15*Z.of_nat w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76)) by (unfold r;(clear - E Ef P PB Sp X;lia)).
 destruct (need_form ka b ltac:(lia)) as (de & Nn & HL & Db). cbv zeta in Nn,HL. change (4^Z.of_nat (PK ka)) with X in HL. fold P in Db.
 set (Lt:=Z.of_N (LpN (lin3xw2_room.topB b (2*PK ka+2)))) in *.
 set (nd:=Z.of_N (lin3xw2_room.needB b (2*PK ka+2))) in *.
 set (U:=lin3xw2_room.unitB b) in *.
 assert (Hu:U=1 \/ U=4) by (unfold U,lin3xw2_room.unitB;destruct b;auto).
 assert (Hn:3*nd=128*U*(X*X)-8+3*de) by (clear -Nn HL;lia).
 set (S:=6400*lin3e83_law.uK ka+360*P+1660+60*de).
 assert (SB:Z.abs S<=2^15*pK ka) by (unfold S;clear -Db U1 Pl Pe PB;lia).
 assert (Big:180*(rungMarg ka+3)+3*Z.abs S+480<=4*2^s) by (clear -SB EP MP Pq Pp PB;lia).
 assert (Sa:Z.abs S<=a).
 { clear -SA SB EP Pq PB Pp. lia. }
 pose proof (far_zero a X P (lin3e83_law.uK ka) m (2^s) o j al U de (Z.of_nat w) c r HX Hw Hc Hr Hm Hoj Ha T8 Al Hsz M0 nd Ab Hn ltac:((clear - Hu PB Sp U; lia)) Sa) as FZ.
 pose proof (far_cut a X P (lin3e83_law.uK ka) m (2^s) o j al U de (Z.of_nat w) c r HX Hw Hc Hr Hm Hoj Ha (Z.lt_le_incl _ _ T0)) as FC.
 unfold dN in FZ,FC.
 assert (XX:1048576*(a*a)<=X*1).
 { rewrite HX. clear -Ab. assert (a*a*1048576<=a*a*(a*a)) by (apply Z.mul_le_mono_nonneg_l;nia). nia. }
 assert (MA:rungMarg ka<=a*a) by (rewrite <-P0;apply marg_p4;(clear - K;lia)).
 assert (M100:=marg_100 ka).
 assert (PA:P+100<=a) by (clear -Pe SA Pq Pp PB EP;lia).
 clear Hw Hc Ef Hm Hsz Sv EP MP Pq Pp U1 Pl.
 assert (AA:a<=a*a) by (clear -Ab;nia).
 destruct (Z_lt_le_dec (nd-r) 0) as [Dn|Dp].
 - left. unfold billN. cbv zeta. fold X P. fold U. rewrite P0. clear -Hr HL Nn FZ Dn Db XX PA AA. lia.
 - right. exists r. split;[unfold rungN15;cbv zeta;fold X P;exact Hr|].
   assert (XXc:X*(15*c)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - AA Ab Db Dp E FZ HL HX Ha Hr Hu Lo Lt Nn P PA PB Pe S Sd2 Sp U U7 Wl X XX a al nd r;lia)).
   assert (XXb:X*1<=X*X) by (apply Z.mul_le_mono_nonneg_l;(clear - AA Ab Db Dp E FZ HL HX Ha Hr Hu Lo Lt Nn P PA PB Pe S Sd2 Sp U U7 Wl X XX a al nd r; lia)).
   replace (X*(15*c)) with (15*(X*c)) in XXc by ring. replace (X*(472*X)) with (472*(X*X)) in XXc by ring.
   assert (R17:256*(X*X)-90*P-164<=15*r) by (clear -Hr XXc Wl;lia).
   split;[clear -R17 XXb XX PA AA;lia|].
   assert (Edge:forall w',(P0K ka+2<=w')%nat -> forall cc,cc=2 \/ cc=5 -> rungMarg ka+3<=Z.abs (nd-r-cc*Z.of_N (LpN w'))).
   { intros w' W' cc Hcc. destruct (cut_form w' s S0 ltac:(unfold lin3e83_law.pK in Sp;(clear - Db Dp HL HX Ha Hu Lt Nn P Pe S S0 SB Sp U U7 W' X a al nd r; lia))) as (be & Hbe).
     pose proof (FC nd (Z.of_N (LpN w')) be cc Hn Hbe) as F. fold S in F. destruct Hcc as [-> | ->];(clear - Big F Lt P S X nd r; lia). }
   assert (L0:3*Z.of_N (LpN (P0K ka+2))=64*(a*a)-1).
   { pose proof (lin3e17_law.LpN_Z (P0K ka+2)) as Lz. rewrite Lz. replace (Z.of_nat (Datatypes.S (P0K ka+2)%nat)) with (3+pK ka) by (unfold lin3e83_law.pK;(clear;lia)).
     assert (F:4^pK ka=a*a) by (rewrite <-P0,lin3e93_sweep.p4_eq;reflexivity).
     rewrite Z.pow_add_r by (unfold lin3e83_law.pK;(clear;lia)). change (4^3) with 64. rewrite F. reflexivity. }
   assert (Tw:(P0K ka+2<=lin3xw2_room.topB b (2*PK ka+2))%nat) by (unfold lin3xw2_room.topB,PK;destruct b;(clear - Dp Sp nd r; lia)).
   destruct (lin3xs8_ladder.pick (rungMarg ka) (nd-r) (P0K ka+2) ltac:(clear - M100;lia) ltac:(clear - AA Big Dp FZ HL HX Ha Hn Hu L0 Lt Nn P PA PB Pe S SA Sp U X XX a al nd r;lia) (fun w' H=>Edge w' H 2 (or_introl eq_refl)) (lin3xw2_room.topB b (2*PK ka+2)-(P0K ka+2)))
     as (w' & W1 & W2).
   { replace (P0K ka+2+(lin3xw2_room.topB b (2*PK ka+2)-(P0K ka+2)))%nat with (lin3xw2_room.topB b (2*PK ka+2)) by (clear - Dp Sp Tw nd r; lia). fold Lt. lia. }
   exists w'. split;[(clear - Dp Sp Tw W1 nd r; lia)|]. cbv zeta. fold nd. split;[exact W2|].
   pose proof (Edge w' (proj1 W1) 5 (or_intror eq_refl)). clear - H nd r;lia.
Qed.
End lin3xx5_core.
