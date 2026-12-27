(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e106_to_e194_cut e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e224_to_e483_uniform
 e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e305_to_e311_small
 e309_factors_to_numbers e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e445_to_i49_final e491_to_e706_join
 e499_to_e512_hit e516_to_e715_compare e547_to_h17_limit e697_to_e698_second e697_to_h22_four e83_to_e89_tokj e89_to_e701_range.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3i04_start.
Import lin3e20_zone lin3e223_place lin3e227_relay lin3e525_plan lin3e27_geo lin3e38_k2 lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c
 lin3e224_balance lin3e224_class lin3e224_guard lin3e92_inv lin3e547_product lin3e38_fin lin3e305_room.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e529_amount.stopMass
 lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR lin3h15_e504_hist.due
 lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund lin3h16_e512_range.payout lin3e280_gap.coin
 lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e252_amount.budget4
 lin3e9_unit.KR kap2K c2K.
Definition cM10 := 267911425*267911425*255*(2*1024*128*266863875)+1.
Definition cT10 := 163201.
Definition N1 := cM10*cT10*4096*2^22.
Definition N2 := 68317413375*(2^20-1)*2^32.
Lemma sharp_ratio x a s M T Y X D lim I :
 2^64<=x -> a=16*x^4 ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 M=267911425*(267911425+255*267911425*s) ->
 T=17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1) ->
 X=65536*a^4 -> 0<Y -> 0<=D -> 2^20*(D+4)<=X ->
 68317413375*((X-D)/4)<=lim -> 0<=I ->
 I*Y*N1<=N2*x -> I*(M*T*Y)<=lim.
Proof.
 intros Bx Ha Hs HM HT HX PY PD HD HL PI HI.
 assert (x1:18446744073709551616<=x) by exact Bx.
 assert (x2:0<=x*x) by nia.
 assert (x3:8160*(x*x)<=x*x*x).
 { replace (x*x*x) with (x*(x*x)) by ring. apply Z.mul_le_mono_nonneg_r;lia. }
 assert (xx:x<=x*x) by (clear - Bx Ha x3;nia).
 assert (A1:18446744073709551616<=a).
 { rewrite Ha. assert (0<=x^4) by (apply Z.pow_nonneg;lia).
   replace (x^4) with (x*(x*x*x)) in * by ring. clear - Bx Ha;nia. }
 assert (a2:a<=a*a) by (clear - A1 Bx Ha;nia).
 assert (a3:a*a<=a*a*a).
 { replace (a*a*a) with (a*(a*a)) by ring. rewrite <-(Z.mul_1_l (a*a)) at 1.
   apply Z.mul_le_mono_nonneg_r;(clear - A1 Bx HD HX Ha PD a2;nia). }
 assert (S0:0<=s) by (rewrite Hs;lia).
 assert (S1:s<=2*1024*128*266863875*(a*a*a)) by (rewrite Hs;lia).
 assert (M0:0<=M) by (rewrite HM;lia).
 assert (M1:M<=cM10*(a*a*a)) by (rewrite HM;unfold cM10;lia).
 replace (x^3) with (x*x*x) in HT by ring. replace (x^2) with (x*x) in HT by ring.
 assert (T0:0<=T) by (rewrite HT;lia).
 assert (T1:T<=cT10*(x*x*x)) by (rewrite HT;unfold cT10;(clear - A1 Bx Ha x1 x3;lia)).
 set (P15:=x^15).
 assert (P0:0<=P15) by (unfold P15;apply Z.pow_nonneg;lia).
 assert (E2:cM10*(a*a*a)*(cT10*(x*x*x))=cM10*cT10*4096*P15) by (unfold P15;rewrite Ha;ring).
 assert (EX:X=4294967296*(x*P15)) by (unfold P15;rewrite HX,Ha;ring).
 assert (MT:M*T<=cM10*cT10*4096*P15).
 { rewrite <-E2. apply Z.mul_le_mono_nonneg;assumption. }
 clearbody P15. clear E2 Hs HM HT S0 S1 M1 T1 x2 x3 xx a2 a3 A1 Ha HX.
 assert (IY:0<=I*Y) by (apply Z.mul_nonneg_nonneg;(clear - PI PY;lia)).
 assert (C1:I*(M*T*Y)<=I*Y*(cM10*cT10*4096*P15)).
 { replace (I*(M*T*Y)) with (I*Y*(M*T)) by ring. apply Z.mul_le_mono_nonneg_l;assumption. }
 assert (C2:2^22*(I*Y*(cM10*cT10*4096*P15))<=N2*x*P15).
 { replace (2^22*(I*Y*(cM10*cT10*4096*P15))) with (I*Y*N1*P15) by (unfold N1;ring).
   apply Z.mul_le_mono_nonneg_r;assumption. }
 assert (C3:N2*x*P15<=2^22*lim).
 { replace (N2*x*P15) with (68317413375*(2^20-1)*X) by (rewrite EX;unfold N2;ring).
   clear C1 C2 HI. lia. }
 clear - C1 C2 C3. lia.
Qed.
Lemma start_form ka : (6<=ka)%nat ->
 startMass ka=magnify ka*(17*(5*Bq ka-1))*Yq ka 20 5.
Proof.
 intro H. assert (K:(3<=ka)%nat) by lia.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 unfold startMass. rewrite amount_at. unfold balanceAt. change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
 rewrite factor_balance,(vv_tok ka K 20 5 ltac:(lia) F). ring.
Qed.
Lemma tiny_pad n : (32<=n)%nat -> 2^20*(12*Z.of_nat n+20)<=4^Z.of_nat n.
Proof.
 intro H. induction H as [|n H IH];[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Local Opaque startMass limitMass magnify.
Theorem sharp_limit ka I : (6<=ka)%nat -> 64<=pK ka -> 0<=I ->
 I*Yq ka 20 5*N1<=N2*base_power ka -> I*startMass ka<=limitMass ka.
Proof.
 intros H P64 PI HI. assert (K:(3<=ka)%nat) by lia.
 rewrite (start_form ka H).
 replace (magnify ka*(17*(5*Bq ka-1))*Yq ka 20 5) with (magnify ka*(17*(5*Bq ka-1))*Yq ka 20 5) by reflexivity.
 refine (sharp_ratio (base_power ka) (4^Z.of_nat (PK ka)) (upperSlope ka) (magnify ka) (17*(5*Bq ka-1))
   (Yq ka 20 5) (root_power ka) (D02K ka) (limitMass ka) I _ _ _ _ _ _ _ _ _ _ PI HI).
 - unfold base_power. apply Z.pow_le_mono_r;lia.
 - apply base_four.
 - unfold upperSlope. rewrite (FF_A ka K). reflexivity.
 - Local Transparent magnify. reflexivity.
 - unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
   assert (P:0<=pK ka) by (unfold pK;lia).
   rewrite !Z.pow_add_r by lia.
   rewrite (Z.mul_comm 3 (pK ka)), (Z.mul_comm 2 (pK ka)), !Z.pow_mul_r by lia.
   replace (2^pK ka*2^2) with (4*2^pK ka) by ring.
   replace ((2^pK ka)^2*2^5) with (32*(2^pK ka)^2) by ring.
   replace ((2^pK ka)^3*2^7) with (128*(2^pK ka)^3) by ring. reflexivity.
 - unfold root_power. apply raised_power.
 - apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia].
 - unfold D02K. lia.
 - unfold root_power,upperP,D02K.
   assert (Q:(6<=PK ka)%nat).
   { assert (2*Z.of_nat (PK ka)=4+pK ka*4) by (unfold PK,pK;lia). lia. }
   pose proof (tiny_pad (Pnx (PK ka)) ltac:(unfold Pnx;lia)). lia.
 - pose proof (kap_all ka 0 K) as B. change (0<=kap2K ka) in B.
   assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
Local Transparent limitMass.
unfold limitMass,vL,lam2. rewrite E. lia.
Qed.
End lin3i04_start.

Module lin3i20_start.
Import lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard lin3e92_inv lin3e547_product lin3i04_start.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e529_amount.stopMass
 lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e252_amount.budget4 lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Definition cL20 := 267911425*267911425*255*(2*1024*128*266863875-1)*163200.
Lemma low_ratio x a s M T :
 2^64<=x -> a=16*x^4 ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 M=267911425*(267911425+255*267911425*s) ->
 T=17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1) ->
 cL20*4096*x^15<=M*T.
Proof.
 intros Bx Ha Hs HM HT.
 assert (x1:18446744073709551616<=x) by exact Bx.
 assert (x2:x<=x*x) by nia.
 assert (x3:x*x<=x*x*x).
 { replace (x*x*x) with (x*(x*x)) by ring. rewrite <-(Z.mul_1_l (x*x)) at 1.
   apply Z.mul_le_mono_nonneg_r;nia. }
 assert (A1:18446744073709551616<=a).
 { rewrite Ha. assert (0<=x^4) by (apply Z.pow_nonneg;lia).
   replace (x^4) with (x*(x*x*x)) in * by ring. nia. }
 assert (a2:18446744073709551616*a<=a*a) by nia.
 assert (a3:18446744073709551616*(a*a)<=a*a*a).
 { replace (a*a*a) with (a*(a*a)) by ring. apply Z.mul_le_mono_nonneg_r;nia. }
 assert (S1:(2*1024*128*266863875-1)*(a*a*a)<=s) by (rewrite Hs;lia).
 assert (M1:267911425*267911425*255*(2*1024*128*266863875-1)*(a*a*a)<=M) by (rewrite HM;lia).
 replace (x^3) with (x*x*x) in HT by ring. replace (x^2) with (x*x) in HT by ring.
 assert (T1:163200*(x*x*x)<=T) by (rewrite HT;lia).
 assert (E2:cL20*4096*x^15=267911425*267911425*255*(2*1024*128*266863875-1)*(a*a*a)*(163200*(x*x*x)))
   by (unfold cL20;rewrite Ha;ring).
 rewrite E2. apply Z.mul_le_mono_nonneg;[nia|exact M1|nia|exact T1].
Qed.
Local Opaque startMass limitMass magnify.
Theorem sharp_start ka : (6<=ka)%nat -> 64<=pK ka ->
 cL20*4096*Yq ka 20 5*base_power ka^16<=startMass ka*base_power ka /\
 root_power ka=2^32*base_power ka^16.
Proof.
 intros H P64. assert (K:(3<=ka)%nat) by lia.
 rewrite (start_form ka H).
 assert (L:cL20*4096*base_power ka^15<=magnify ka*(17*(5*Bq ka-1))).
 { refine (low_ratio (base_power ka) (4^Z.of_nat (PK ka)) (upperSlope ka) (magnify ka) (17*(5*Bq ka-1)) _ _ _ _ _).
   - unfold base_power. apply Z.pow_le_mono_r;lia.
   - apply base_four.
   - unfold upperSlope. rewrite (FF_A ka K). reflexivity.
   - Local Transparent magnify. reflexivity.
   - unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
     assert (P:0<=pK ka) by (unfold pK;lia).
     rewrite !Z.pow_add_r by lia.
     rewrite (Z.mul_comm 3 (pK ka)), (Z.mul_comm 2 (pK ka)), !Z.pow_mul_r by lia.
     replace (2^pK ka*2^2) with (4*2^pK ka) by ring.
     replace ((2^pK ka)^2*2^5) with (32*(2^pK ka)^2) by ring.
     replace ((2^pK ka)^3*2^7) with (128*(2^pK ka)^3) by ring. reflexivity. }
 assert (Y:0<Yq ka 20 5) by (apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia]).
 assert (B:0<base_power ka) by (unfold base_power;apply Z.pow_pos_nonneg;lia).
 split.
 - set (MT:=magnify ka*(17*(5*Bq ka-1))) in *. clearbody MT. set (y:=Yq ka 20 5) in *. clearbody y.
   set (x:=base_power ka) in *. clearbody x.
   replace (x^16) with (x^15*x) by ring.
   replace (cL20*4096*y*(x^15*x)) with (cL20*4096*x^15*(y*x)) by ring.
   replace (MT*y*x) with (MT*(y*x)) by ring.
   apply Z.mul_le_mono_nonneg_r;[nia|exact L].
 - unfold root_power. rewrite raised_power,base_four. ring.
Qed.
End lin3i20_start.

Module lin3w08_occ.
Import lin3e9_unit lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured
 lin3e259_index lin3e305_room lin3e309_factors lin3e504_band lin3e547_product lin3e547_unit lin3e547_bounds lin3e550_scale lin3e555_order lin3e570_row
 lin3e573_order lin3e669_origin lin3e697_power lin3e697_mass lin3h15_e504_hist lin3h17_e546_gate lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow startMass limitMass.
Lemma marker_half C : (markerAt 2 C<=C)%nat.
Proof. unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. Qed.
End lin3w08_occ.
