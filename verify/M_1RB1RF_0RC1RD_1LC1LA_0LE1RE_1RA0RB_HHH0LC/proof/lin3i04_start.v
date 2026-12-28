From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e311_to_e525_entry
 e37_to_e127_toti e38_to_e38_fin e39_to_w48_pow e495_to_e498_short e53_to_e231_rear e83_to_e105_model e89_to_e701_range e93_to_e191_boundary
 e9_to_e16_pi.
Import lin3e20_zone lin3e223_place lin3e227_relay.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e27_geo lin3e35_kap.
Import lin3e525_plan lin3e27_geo lin3e38_k2 lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard
 lin3e92_inv lin3e547_product lin3e38_fin lin3e305_room.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K.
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
 assert (S1:s<=2*1024*128*266863875*(a*a*a)) by (rewrite Hs;clear - Bx Ha;lia).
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
Lemma start_form ka : (4<=ka)%nat ->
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
Theorem sharp_limit ka I : (4<=ka)%nat -> 64<=pK ka -> 0<=I ->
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
   Local Transparent limitMass. unfold limitMass,vL,lam2. rewrite E. lia.
Qed.
