From L3 Require Import e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e311_to_e525_entry e37_to_e127_toti
 e39_to_w48_pow e495_to_e498_short e53_to_e231_rear e83_to_e105_model e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3i04_start.
Import lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard lin3e92_inv lin3e547_product lin3i04_start.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cL20 := 267911425*267911425*255*(2*1024*128*266863875-1)*163200.
Lemma low_ratio x a s M T :
 2^64<=x -> a=16*x^4 ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 M=267911425*(267911425+255*267911425*s) ->
 T=17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1) ->
 cL20*4096*x^15<=M*T.
Proof.
 intros Bx Ha Hs HM HT.
 assert (x2:x<=x*x) by nia.
 assert (a2:18446744073709551616*a<=a*a) by nia.
 assert (a3:18446744073709551616*(a*a)<=a*a*a).
 { replace (a*a*a) with (a*(a*a)) by ring. apply Z.mul_le_mono_nonneg_r;nia. }
 assert (M1:267911425*267911425*255*(2*1024*128*266863875-1)*(a*a*a)<=M) by (rewrite HM;lia).
 replace (x^3) with (x*x*x) in HT by ring. replace (x^2) with (x*x) in HT by ring.
 assert (T1:163200*(x*x*x)<=T) by (rewrite HT;lia).
 assert (E2:cL20*4096*x^15=267911425*267911425*255*(2*1024*128*266863875-1)*(a*a*a)*(163200*(x*x*x)))
   by (unfold cL20;rewrite Ha;ring).
 rewrite E2. apply Z.mul_le_mono_nonneg;[nia|exact M1|nia|exact T1].
Qed.
Local Opaque startMass magnify.
Theorem sharp_start ka : (4<=ka)%nat -> 64<=pK ka ->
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
