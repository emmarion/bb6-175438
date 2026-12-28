(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e108_to_xv8_fall e15_to_e17_bval e35_to_e702_origin e39_to_w48_pow e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e678_scale.
Import lin3e15_ucls lin3e15_cross lin3e35_hcr lin3e678_range.
Definition scaleInput cl D := (3*(D+Z.of_N (ub cl)+uD cl)-16)%Z.
Definition dropScale cl D := Z.to_nat ((Z.log2 (scaleInput cl D)-3)/2).
Lemma band_power cl K D :
 let g:=scaleInput cl D in
 ((startBand cl K<=D)%Z <-> (2^(2*Z.of_nat K+3)<=g)%Z).
Proof.
 intros g. unfold g,scaleInput,startBand.
 replace (2*Z.of_nat K+3)%Z with (2*Z.of_nat (S K)+1)%Z by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2)%Z with 4%Z.
 rewrite pow4_L. change (2^1)%Z with 2%Z. lia.
Qed.
Lemma scale_at cl D K :
 (startBand cl K<=D<startBand cl (S K))%Z -> dropScale cl D=K.
Proof.
 intro L. set (g:=scaleInput cl D).
 assert (A:(2^(2*Z.of_nat K+3)<=g)%Z) by exact (proj1 (band_power cl K D) (proj1 L)).
 assert (B:(g<2^(2*Z.of_nat (S K)+3))%Z).
 { destruct (Z_lt_ge_dec g (2^(2*Z.of_nat (S K)+3))) as [Y|Y];[exact Y|].
   pose proof (proj2 (band_power cl (S K) D) (Z.ge_le _ _ Y)). lia. }
 assert (G:(0<g)%Z) by (pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat K+3) ltac:(lia) ltac:(lia));lia).
 apply Z.log2_le_pow2 in A;[|exact G]. apply Z.log2_lt_pow2 in B;[|exact G].
 unfold dropScale. fold g. lia.
Qed.
End lin3e678_scale.

Module lin3e695_band.
Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e35_cst lin3e108_end lin3e35_kap lin3e35_hcr lin3e678_range
 lin3e678_band lin3e678_scale lin3e269_low.
Local Opaque UKg AP LpN endBand startBand.
Definition clearDigit cl P h x :=
 let Y:=((AP P+uD cl-(x-Z.of_N (ub cl))) mod mZ h)%Z in
 (3*Y+16<mZ h /\ Y+14*Z.of_nat P+118<=mZ h)%Z.
Local Transparent startBand.
Lemma same_start cl P h x j :
 1<=P -> h<=j -> j<=P ->
 ((UKg P-x-startBand cl j) mod mZ h =
 (AP P+uD cl-(x-Z.of_N (ub cl))) mod mZ h)%Z.
Proof.
 intros B H J. destruct (LpN_diff j (P-j)) as [a L].
 replace (j+(P-j)) with P in L by lia.
 destruct (width_div h j H) as [b E].
 change (4^Z.of_nat (S j)=b*mZ h)%Z in E. rewrite E in L.
 pose proof (AP_UKg P B) as U. unfold startBand.
 replace (UKg P-x-(2*Z.of_N (LpN j)+6-Z.of_N (ub cl)-uD cl))%Z
  with (AP P+uD cl-(x-Z.of_N (ub cl))+2*(a*b)*mZ h)%Z
   by (rewrite <-Z.mul_assoc,<-Z.mul_assoc;lia).
 rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma below_first cl P h x :
 1<=h -> h<=P -> (0<=uD cl)%Z -> (x<UKg P)%Z -> clearDigit cl P h x ->
 (startBand cl h<=UKg P-x)%Z.
Proof.
 intros H J U X [Y _]. rewrite <-(same_start cl P h x h ltac:(lia) ltac:(lia) J) in Y.
 set (v:=(UKg P-x-startBand cl h)%Z) in *.
 pose proof (mZ_pos h) as M.
 assert (G:(-2*mZ h-16<3*v)%Z).
 { unfold v,startBand.
   pose proof (pow4_L h). unfold mZ.
   pose proof (N2Z.is_nonneg (ub cl)). lia. }
 assert (N:(0<=v/mZ h)%Z).
 { destruct (Z_lt_ge_dec (v/mZ h) 0) as [T|T];[|lia].
   pose proof (Z.mul_le_mono_nonneg_l (v/mZ h) (-1) (mZ h) (Z.lt_le_incl _ _ M) ltac:(lia)). lia. }
 pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ M) N).
 pose proof (Z.mod_pos_bound v (mZ h) M). unfold v in *. lia.
Qed.
Local Opaque startBand.
Lemma inside_gap cl P h x K :
 1<=h -> h<=K -> K<P -> (0<=uD cl)%Z -> clearDigit cl P h x ->
 (UKg P-x<startBand cl (S K))%Z ->
 (UKg P-x<=endBand cl K)%Z.
Proof.
 intros H L J U [_ Y] B. rewrite <-(same_start cl P h x (S K) ltac:(lia) ltac:(lia) J) in Y.
 pose proof (separate_exact cl K ltac:(lia)) as C.
 rewrite kap_kapG in C. pose proof (kapG_le 3 K).
 set (v:=(UKg P-x-startBand cl (S K))%Z) in *.
 pose proof (mZ_pos h) as M.
 assert (N:(v/mZ h<= -1)%Z).
 { destruct (Z_lt_ge_dec (v/mZ h) 0) as [T|T];[lia|].
   pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ M) (Z.ge_le _ _ T)).
   pose proof (Z.mod_pos_bound v (mZ h) M). unfold v in *. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ M) N).
 unfold v in *. lia.
Qed.
Lemma pick_interval cl D h P :
 h<=P -> (startBand cl h<=D<startBand cl P)%Z ->
 let j:=dropScale cl D in
 h<=j<P /\ (startBand cl j<=D<startBand cl (S j))%Z.
Proof.
 intros L. induction L as [|P L IH];intros [H B] j;[lia|].
 destruct (Z_lt_ge_dec D (startBand cl P)) as [A|A].
 - destruct (IH (conj H A)) as [I J]. split;[unfold j;lia|exact J].
 - pose proof (conj (Z.ge_le _ _ A) B) as U. unfold j. rewrite (scale_at cl D P U).
   split;[lia|exact U].
Qed.
Local Transparent startBand.
Theorem clear_landing cl P h x :
 let D:=(UKg P-x)%Z in let j:=dropScale cl D in
 1<=h<=P -> (0<=uD cl)%Z -> clearDigit cl P h x ->
 (AP P+uD cl+Z.of_N (ub cl)<x<UKg P)%Z ->
 h<=j<P /\ RangeZG cl j (UKg j-D).
Proof.
 intros D j [H L] C Y [A B].
 assert (E:(D<startBand cl P)%Z) by
    (pose proof (AP_UKg P ltac:(lia));unfold D,startBand;lia).
 destruct (pick_interval cl D h P L (conj (below_first cl P h x H L C B Y) E))
   as [J [V W]]. fold j in J,V,W. split;[exact J|].
 apply (proj2 (band_range cl j D ltac:(lia))).
 split;[exact (conj V (inside_gap cl P h x j H (proj1 J) (proj2 J) C Y W))|].
 unfold startBand in W |- *. rewrite LpN_S in W. rewrite pow4_L. lia.
Qed.
End lin3e695_band.
