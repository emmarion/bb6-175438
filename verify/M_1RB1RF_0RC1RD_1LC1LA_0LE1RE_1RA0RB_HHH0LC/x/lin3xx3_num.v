(* lin3xx3_num (lin3xx3, 2026-12-25): integer facts for the odd root above 512 X.  Pure integers, no machine, no level.
   below_div   : the number N = 3 (15 A - 512 X) + 38400 4^k + 7860 is a multiple of 2^V when 2^V divides 3 x + 1192 4^k + 23 (N = 60 E - 1536 X).
   window_split: a window of lin3xx3_deep.deep_window, divided by 4^t: 15 A - 512 X within 160 4^f of 8 4^(P-2t) (2t <= P), or below 15 4^f + 58 (2t > P).
   above_exact : a multiple N of 2^V, |N| >= 2^V, with D within 160 F of 2^s: then s >= V and D = 2^s - 12800 u - 2620 exactly (one point).  *)
From Coq Require Import ZArith Arith Lia Znumtheory.
From L3 Require lin3ex5_tie lin3xx0_root lin3e774_residue lin3xu9_mark.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation scale := lin3e774_residue.scale.
Lemma below_div V k P x : 0<=V<=2*P+9 -> 0<=P -> 3*P=184*4^k-40 -> (2^V | 3*x+1192*4^k+23) -> (2^V | 3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860).
Proof.
 intros Vb P0 Pu E. replace (3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860) with (60*(3*x+1192*4^k+23)-3*2^(2*P+9)).
 - apply Z.divide_sub_r;[apply Z.divide_mul_r;exact E|apply lin3xx0_root.div_pow2;lia].
 - rewrite Z.pow_add_r,<-lin3xx0_root.pow4_two by lia. change (2^9) with 512. lia.
Qed.
Lemma window_split P f t D : (t<P)%nat -> 8*scale (P-t)-160*scale (f+t)<scale t*D<8*scale (P-t)+15*scale f+50 ->
 ((2*t<=P)%nat /\ 8*scale (P-2*t)-160*scale f<D<8*scale (P-2*t)+160*scale f) \/ ((P<2*t)%nat /\ D<15*scale f+58).
Proof.
 intros T (Lo & Hi). pose proof (lin3e774_residue.scale_pos t) as T0. pose proof (lin3e774_residue.scale_pos f) as F0.
 rewrite (lin3e774_residue.scale_add f t) in Lo. destruct (le_lt_dec (2*t) P) as [L|L].
 - left. split;[exact L|]. assert (E:scale (P-t)=scale t*scale (P-2*t)) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). rewrite E in Lo,Hi.
   set (y:=scale t) in *. set (Y:=scale (P-2*t)) in *. set (F:=scale f) in *. split.
   + apply (Z.mul_lt_mono_pos_l y);[exact T0|]. lia.
   + apply (Z.mul_lt_mono_pos_l y);[exact T0|]. assert (15*F+50<=y*(15*F+50)) by nia. nia.
 - right. split;[exact L|]. pose proof (lin3xu9_mark.scale_mono (P-t) t ltac:(lia)) as M. set (y:=scale t) in *. set (F:=scale f) in *.
   apply (Z.mul_lt_mono_pos_l y);[exact T0|]. assert (15*F+50<=y*(15*F+50)) by nia. nia.
Qed.
Lemma above_exact V s D u F N : 0<=V -> 0<=s -> 0<=u -> 0<=F -> N=3*D+38400*u+7860 -> (2^V | N) -> 2^V<=Z.abs N -> 2^s-160*F<D<2^s+160*F ->
 4*(3*(160*F+12800*u+2620))<2^V -> V<=s /\ D=2^s-12800*u-2620.
Proof.
 intros V0 S0 U0 F0 En Dv Ab W Sm. pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) S0) as Sp. pose proof (Z.pow_pos_nonneg 2 V ltac:(lia) V0) as Vp.
 set (e:=D-(2^s-12800*u-2620)).
 destruct (Z_le_gt_dec V s) as [L|L].
 - split;[exact L|]. assert (D1:(2^V | 3*e)).
   { replace (3*e) with (N-3*2^s) by (unfold e;lia). apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r;apply lin3ex5_tie.pow2_div;lia]. }
   apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]]. destruct D1 as (c & Ec).
   destruct (Z.lt_trichotomy c 0) as [C|[C|C]].
   + assert (c*2^V<= -1*2^V) by (apply Z.mul_le_mono_nonneg_r;lia). unfold e in Ec. lia.
   + subst c. unfold e in Ec. lia.
   + assert (1*2^V<=c*2^V) by (apply Z.mul_le_mono_nonneg_r;lia). unfold e in Ec. lia.
 - exfalso. assert (Two:2^V=2*2^s \/ 4*2^s<=2^V).
   { destruct (Z.eq_dec V (s+1)) as [E|E];[left;rewrite E,Z.pow_add_r by lia;change (2^1) with 2;ring|right].
     replace V with (2+(V-s-2)+s) by ring. rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 (V-s-2) ltac:(lia) ltac:(lia)). change (2^2) with 4. nia. }
   destruct Dv as (c & Ec).
   assert (Np:0<N) by lia.
   destruct (Z_le_gt_dec c 0) as [C|C];[assert (c*2^V<=0) by (apply Z.mul_nonpos_nonneg;lia);lia|].
   destruct (Z_le_gt_dec c 1) as [C1|C1].
   + assert (c=1) by lia. subst c. lia.
   + assert (2*2^V<=c*2^V) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
