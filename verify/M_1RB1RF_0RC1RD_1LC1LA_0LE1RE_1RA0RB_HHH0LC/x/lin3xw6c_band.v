(* lin3xw6c_band: THE NUMBERS OF THE CASCADE FOR EVERY R > 75/16.  X = 4^PK = 16 a^4, a = 2^pK, A = the merge's deficit two indices on, Y = its measured price.
   high_window_all: 75 Y < 16 a (R > 75/16) and a <= 5 Y (R <= 5) give 32 X + 64 PK + 1000 <= A, 2 A <= 69 X and a strip j = S i0 of lin3xu2_core.onStrip with j <= P0K.
   Reason: 75 Y <= 16 a - 1 (integers) gives 512 X - 15 A >= 100 a^3, and strip j ends at 512 X - 40 X / 4^j, so j <= P0K (4^P0K = a^2) is always enough.
   lin3xu9_band.high_window (19208 Y <= 4091 a, i0 <= 2) is a case.  Numbers only; no 2-adic fact is used. *)
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e83_law lin3e92_inv lin3e134_tok lin3e772_index lin3e774_residue lin3xu2_seed lin3xu2_core.
From L3 Require lin3v04_band lin3e701_range lin3e38_sz lin3xu9_band lin3xu9_lift lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma all_alg a u z A P : 1024<=a -> 0<=u<=a -> 0<=z -> 0<=P -> 64*P+400<=a*a*a ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 75*(5*z+2)<=16*a-1 -> a+1<=5*(5*z+2) ->
 100*(a*a*a)<=512*(16*(a*a*a*a))-15*A /\ 32*(16*(a*a*a*a))+64*P+1000<=A.
Proof.
 intros Ha Hu Hz HP0 HP HA Lo Hi. set (Y:=5*z+2) in *.
 assert (P2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P3:1024*(a*a)<=a*a*a) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 assert (H1:a*a*a*(75*Y)<=a*a*a*(16*a-1)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H2:a*a*(75*Y)<=a*a*(16*a-1)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H3:a*a*a*(a+1)<=a*a*a*(5*Y)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Hi]).
 assert (H4:1024*(a*Y)<=a*a*Y) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;[unfold Y;lia|exact P2]).
 assert (H5:0<=a*Y) by (apply Z.mul_nonneg_nonneg;unfold Y;lia).
 assert (H6:1024*(a*a*a)<=a*a*a*a) by (rewrite (Z.mul_comm (a*a*a) a);apply Z.mul_le_mono_nonneg_r;lia).
 replace (a*a*a*(75*Y)) with (75*(a*a*a*Y)) in H1 by ring. replace (a*a*a*(16*a-1)) with (16*(a*a*a*a)-a*a*a) in H1 by ring.
 replace (a*a*(75*Y)) with (75*(a*a*Y)) in H2 by ring. replace (a*a*(16*a-1)) with (16*(a*a*a)-a*a) in H2 by ring.
 replace (a*a*a*(a+1)) with (a*a*a*a+a*a*a) in H3 by ring. replace (a*a*a*(5*Y)) with (5*(a*a*a*Y)) in H3 by ring.
 assert (Zy:z<=Y /\ 1<=Y) by (unfold Y;lia).
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *. set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. set (d2:=a*a) in *. clearbody q3 q2 q1 d4 d3 d2 Y. split;lia.
Qed.
(* the least strip *)
Lemma strip_find P x J : (S J<=P)%nat -> (512*scale 0-40)*scale P<15*chargeAt P x*scale 0 ->
 15*chargeAt P x*scale J<=(512*scale J-40)*scale P -> exists i0,(S i0<=J)%nat /\ onStrip P (S i0) x.
Proof.
 induction J as [|J IH];intros HJ L0 H;[exfalso;lia|].
 destruct (Z_le_gt_dec (15*chargeAt P x*scale J) ((512*scale J-40)*scale P)) as [A|A].
 - destruct (IH ltac:(lia) L0 A) as (i0 & I & S). exists i0. split;[lia|exact S].
 - exists J. split;[lia|]. apply strip_edges;[lia|]. split;[|exact H]. rewrite scaleS.
   replace ((512*(4*scale J)-160)*scale P) with (4*((512*scale J-40)*scale P)) by ring. replace (15*chargeAt P x*(4*scale J)) with (4*(15*chargeAt P x*scale J)) by ring. lia.
Qed.
Theorem high_window_all k i j : let P:=PK k in let x:=remT k i j in (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 75*Yq k i j<16*2^pK k -> 2^pK k<=5*Yq k i j ->
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x /\ 2*chargeAt P x<=69*scale P /\ exists i0,(S i0<=P0K k)%nat /\ onStrip P (S i0) x.
Proof.
 intros P x K J E Lo Hi.
 destruct (lin3v04_band.deficit_Y k i j K J E) as (z & U & Z0 & H3 & H4). rewrite U in Lo,Hi.
 pose proof (lin3xu9_band.pow_not_five (pK k) (5*z+2) ltac:(unfold pK;lia)) as Ne.
 pose proof (proj1 (A_big k K)) as B.
 assert (Pb:64*Z.of_nat P+400<=2^pK k*2^pK k*2^pK k).
 { assert (Ep:Z.of_nat P=2*pK k+2) by (unfold P,PK,pK;lia).
   pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as G. rewrite Ep. set (a:=2^pK k) in *.
   assert (H1:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). assert (H2:1024*a*a<=a*a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 pose proof (all_alg _ _ z _ (Z.of_nat P) B (u_le k K) Z0 (Nat2Z.is_nonneg _) Pb H3 ltac:(lia) ltac:(lia)) as (Q1 & Q2).
 pose proof H4 as Xe. rewrite <-H4 in Q1,Q2.
 change (lin3e701_range.deficit k i j) with (chargeAt P x) in Q1,Q2. fold P in Q1,Q2,Xe. change (4^Z.of_nat P) with (scale P) in Q1,Q2,Xe.
 pose proof (scale_pos P) as Xp. set (a:=2^pK k) in *.
 assert (P2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P3:1024*(a*a)<=a*a*a) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 split;[exact Q2|]. split;[lia|].
 assert (S0:scale 0=1) by reflexivity.
 assert (Sa:scale (P0K k)=a*a).
 { unfold scale,a,pK. change 4 with (2^2). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. }
 apply strip_find;[unfold P,PK;lia|rewrite S0;lia|]. rewrite Sa.
 assert (Q3:40*scale P<=(512*scale P-15*chargeAt P x)*(a*a)).
 { apply Z.le_trans with (100*(a*a*a)*(a*a));[|apply Z.mul_le_mono_nonneg_r;lia]. rewrite Xe.
   replace (100*(a*a*a)*(a*a)) with (100*a*(a*a*a*a)) by ring. replace (40*(16*(a*a*a*a))) with (640*(a*a*a*a)) by ring. apply Z.mul_le_mono_nonneg_r;lia. }
 lia.
Qed.
