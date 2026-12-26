(* lin3xu9_band: THE NUMBERS OF THE CASCADE AT A CrossTwo STOP.  X = 4^PK, A = the merge's deficit two indices on, Y = its measured price.
   high_window: 2^pK <= 5 Y (the crossing does not fit: CrossTwo) and 19208 Y <= 4091 * 2^pK (R >= 4.69519) give 32 X + 64 PK + 1000 <= A, 2 A <= 69 X and a strip 1..3 of lin3xu2_core.onStrip.
   Nothing is left between this and MergeTwo (lin3xu9_site.cross_room): 2^pK <> 5 Y.  Numbers only. *)
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e83_law lin3e92_inv lin3e134_tok lin3e772_index lin3e774_residue lin3xu2_seed lin3xu2_core.
From L3 Require lin3v04_band lin3e701_range lin3e38_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pow_not_five p w : 0<=p -> 2^p<>5*w.
Proof.
 intro P. revert w. pattern p. apply natlike_ind;[intros w E;change (2^0) with 1 in E;lia| |exact P].
 intros y Hy IH w E. rewrite Z.pow_succ_r in E by exact Hy. apply (IH (3*w-2^y)). lia.
Qed.
Lemma high_alg a u z A P : 1024<=a -> 0<=u<=a -> 0<=z -> 0<=P -> 64*P+400<=a*a*a ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 19208*(5*z+2)<=4091*a -> a+1<=5*(5*z+2) ->
 960*A<=32728*(16*(a*a*a*a)) /\ 32*(16*(a*a*a*a))+64*P+1000<=A.
Proof.
 intros Ha Hu Hz HP0 HP HA Lo Hi. set (Y:=5*z+2) in *.
 assert (P2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P3:1024*(a*a)<=a*a*a) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 assert (H1:a*a*a*(19208*Y)<=a*a*a*(4091*a)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H2:a*a*(19208*Y)<=a*a*(4091*a)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H3:a*a*a*(a+1)<=a*a*a*(5*Y)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Hi]).
 assert (H4:1024*(a*Y)<=a*a*Y) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;[unfold Y;lia|exact P2]).
 assert (H5:0<=a*Y) by (apply Z.mul_nonneg_nonneg;unfold Y;lia).
 assert (H6:1024*(a*a*a)<=a*a*a*a) by (rewrite (Z.mul_comm (a*a*a) a);apply Z.mul_le_mono_nonneg_r;lia).
 replace (a*a*a*(19208*Y)) with (19208*(a*a*a*Y)) in H1 by ring. replace (a*a*a*(4091*a)) with (4091*(a*a*a*a)) in H1 by ring.
 replace (a*a*(19208*Y)) with (19208*(a*a*Y)) in H2 by ring. replace (a*a*(4091*a)) with (4091*(a*a*a)) in H2 by ring.
 replace (a*a*a*(a+1)) with (a*a*a*a+a*a*a) in H3 by ring. replace (a*a*a*(5*Y)) with (5*(a*a*a*Y)) in H3 by ring.
 assert (Zy:z<=Y /\ 1<=Y) by (unfold Y;lia).
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *. set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. set (d2:=a*a) in *. clearbody q3 q2 q1 d4 d3 d2 Y. split;lia.
Qed.
Theorem high_window k i j : let P:=PK k in let x:=remT k i j in (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 19208*Yq k i j<=4091*2^pK k -> 2^pK k<=5*Yq k i j ->
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x /\ 2*chargeAt P x<=69*scale P /\ exists i0,(i0<=2)%nat /\ onStrip P (S i0) x.
Proof.
 intros P x K J E Lo Hi.
 destruct (lin3v04_band.deficit_Y k i j K J E) as (z & U & Z0 & H3 & H4). rewrite U in Lo,Hi.
 pose proof (pow_not_five (pK k) (5*z+2) ltac:(unfold pK;lia)) as Ne.
 pose proof (proj1 (A_big k K)) as B.
 assert (Pb:64*Z.of_nat P+400<=2^pK k*2^pK k*2^pK k).
 { assert (Ep:Z.of_nat P=2*pK k+2) by (unfold P,PK,pK;lia).
   pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as G. rewrite Ep. set (a:=2^pK k) in *.
   assert (H1:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). assert (H2:1024*a*a<=a*a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 pose proof (high_alg _ _ z _ (Z.of_nat P) B (u_le k K) Z0 (Nat2Z.is_nonneg _) Pb H3 Lo ltac:(lia)) as (Q1 & Q2).
 rewrite <-H4 in Q1,Q2. change (lin3e701_range.deficit k i j) with (chargeAt P x) in Q1,Q2. fold P in Q1,Q2. change (4^Z.of_nat P) with (scale P) in Q1,Q2.
 pose proof (scale_pos P) as Xp. split;[exact Q2|]. split;[lia|].
 assert (P3:(3<=P)%nat) by (pose proof (proj1 (lin3e38_sz.regP k K));fold P in H;lia).
 assert (S1:scale 1=4) by reflexivity. assert (S2:scale 2=16) by reflexivity. assert (S3:scale 3=64) by reflexivity.
 destruct (Z_le_gt_dec (60*chargeAt P x) (2008*scale P)) as [A1|A1];[exists 0%nat|destruct (Z_le_gt_dec (240*chargeAt P x) (8152*scale P)) as [A2|A2];[exists 1%nat|exists 2%nat]];(split;[lia|]);
  apply strip_edges;try lia;rewrite ?S1,?S2,?S3;lia.
Qed.
