From L3 Require lin3e19_can.
From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e83_law lin3e481_width lin3e488_res lin3e492_cycle lin3e501_family lin3e501_sheet lin3e214_end lin3s7_blk lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition factorV i j :=
 1021*1025*1479*1021^Z.of_nat (j-2)*p2 (4*Z.of_nat i-6-8*Z.of_nat (j-2)).
Definition slopeY k i j := (1600+30*factorV i j)*p4 k.
Definition tailY i j := 275+87*factorV i j.
Lemma expandY n k i j :
 1600*p4 (n+k)+275+1021*1025*Yq (n+k) i j=
 slopeY k i j*p4 n+tailY i j.
Proof.
 unfold slopeY,tailY,factorV,Yq,cqK,uK. rewrite <-p4_eq,p4plus. ring.
Qed.
Definition matchesV k i j h y z :=
 15*(Z.of_N (baseV y)+1)=slopeY k i j+tailY i j+p4 (S h)*z /\
 5*Z.of_N (slopeV y)=slopeY k i j+p4 (S h)*z.
Lemma moveY r a b c t m Y z :
 15*(a+1)=c+t+m*z -> 5*b=c+m*z ->
 3*Y=3*a+b*(r-1) -> 15*(Y+1)=c*r+t+(r*m)*z.
Proof.
 intros H F E. replace (15*(Y+1)) with (15*(a+1)+5*b*(r-1)) by lia.
 rewrite H,F. ring.
Qed.
Lemma family_value n y :
 3*Z.of_N (Tv (grow y n))=3*Z.of_N (baseV y)+Z.of_N (slopeV y)*(p4 n-1).
Proof.
 pose proof (f_equal Z.of_N (grow_value y n)) as G. unfold radix in G.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,N2Z.inj_sub in G by apply lin3e19_can.p4_pos.
 rewrite radix_Z in G. exact G.
Qed.
Theorem family_res n k i j h y z :
 matchesV k i j h y z -> (valueV y n<radix (S (n+h)))%N ->
 cycle_res (n+k) i j (S (n+h))=Z.of_N (valueV y n).
Proof.
 intros [A B] C.
 pose proof (moveY _ _ _ _ _ _ _ _ A B (family_value n y)) as D.
 replace (p4 n*p4 (S h)) with (p4 (S (n+h))) in D
  by (replace (S (n+h)) with (n+S h)%nat by lia;apply p4plus).
 unfold cycle_res. rewrite expandY. rewrite <-(residue15 _ _ _ _ D).
 replace (Z.of_N (Tv (grow y n))+1) with (Z.of_N (valueV y n)) by (unfold valueV;lia).
 apply Z.mod_small. rewrite <-radix_Z. unfold radix in C. lia.
Qed.
