From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e83_law lin3e92_inv lin3e481_mod lin3e482_bill lin3e222_guard lin3e488_res lin3e37_winc lin3e37_lean lin3e492_rem lin3e94_reg lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma balance_cycle M b x y t l p u a d h r :
 3*b=96*(M*h)-45*p-78 ->
 3*p=46*u-16 ->
 15*x=107-1010*u-1021*r+M*a ->
 15*y=107-1010*u-256*(1021*r)+M*d ->
 l=128*(M*h)*t+b-(128*(M*h)+1)*x-4*y ->
 exists z,15*l=1600*u+275+1021*1025*r+M*z.
Proof.
 intros H P X Y L. exists (480*h+1920*h*(t-x)-a-4*d).
 ring_simplify. ring_simplify in L. lia.
Qed.
Definition cycle_res ka i j w :=
 (-adjust w*(1600*p4 ka+275+1021*1025*Yq ka i j)) mod p4 w.
Theorem cycle_digits ka i j g w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 (2<=j)%nat -> expOK i j -> Z.of_nat g=cycleGap ka i j ->
 childTest ka (i+6) (S (S j)) g mod p4 w=cycle_res ka i j w.
Proof.
 intros K W J E G.
 assert (E1:expOK (i+2) (S j)) by (unfold expOK in *;lia).
 destruct (rem_digits ka (i+2) (S j) w K W ltac:(lia) E1) as [a A].
 destruct (rem_digits ka (i+4) (S j) w K W ltac:(lia) ltac:(unfold expOK in *;lia)) as [d D].
 replace (i+4)%nat with (i+2+2)%nat in D by lia.
 rewrite (Yq_i2 ka K (i+2)%nat (S j) ltac:(lia) E1) in D.
 rewrite (Yq_next ka K i j J E) in A,D.
 replace (i+2+2)%nat with (i+4)%nat in D by lia.
 assert (P:3*Z.of_nat (PK ka)=46*p4 ka-16).
 { pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)). unfold PK. rewrite p4_eq. lia. }
 destruct (factor4 w (PK ka) ltac:(unfold PK;lia)) as [h H].
 pose proof (Br_K ka K) as B. rewrite H in B.
 unfold cycle_res.
 assert (L:childTest ka (i+6) (S (S j)) g=
   128*(p4 w*h)*remT ka (i+6) (S (S j))+
    (PEK ka+PE8K ka-OGK ka+KKv ka+UKKv ka+8)-
    (128*(p4 w*h)+1)*remT ka (i+2) (S j)-4*remT ka (i+4) (S j)).
 { unfold childTest. rewrite G. unfold cycleGap. rewrite H. ring. }
 destruct (balance_cycle _ _ _ _ _ _ _ _ _ _ _ _ B P A D L) as [z Z]. exact (residue15 _ _ _ z Z).
Qed.
