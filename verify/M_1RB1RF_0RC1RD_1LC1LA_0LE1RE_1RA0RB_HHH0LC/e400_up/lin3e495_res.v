From L3 Require lin3e16_child.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e92_inv lin3e224_balance lin3e224_class lin3e35_kap lin3e38_k2 lin3e35_hcr lin3e495_class lin3e492_rem lin3e482_bill lin3e482_price lin3e18_geo lin3e488_res lin3e481_mod lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma slope_low ka w : (2*w<=P0K ka)%nat -> exists z,upperSlope ka=4+p4 w*z.
Proof.
 intro W. destruct (factor4 w (PK ka) ltac:(unfold PK;lia)) as [a A].
 destruct (factor4 w (2*PK ka+3+2) ltac:(unfold PK;lia)) as [b B].
 unfold upperSlope,lin3e16_child.FF. rewrite A,B.
 exists (2*b*(266863875*(128*(p4 w*a))-1046525)-1021*128*a). ring.
Qed.
Lemma const_low ka w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z, 3*CONK ka=828*p4 ka-249+p4 w*z.
Proof.
 intros K W. pose proof (CON_K ka K) as C.
 pose proof (P_u ka K) as P. rewrite <-p4_eq in P.
 destruct (factor4 w (S (PK ka)) ltac:(unfold PK;lia)) as [a A].
 destruct (factor4 w (S (2*PK ka+3)) ltac:(unfold PK;lia)) as [b B].
 destruct (factor4 w (S (2*PK ka+4)) ltac:(unfold PK;lia)) as [c D].
 rewrite A,B,D in C. exists (-48*a-8*b+2*c). lia.
Qed.
Lemma cr_low ka w : (2*w<=P0K ka)%nat ->
 exists z,crK ka=17170*p4 ka-1819+p4 w*z.
Proof.
 intro W. unfold crK,PbK. destruct (factor2 w (Z.of_nat (S (P0K ka))) ltac:(lia)) as [b B].
 rewrite p2_pow in B. rewrite B,<-p4_eq. exists (1020*b). lia.
Qed.
Lemma upper_sum x S C R a b c d M u y :
 15*x=107-1010*u-y+M*a -> S=4+M*b ->
 3*C=828*u-249+M*c -> R=17170*u-1819+M*d ->
 exists z,15*(4+C+267911425*x+1050633*R+S*(267911425*(255*x+R)))=
 -5960*u-115-273537564925*y+M*z.
Proof.
 intros E F G H. rewrite F.
 exists (5*c+273537564925*a+16090444995*d+
         15*b*267911425*(255*x+R)).
 ring_simplify. lia.
Qed.
Lemma upper_low ka i t w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat -> 0<=shift_exp i t ->
 exists z,15*balanced ka (remT ka i (2+t))=
 -5960*p4 ka-115-273537564925*Yq ka i (2+t)+p4 w*z.
Proof.
 intros K W E.
 destruct (rem_digits ka i (2+t) w K W ltac:(lia)
  ltac:(unfold expOK;unfold shift_exp in E;lia)) as [a A].
 destruct (slope_low ka w W) as [b B].
 destruct (const_low ka w K W) as [c C].
 destruct (cr_low ka w W) as [d D].
 unfold balanced,upperBalance,upperBase. rewrite step_delta. unfold vv.
 exact (upper_sum _ _ _ _ _ _ _ _ _ _ _ A B C D).
Qed.
Definition upper_res ka i t w :=
 (adjust w*(5960*p4 ka+115+273537564925*Yq ka i (2+t))) mod p4 w.
Theorem upper_residue ka i t w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat -> 0<=shift_exp i t ->
 balanced ka (remT ka i (2+t)) mod p4 w=upper_res ka i t w.
Proof.
 intros K W E. destruct (upper_low _ _ _ _ K W E) as [z Z].
 rewrite (residue15 _ _ _ z Z). unfold upper_res. f_equal. ring.
Qed.
