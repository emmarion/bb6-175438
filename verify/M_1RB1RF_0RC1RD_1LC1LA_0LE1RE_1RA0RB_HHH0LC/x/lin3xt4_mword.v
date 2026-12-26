From L3 Require lin3f14_gap lin3v07_zero.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e39_sz lin3e51_wakef lin3e98_real lin3e98_frz0 lin3e126_foldz lin3e37_lean.
From L3 Require lin3e35_cst lin3e17_law lin3v04_res lin3e105_skel lin3e525_tick.
From L3 Require Import lin3s7_blk.
From L3 Require Import lin3e38_sz lin3e774_residue lin3e772_index lin3e775_bill lin3e775_walk lin3xd9_head lin3xd9_merge.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
From L3 Require Import lin3xd9_word lin3xt4_mhead.
Local Open Scope Z_scope.
(* lin3xt4_mword: the bill of the merged token over the whole full-merge regime; the upper bound is 66 (not 256) times 16^P, so that the gap `produced` of a CrossFour stop (at least 128*16^P) pays it as well *)
Theorem merged_bill_wide ka x : (3<=ka)%nat -> aimWide ka x ->
 let X:=scale (PK ka) in let P:=Z.of_nat (PK ka) in
 0<=mergePaid ka x<=66*(X*X)+18*P+40 /\ mergePaid ka x mod 4=0 /\
 24*X<=mergeStart ka x<=4096*(X*X) /\ mergeStart ka x mod 4=2.
Proof.
 intros K (Lo & Hi) X P. rewrite (paid_form ka x K).
 pose proof (regP ka K) as HR. set (n:=PK ka) in *. pose proof (proj1 HR) as Big.
 set (T:=mergeTok ka x). assert (ET:T=mergeAim ka x-X) by reflexivity. set (Y:=mergeAim ka x) in *.
 unfold mergeStart,shortToken. fold n T.
 destruct (four_scale ka K) as [z Md]. fold n in Md. fold P in Md.
 pose proof (lin3e17_law.cK_closed n) as EcK. pose proof (L_A n HR) as EL. pose proof (A_big n HR) as EB. pose proof (n_A n HR) as NA.
 fold (scale n) in EL,EB,NA. fold X in EL,EB,NA.
 assert (E3:16^Z.of_nat (S n)=16*(X*X)).
 { unfold X,scale. change 16 with (4^2) at 1. rewrite <-Z.pow_mul_r by lia.
   replace (2*Z.of_nat (S n)) with (Z.of_nat n+Z.of_nat n+2) by lia.
   rewrite !Z.pow_add_r by lia. change (4^2) with 16. ring. }
 fold (scale (S n)) in EcK. rewrite E3,scaleS in EcK. fold X in EcK.
 assert (E2:64*scale (n-1+n-2)=X*X).
 { replace (n-1+n-2)%nat with ((n-1)+(n-2))%nat by lia. rewrite scale_add. unfold X.
   replace (scale n) with (4*scale (n-1)) at 1 by (rewrite <-scaleS;f_equal;lia).
   replace (scale n) with (16*scale (n-2)).
   2:{ replace n with (S (S (n-2))) at 2 by lia. rewrite !scaleS. ring. }
   ring. }
 pose proof (lin3e17_law.qK_closed (n-1)) as Eq.
 replace (S (S (n-1))) with (S n) in Eq by lia. fold (scale (S n)) in Eq. rewrite scaleS in Eq. fold X in Eq.
 replace (Z.of_nat (n-1)) with (P-1) in Eq by (unfold P;lia).
 destruct (lin3v04_res.qK_res (n-1)) as [c Ec]. replace (Z.of_nat (n-1)) with (P-1) in Ec by (unfold P;lia).
 assert (ESh:shortE (n-1) n T=32*(X*X)+12-32*(X*(Y+6*Z.of_N (LpN n)-6)-lin3e17_law.cK n)).
 { unfold shortE,evenValue,afterValue. change (lin3e9_unit.hdd true) with O. fold X.
   replace (scale (S (n-1))) with X by (unfold X;f_equal;lia). rewrite <-E2,ET.
   replace (Y-X+X) with Y by ring. change (Z.of_nat 0+1) with 1. ring. }
 assert (Sm:exists v,shortE (n-1) n T=4*v).
 { exists (8*(X*X)+3-8*(X*(Y+6*Z.of_N (LpN n)-6)-lin3e17_law.cK n)). rewrite ESh. ring. }
 destruct Sm as [v Ev].
 assert (T4:T=4*(8*X-3*P-4-x)).
 { rewrite ET. unfold Y,mergeAim,chargeAt. fold n X P. ring. }
 assert (H1:X*(3*Z.of_N (LpN n))=X*(4*X-1)) by (rewrite EL;reflexivity).
 assert (X0:0<=X) by lia.
 assert (H2:X*(-7*X)<=X*(15*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact X0|exact Lo]).
 assert (H3:X*Y<=X*X) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H4:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P0:0<=P) by (unfold P;lia).
 replace (Z.of_nat (n-1)) with (P-1) by (unfold P;lia).
 replace (Z.of_nat (n-1+n+3)) with (2*P+2) by (unfold P;lia).
 assert (Bd:16*(X*X)<=shortE (n-1) n T<=65*(X*X)).
 { rewrite ESh. replace (X*(Y+6*Z.of_N (LpN n)-6)) with (X*Y+2*(X*(3*Z.of_N (LpN n)))-6*X) by ring. rewrite H1.
   replace (X*(4*X-1)) with (4*(X*X)-X) by ring.
   clear - EcK H2 H3 H4 EB. set (XX:=X*X) in *. set (XY:=X*Y) in *. replace (X*(15*Y)) with (15*XY) in H2 by (unfold XY;ring). replace (X*(-7*X)) with (-7*XX) in H2 by (unfold XX;ring). lia. }
 split;[lia|]. split.
 { change (Z.of_nat n) with P. rewrite Ev,Md. replace (4*v+6*(4*z)+12) with ((v+6*z+3)*4) by ring. apply Z.mod_mul. lia. }
 split;[lia|].
 change (Z.of_nat n) with P. rewrite Ev,Ec,T4,Md. match goal with |- ?e mod 4=2 =>
  replace e with (2+(v+c+2*z-(8*X-3*(4*z)-4-x)-2*z+4*z+3)*4) by ring end.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
