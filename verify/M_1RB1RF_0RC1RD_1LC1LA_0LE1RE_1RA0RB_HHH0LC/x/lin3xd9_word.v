(* lin3xd9_word: THE PRICES OF THE MERGED TOKEN, every ka >= 3.  P = PK ka, q = P-1, p = 2P+1.
   paid_form: mergePaid = shortE + 6P + 12 (the constant that was a fit of the scout is DERIVED: it is kapG 1 (2P+2) = 2P+4). *)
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
Lemma tail7 n : (2<=n)%nat -> cellsW (blkN n (N.of_nat n+7))=N.of_nat n+1.
Proof.
 induction n as [|n IH];[lia|]. intros Hn. destruct n as [|n];[lia|]. destruct n as [|n];[reflexivity|]. destruct n as [|n];[reflexivity|].
 pose proof (LpN_lin (S (S (S n)))). rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma kap_deep ka : (3<=ka)%nat -> kapG 1 (2*PK ka+2)=N.of_nat (2*PK ka+4).
Proof.
 intro K. set (k:=(ka-1)%nat). pose proof (LpN_lin k) as Hl.
 assert (E:N.of_nat (2*PK ka+2)+1+7=92*LpN k+30) by (unfold PK,P0K,lK;fold k;lia).
 set (n:=(2*PK ka+2)%nat) in *.
 replace (N.of_nat (2*PK ka+4)) with (N.of_nat n+2) by (unfold n;lia).
 replace n with ((n-(k+4))+S (S (S (S k))))%nat at 1 by lia.
 rewrite kapG_split by (try rewrite !LpN_S;lia).
 rewrite (blkN_B (S (S (S k)))) by (rewrite !LpN_S;lia).
 rewrite (blkN_B (S (S k))) by (rewrite !LpN_S;lia).
 rewrite (blkN_C (S k)) by (rewrite !LpN_S;lia).
 cbn [cellsW ccl]. rewrite !LpN_S.
 match goal with |- context [blkN (S k) ?r] => replace r with (N.of_nat (S k)+7) by lia end.
 rewrite tail7 by (unfold k;lia). lia.
Qed.
Local Open Scope nat_scope.
Theorem merged_cells ka : 3<=ka -> fzcl (2*PK ka+1)=7*(2*PK ka+1)+13.
Proof.
 intro K. pose proof (kap_deep ka K) as E. set (p:=2*PK ka+1).
 replace (2*PK ka+2) with (1+p) in E by (unfold p;lia).
 pose proof (LpN_lin p) as D.
 rewrite kapG_split in E by lia.
 change (1+kapG 2 p=N.of_nat (2*PK ka+4))%N in E.
 rewrite LpN_eq in D.
 pose proof (fz_cells p ltac:(lia)) as V. rewrite fzcl_eq. unfold p in *. lia.
Qed.
Local Open Scope Z_scope.
Lemma four_scale ka : (3<=ka)%nat -> exists z,Z.of_nat (PK ka)=4*z.
Proof.
 intro K. pose proof (lin3f14_gap.scale_four ka K) as M4.
 apply Nat.mod_divide in M4;[|lia]. destruct M4 as [z E]. exists (Z.of_nat z). lia.
Qed.
Theorem merged_word_cost ka :
 (3<=ka)%nat ->
 let p:=(2*PK ka+1)%nat in let XX:=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka) in
 (N.of_nat (fzcl p)<=?8*LpF (p-1)+4*N.of_nat p+12)%N=true /\
 0<=Z.of_N (bneedG p)<=43*XX /\ Z.of_N (bneedG p) mod 4=0 /\
 0<=Z.of_N (lin3v07_zero.bnE p)<=171*XX /\ Z.of_N (lin3v07_zero.bnE p) mod 4=0.
Proof.
 intros K p XX.
 pose proof (merged_cells ka K) as C. fold p in C.
 destruct (four_scale ka K) as [z Md].
 pose proof (pow4_L (p-1)) as L1. pose proof (pow4_L p) as L2.
 replace (Z.of_nat (S (p-1))) with (Z.of_nat (PK ka)+Z.of_nat (PK ka)+1) in L1 by (unfold p;lia).
 replace (Z.of_nat (S p)) with (Z.of_nat (PK ka)+Z.of_nat (PK ka)+2) in L2 by (unfold p;lia).
 rewrite !Z.pow_add_r in L1,L2 by lia. change (4^1) with 4 in L1. change (4^2) with 16 in L2.
 fold XX in L1,L2.
 pose proof (LpN_lin (p-1)) as D1.
 assert (Ep:Z.of_nat p=2*Z.of_nat (PK ka)+1) by (unfold p;lia).
 assert (B1:Z.of_N (bneedG p)=8*Z.of_N (LpN (p-1))-1-3*Z.of_nat p).
 { unfold bneedG. rewrite C,LpF_eq. lia. }
 assert (B2:Z.of_N (lin3v07_zero.bnE p)=8*Z.of_N (LpN p)-1-3*Z.of_nat p).
 { unfold lin3v07_zero.bnE. pose proof (frz_room0 p) as F. rewrite <-fzcl_eq,C in F.
   rewrite LpN_eq. lia. }
 assert (P1:(1<=p)%nat) by (unfold p;lia).
 pose proof (LpN_lin p) as D2.
 split;[apply N.leb_le;rewrite C,LpF_eq;lia|].
 split;[lia|]. split.
 { rewrite B1. replace (8*Z.of_N (LpN (p-1))-1-3*Z.of_nat p) with ((2*Z.of_N (LpN (p-1))-1-6*z)*4) by lia.
   apply Z.mod_mul. lia. }
 split;[lia|].
 rewrite B2. replace (8*Z.of_N (LpN p)-1-3*Z.of_nat p) with ((2*Z.of_N (LpN p)-1-6*z)*4) by lia.
 apply Z.mod_mul. lia.
Qed.
(* DERIVED, no fit: the bill of the merged token *)
Theorem paid_form ka x : (3<=ka)%nat ->
 mergePaid ka x=shortE (PK ka-1) (PK ka) (mergeTok ka x)+6*Z.of_nat (PK ka)+12.
Proof.
 intro K. unfold mergePaid,shortCost. cbv zeta. pose proof (regP ka K) as R. pose proof (proj1 R) as Big.
 replace (PK ka-1+PK ka+3)%nat with (S (2*PK ka+1)) by lia.
 rewrite lin3e35_cst.psiE_gen.
 pose proof (lin3e35_cst.cOv_gen (2*PK ka+1)) as C. pose proof (kap_deep ka K) as E.
 replace (2*PK ka+2)%nat with (S (2*PK ka+1)) in E by lia. rewrite E in C. lia.
Qed.
Theorem merged_bill ka x : (3<=ka)%nat -> 0<=mergeAim ka x -> 2*mergeAim ka x<scale (PK ka) ->
 let X:=scale (PK ka) in let P:=Z.of_nat (PK ka) in
 0<=mergePaid ka x<=256*(X*X)+18*P+40 /\ mergePaid ka x mod 4=0 /\
 24*X<=mergeStart ka x<=4096*(X*X) /\ mergeStart ka x mod 4=2.
Proof.
 intros K Pos Low X P. rewrite (paid_form ka x K).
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
 assert (H2:0<=X*Y) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H3:X*(2*Y)<=X*X) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H4:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P0:0<=P) by (unfold P;lia).
 replace (Z.of_nat (n-1)) with (P-1) by (unfold P;lia).
 replace (Z.of_nat (n-1+n+3)) with (2*P+2) by (unfold P;lia).
 assert (Bd:16*(X*X)<=shortE (n-1) n T<=250*(X*X)).
 { rewrite ESh. replace (X*(Y+6*Z.of_N (LpN n)-6)) with (X*Y+2*(X*(3*Z.of_N (LpN n)))-6*X) by ring. rewrite H1.
   replace (X*(4*X-1)) with (4*(X*X)-X) by ring.
   clear - EcK H2 H3 H4 EB. set (XX:=X*X) in *. set (XY:=X*Y) in *. replace (X*(2*Y)) with (2*XY) in H3 by (unfold XY;ring). lia. }
 split;[lia|]. split.
 { change (Z.of_nat n) with P. rewrite Ev,Md. replace (4*v+6*(4*z)+12) with ((v+6*z+3)*4) by ring. apply Z.mod_mul. lia. }
 split;[lia|].
 change (Z.of_nat n) with P. rewrite Ev,Ec,T4,Md. match goal with |- ?e mod 4=2 =>
  replace e with (2+(v+c+2*z-(8*X-3*(4*z)-4-x)-2*z+4*z+3)*4) by ring end.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
