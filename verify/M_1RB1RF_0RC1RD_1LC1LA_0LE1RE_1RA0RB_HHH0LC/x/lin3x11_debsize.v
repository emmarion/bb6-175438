From L3 Require lin3e131_fz lin3e38_lvk lin3e702_origin lin3e772_res lin3e98_frz0 lin3v07_zero lin3x10_contact lin3x10_num.
From Coq Require Import Lia.
From L3 Require Import lin3c2_phi.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e9_inv.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e51_wakef.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_law lin3e17_bval lin3e27_merge lin3m2_ahalf lin3e20_zone lin3e35_kap lin3e35_cst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation X K := (4 ^ Z.of_nat K).
Lemma cw_dsum w : N.to_nat (cellsW w)=dsum (dg w).
Proof. induction w as [|x w IH]; [reflexivity|]. change (x::w) with ([x]++w). rewrite lin3e15_psi.cellsW_app'. cbn [app dg]. rewrite N2Nat.inj_add, IH. destruct x; reflexivity. Qed.
Lemma kap_step n : (1<=n)%nat -> kapG 1 (S n)=(1+kapG 2 n)%N.
Proof.
 intro H. pose proof (LpN_ge5 n H) as L. change (S n) with (1+n)%nat.
 rewrite kapG_split by (cbn [Nat.add];rewrite ?LpN_S;lia). reflexivity.
Qed.
Lemma bnE_closed p : (1<=p)%nat -> Z.of_N (lin3v07_zero.bnE p)=8*Z.of_N (LpN p)-2*Z.of_nat p+1-Z.of_N (kapG 2 p).
Proof.
 intro H. unfold lin3v07_zero.bnE. pose proof (lin3e98_frz0.frz_room0 p) as F.
 rewrite <-lin3e51_wakef.fzcl_eq,(lin3e131_fz.fzcl_dsum p H) in F.
 assert (E:Z.of_N (kapG 2 p)=Z.of_nat (dsum (dg (blk p (Lp p-2))))).
 { unfold kapG. rewrite <-cw_dsum,<-blkN_eq. pose proof (Lp_ge5 p H). rewrite (LpN_eq p).
   replace (N.of_nat (Lp p-2)) with (N.of_nat (Lp p)-2)%N by lia. rewrite N_nat_Z. reflexivity. }
 rewrite nat_N_Z,(LpN_eq p),nat_N_Z. lia.
Qed.
Section Size.
Variable K : nat.
Hypothesis HK : (12<=K)%nat.
Variable z : Z.
Let k3:=Z.of_N (kapG 3 K).
Lemma gap_closed :
 15*lin3x10_contact.mergeGap K z =
 15*((128*X K+1)*z) - 480*(X K*(12*Z.of_N (LpN K)-8*Z.of_nat K-11-4*k3-Z.of_N (kapG 1 (S K))+Z.of_N (kapG 2 K)+16*X K))
 + 256*(16*(X K*X K))-3840*X K-256+15*(1024*(X K*X K))
 + 15*(12*Z.of_N (LpN K)+4*Z.of_nat K+33+Z.of_N (kapG 1 (S K))+k3-Z.of_N (kapG 2 K)-16*X K+Z.of_N (qK K)).
Proof.
 assert (HK1:(1<=K)%nat) by (clear - HK;lia).
 unfold lin3x10_contact.mergeGap,lin3e27_merge.OGc,lin3e17_bval.CB,k3.
 rewrite lin3e702_origin.origin_shift,(lin3x10_num.Cw_gen K HK1),(KR_KU K HK1),(KU_closed K HK1),kap_kapG.
 pose proof (lin3e17_law.cK_closed K) as EC.
 cbn [hdd regN]. unfold offR. cbn [isOdd N.eqb Pos.eqb]. replace (S K-1)%nat with K by lia.
 replace (2*S K-3)%nat with (2*K-1)%nat by lia.
 assert (E16:16^Z.of_nat K=X K*X K) by (change 16 with (4*4) at 1;rewrite Z.pow_mul_l;reflexivity).
 assert (E2:4*4^Z.of_nat (2*K-1)=X K*X K).
 { rewrite <-Z.pow_add_r by lia. rewrite <-Z.pow_succ_r by lia. f_equal. lia. }
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in * by lia. rewrite E16 in EC.
 set (x:=X K) in *. set (y:=4^Z.of_nat (2*K-1)) in *. set (cc:=lin3e17_law.cK K) in *. clearbody cc y x.
 set (l:=Z.of_N (LpN K)) in *. set (a:=Z.of_N (kapG 1 (S K))). set (b:=Z.of_N (kapG 2 K)). set (c:=Z.of_N (kapG 3 K)).
 change (Z.of_nat 1) with 1. change (Z.of_N 1) with 1.
 replace (x*x) with (4*y) by lia. assert (Ecc:15*cc=8*(16*(4*y))-30*(4*x)-8) by lia.
 unfold Z.succ. apply Zminus_eq. transitivity (32*(15*cc-(8*(16*(4*y))-30*(4*x)-8)));[ring|lia].
Qed.
Lemma gap_mod P x : P=S K -> z=lin3x10_contact.evenRest P K x+6 -> lin3x10_contact.evenRest P K x mod 4=2 ->
 lin3x10_contact.mergeGap K z mod 4=0.
Proof.
 intros -> Ez Er. assert (HK1:(1<=K)%nat) by (clear - HK;lia).
 pose proof gap_closed as G. unfold lin3x10_contact.evenRest in *. rewrite (KR_KU K HK1),(KU_closed K HK1),kap_kapG,LpN_S in *.
 pose proof (lin3e17_law.qK_closed K) as Q. pose proof (kap_step K HK1) as S1.
 unfold k3 in G. rewrite S1 in G. rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in Q by lia.
 assert (Xm:exists t,X K=4*t).
 { exists (4^Z.of_nat (K-1)). rewrite <-Z.pow_succ_r by lia. f_equal. lia. }
 destruct Xm as (t & Et). rewrite Et in *. clear Et S1 HK1.
 set (M:=lin3x10_contact.mergeGap K z) in *. set (lw:=lin3x10_contact.lowPrice (S K) K x) in *. clearbody M lw.
 set (c:=Z.of_N (kapG 3 K)) in *. clearbody c.
 set (b:=Z.of_N (kapG 2 K)) in *. rewrite N2Z.inj_add in G. fold b in G. clearbody b.
 rewrite N2Z.inj_add,N2Z.inj_mul in Ez,Er.
 set (l:=Z.of_N (LpN K)) in *. set (k:=Z.of_nat K) in *. set (u:=Z.of_N (qK K)) in *. clearbody l k u.
 change (Z.of_N 1) with 1 in *. change (Z.of_N 4) with 4 in *. clear k3.
 assert (E:exists w,15*M=15*(z+12*l+4*k+33+(1+b)+c-b-16*(4*t)+u)+4*w).
 { exists (15*(128*(t*z))-480*(t*(12*l-8*k-11-4*c-(1+b)+b+16*(4*t)))+64*(16*(4*t*(4*t)))-3840*t-64+15*(256*(4*t*(4*t)))). rewrite G. ring. }
 destruct E as (w & E). clear - E Q Er Ez. lia.
Qed.
Lemma gap_big : 0<=z -> 4*X K<=lin3x10_contact.mergeGap K z.
Proof.
 intro Z0. pose proof gap_closed as G. unfold k3 in G.
 pose proof (pow4_L K) as EL. pose proof (kapG_le 1 (S K)) as B1. pose proof (kapG_le 2 K) as B2. pose proof (kapG_le 3 K) as B3.
 pose proof (lin3e38_lvk.p4_lin K ltac:(lia)) as Pl.
 assert (Big:16777216<=X K) by (change 16777216 with (4^12);apply Z.pow_le_mono_r;lia).
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in EL by lia.
 set (M:=lin3x10_contact.mergeGap K z) in *. clearbody M.
 set (x:=X K) in *. clearbody x. set (l:=Z.of_N (LpN K)) in *.
 set (a:=Z.of_N (kapG 1 (S K))) in *. set (b:=Z.of_N (kapG 2 K)) in *. set (c:=Z.of_N (kapG 3 K)) in *. set (u:=Z.of_N (qK K)) in *.
 assert (A:0<=a<=3*Z.of_nat K+3) by (unfold a;lia). assert (B:0<=b<=3*Z.of_nat K) by (unfold b;lia). assert (C:0<=c) by (unfold c;lia).
 assert (U:0<=u) by (unfold u;lia). clearbody a b c u l. set (k:=Z.of_nat K) in *. assert (K0:0<=k) by (unfold k;lia). clearbody k. clear HK k3.
 assert (Zx:0<=x*z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (S0':12*l-8*k-11-4*c-a+b+16*x<=32*x) by lia.
 assert (Sx:x*(12*l-8*k-11-4*c-a+b+16*x)<=x*(32*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:16777216*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace ((128*x+1)*z) with (128*(x*z)+z) in G by ring. replace (x*(32*x)) with (32*(x*x)) in Sx by ring. lia.
Qed.
Lemma rest_top : 15*lin3e772_res.offset K false (KR K) z<=112*X K -> z<=8*X K.
Proof.
 intro H. rewrite (lin3x10_num.offset_gen K z ltac:(lia)) in H.
 pose proof (kapG_le 2 K) as B2. pose proof (lin3e38_lvk.p4_lin K ltac:(lia)) as Pl. lia.
Qed.
Lemma gap_top : 0<=z -> z<=8*X K -> lin3x10_contact.mergeGap K z<=4096*(X K*X K).
Proof.
 intros Z0 Z1. pose proof gap_closed as G. unfold k3 in G.
 pose proof (pow4_L K) as EL. pose proof (kapG_le 1 (S K)) as B1. pose proof (kapG_le 2 K) as B2. pose proof (kapG_le 3 K) as B3.
 pose proof (lin3e38_lvk.p4_lin K ltac:(lia)) as Pl. pose proof (lin3e17_law.qK_closed K) as Q.
 assert (Big:16777216<=X K) by (change 16777216 with (4^12);apply Z.pow_le_mono_r;lia).
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in * by lia.
 set (M:=lin3x10_contact.mergeGap K z) in *. clearbody M.
 set (x:=X K) in *. clearbody x. set (l:=Z.of_N (LpN K)) in *.
 set (a:=Z.of_N (kapG 1 (S K))) in *. set (b:=Z.of_N (kapG 2 K)) in *. set (c:=Z.of_N (kapG 3 K)) in *. set (u:=Z.of_N (qK K)) in *.
 assert (A:0<=a<=3*Z.of_nat K+3) by (unfold a;lia). assert (B:0<=b) by (unfold b;lia). assert (C:0<=c<=3*Z.of_nat K) by (unfold c;lia).
 clearbody a b c u l. set (k:=Z.of_nat K) in *. assert (K0:0<=k) by (unfold k;lia). clearbody k. clear HK k3.
 assert (Zx:x*z<=x*(8*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S0':0<=12*l-8*k-11-4*c-a+b+16*x) by lia.
 assert (Sx:0<=x*(12*l-8*k-11-4*c-a+b+16*x)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (X2:16777216*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace ((128*x+1)*z) with (128*(x*z)+z) in G by ring. replace (x*(8*x)) with (8*(x*x)) in Zx by ring. lia.
Qed.
Lemma run_mod g : (lin3v07_zero.bnE (2*K+3)<=Z.to_N (Z.of_N g-4-lin3x10_contact.wordCost K z))%N ->
 Z.of_N g mod 4=3 ->
 Z.of_N (Z.to_N (Z.of_N g-4-lin3x10_contact.wordCost K z)-lin3v07_zero.bnE (2*K+3)) mod 4=3.
Proof.
 intros L G. pose proof (bnE_closed (2*K+3) ltac:(lia)) as Bn. pose proof (kap_step (2*K+3) ltac:(lia)) as S1.
 assert (Pos:0<Z.of_N (lin3v07_zero.bnE (2*K+3))).
 { rewrite Bn. pose proof (kapG_le 2 (2*K+3)). pose proof (pow4_L (2*K+3)) as E.
   pose proof (lin3e38_lvk.p4_lin (S (2*K+3)) ltac:(lia)). lia. }
 rewrite N2Z.inj_sub by exact L. rewrite Z2N.id by lia. rewrite Bn. clear L Pos Bn.
 unfold lin3x10_contact.wordCost,lin3e27_merge.PEc.
 replace (PEof K) with (S (2*K+3)) by (unfold PEof;lia).
 rewrite psiE_gen. pose proof (cOv_gen (2*K+3)) as Eo. rewrite S1 in Eo.
 set (cv:=Z.of_nat (lin3m2_ahalf.cOv (S (2*K+3)))) in *. clearbody cv.
 set (k1:=Z.of_N (kapG 1 (2*K+3))) in *. set (k2:=Z.of_N (kapG 2 (2*K+3))) in *.
 rewrite N2Z.inj_add in Eo. fold k2 in Eo. clearbody k1 k2. change (Z.of_N 1) with 1 in Eo.
 set (l:=Z.of_N (LpN (2*K+3))). clearbody l. cbn [hdd].
 replace (128*X K*z) with (4*(32*X K*z)) by ring. set (e1:=32*X K*z). clearbody e1.
 set (e2:=X (S K-1)*(KR K+Cw (S K) false)-lin3e17_law.cK (S K-1)). clearbody e2.
 set (e3:=X (2*S K-3)). clearbody e3. change (Z.of_nat 1) with 1.
 clear HK k3. lia.
Qed.
Lemma cost_low : 0<=z -> -1024*(X K*X K)<=lin3x10_contact.wordCost K z.
Proof.
 intro Z0. assert (HK1:(1<=K)%nat) by lia. unfold lin3x10_contact.wordCost,lin3e27_merge.PEc.
 rewrite lin3e702_origin.origin_shift,(lin3x10_num.Cw_gen K HK1),(KR_KU K HK1),(KU_closed K HK1),kap_kapG.
 pose proof (lin3e17_law.cK_closed K) as EC. pose proof (pow4_L K) as EL.
 pose proof (kapG_le 1 (S K)) as B1. pose proof (kapG_le 2 K) as B2. pose proof (kapG_le 3 K) as B3.
 replace (PEof K) with (S (2*K+3)) by (unfold PEof;lia). rewrite psiE_gen.
 pose proof (lin3e38_lvk.p4_lin K ltac:(lia)) as Pl.
 assert (Big:16777216<=X K) by (change 16777216 with (4^12);apply Z.pow_le_mono_r;lia).
 cbn [hdd]. replace (S K-1)%nat with K by lia. replace (2*S K-3)%nat with (2*K-1)%nat by lia.
 assert (Y0:0<=4^Z.of_nat (2*K-1)) by (apply Z.pow_nonneg;lia).
 assert (E16:16^Z.of_nat K=X K*X K) by (change 16 with (4*4) at 1;rewrite Z.pow_mul_l;reflexivity).
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in * by lia. rewrite E16 in EC. unfold Z.succ in *.
 set (y:=4^Z.of_nat (2*K-1)) in *. clearbody y. set (cc:=lin3e17_law.cK K) in *. clearbody cc.
 set (cv:=Z.of_nat (lin3m2_ahalf.cOv (S (2*K+3)))). assert (Cv:0<=cv) by (unfold cv;lia). clearbody cv.
 set (e:=Z.of_N (kapG 1 (2*K+3))). assert (Ce:0<=e) by (unfold e;lia). clearbody e. clear E16.
 set (x:=X K) in *. clearbody x. set (l:=Z.of_N (LpN K)) in *.
 set (a:=Z.of_N (kapG 1 (S K))) in *. set (b:=Z.of_N (kapG 2 K)) in *. set (c:=Z.of_N (kapG 3 K)) in *.
 assert (A:0<=a<=3*Z.of_nat K+3) by (unfold a;lia). assert (B:0<=b<=3*Z.of_nat K) by (unfold b;lia). assert (C:0<=c) by (unfold c;lia).
 clearbody a b c l. clear B1 B2 B3 k3 HK HK1.
 assert (Zx:0<=x*z) by (apply Z.mul_nonneg_nonneg;lia).
 set (s:=24*l-6*Z.of_nat K+2-3*c+(-12*l-2*Z.of_nat K-13-a-c+b+4*(4*x))).
 assert (S0':s<=32*x) by (unfold s;lia).
 assert (Sx:x*s<=x*(32*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:16777216*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 match goal with |- _ <= ?G => match G with context [x*?w-cc] => replace w with s by (unfold s;ring) end end.
 clearbody s. replace (x*(32*x)) with (32*(x*x)) in Sx by ring. replace (128*x*z) with (128*(x*z)) by ring. change (Z.of_nat 1) with 1. lia.
Qed.
End Size.
