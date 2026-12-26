From L3 Require lin3e270_range lin3e27_geo lin3e302_pure lin3e39_inst lin3e40_x lin3e41_tow lin3e570_ready lin3e581_range lin3e9_inv lin3h30_ladder lin3h32_band lin3h32_line lin3h36_four lin3h42_four lin3h42_rect lin3h51_adm lin3i27_rect lin3i31_base lin3i31_slack lin3i40_rows.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e9_inv lin3e27_geo lin3e302_pure lin3h32_band lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e270_range lin3h36_four lin3h42_rect lin3h42_four lin3h51_adm lin3i27_rect lin3i31_slack lin3i31_base lin3i40_rows.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Theorem rect_less e W x U K K' : rowRect e W x U K -> (K'<=K)%nat -> rowRect e W x U K'.
Proof.
 intros (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert) H.
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 split;[exact Hin|]. split;[|exact Hcert].
 intros u k v H1 H2 H3 M. exact (Htest u k v H1 H2 ltac:(lia) M).
Qed.
Lemma bern a (s:nat) : 3<=a -> 3*Z.of_nat s<=a -> a^Z.of_nat s*(a-3*Z.of_nat s)<=a*(a-3)^Z.of_nat s.
Proof.
 intros A. induction s as [|s IH];intro H.
 - change (Z.of_nat 0) with 0. rewrite !Z.pow_0_r. lia.
 - specialize (IH ltac:(lia)). rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   assert (P:0<=a^Z.of_nat s) by (apply Z.pow_nonneg;lia).
   assert (S:a*(a-3*Z.succ (Z.of_nat s))<=(a-3)*(a-3*Z.of_nat s)) by nia.
   revert IH P S. generalize (a^Z.of_nat s) ((a-3)^Z.of_nat s) (a-3*Z.of_nat s) (a-3*Z.succ (Z.of_nat s)). clear - A.
   intros p q u v IH P S.
   assert (T1:p*(a*v)<=p*((a-3)*u)) by (apply Z.mul_le_mono_nonneg_l;assumption).
   assert (T2:(a-3)*(p*u)<=(a-3)*(a*q)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact IH]).
   replace (a*p*v) with (p*(a*v)) by ring. replace (a*((a-3)*q)) with ((a-3)*(a*q)) by ring. lia.
Qed.
Lemma mu_pow l (s:nat) : 4<=l -> 3*Z.of_nat s<=2*l -> (4*l)^Z.of_nat s<=2*muL l^Z.of_nat s.
Proof.
 intros L H. pose proof (bern (4*l) s ltac:(lia) ltac:(lia)) as B. change (4*l-3) with (muL l) in B.
 assert (P:0<=(4*l)^Z.of_nat s) by (apply Z.pow_nonneg;lia).
 revert B P. generalize ((4*l)^Z.of_nat s) (muL l^Z.of_nat s). intros p q B P. nia.
Qed.
Lemma spare_gain l (U K s:nat) : 4<=l -> (1<=s)%nat -> (K+s<=U)%nat -> 3*Z.of_nat s<=2*l ->
 2^(2*Z.of_nat s-1)*cfL l U K<=cfL l U (K+s).
Proof.
 intros L S1 H S. pose proof (mu_pow l s L S) as M.
 rewrite Z.pow_mul_l in M. change 4 with (2^2) in M at 1. rewrite <-Z.pow_mul_r in M by lia.
 replace (2*Z.of_nat s) with (1+(2*Z.of_nat s-1)) in M by lia. rewrite Z.pow_add_r in M by lia. change (2^1) with 2 in M.
 unfold cfL. replace (U-K)%nat with (s+(U-(K+s)))%nat by lia. rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 assert (P1:0<=muL l^Z.of_nat K) by (apply Z.pow_nonneg;unfold muL;lia).
 assert (P2:0<=l^Z.of_nat (U-(K+s))) by (apply Z.pow_nonneg;lia).
 revert M P1 P2. generalize (2^(2*Z.of_nat s-1)) (l^Z.of_nat s) (muL l^Z.of_nat s) (muL l^Z.of_nat K) (l^Z.of_nat (U-(K+s))).
 clear. intros t a b p q M P1 P2.
 replace (t*(p*(a*q))) with ((t*a)*(p*q)) by ring. replace (p*b*q) with (b*(p*q)) by ring.
 apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;assumption|lia].
Qed.
Lemma spare_corner l (U K s:nat) W X : 4<=l -> (1<=s)%nat -> (K+s<=U)%nat -> 3*Z.of_nat s<=2*l -> 0<=W ->
 1*(cfL l U (K+s)*W)<=X -> 2^(2*Z.of_nat s-1)*(cfL l U K*W)<=X.
Proof.
 intros L S1 H S W0 C. pose proof (spare_gain l U K s L S1 H S) as G.
 rewrite Z.mul_assoc. refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ W0 G) _). lia.
Qed.
Theorem four_spare ka x U3 K3 U5 K5 (s:nat) :
 (9<=ka<=17)%nat -> rowRect (e4 ka 0) (W4 ka (lin3h30_ladder.coefAt 4 1)) x U3 K3 -> (K3<=U3)%nat ->
 1*(cfL (lamT 2) U3 K3*W4 ka (lin3h30_ladder.coefAt 4 1))<=2*lamT 2*4^Z.of_nat (dP (e4 ka 0)) ->
 (1<=s)%nat -> K3=(6+2*U5+s)%nat -> 3*Z.of_nat s<=2*lamT 2 -> (K5<=U5)%nat -> (16<=U3)%nat -> (12+4*U5<=U3)%nat ->
 2^40*1*4^Z.of_nat K5<=2^(2*Z.of_nat s-1)*lamT 2^Z.of_nat (U3-(12+4*U5)) ->
 priceInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   (W5 ka) (childClock (e4 ka 0) (x 0%nat)) (fun _=>U5) (fun _=>K5) (fun _=>1) 0.
Proof.
 intros K R HKU Cb S1 E Sm HK5 H16 HU Sl. pose proof lin3h42_four.lam4_sixteen as L4.
 assert (W0:0<=W4 ka (lin3h30_ladder.coefAt 4 1)) by exact (proj1 (proj2 (proj2 (proj2 (proj2 R))))).
 rewrite E in Cb,R,HKU.
 pose proof (spare_corner (lamT 2) U3 (6+2*U5) s _ _ ltac:(lia) S1 HKU Sm W0 Cb) as C.
 destruct (four_priceX ka 0 0 0 0 (lin3h30_ladder.coefAt 4 1) x U3 (6+2*U5) U5 K5 (2^(2*Z.of_nat s-1)) 1
   K (rect_less _ _ _ _ _ (6+2*U5) R ltac:(clear;lia)) ltac:(clear - HKU;lia) (Z.lt_le_incl _ _ (coef_pos 4 1)) (coef_div 4 1) C
   ltac:(lia) HK5 Sl H16 HU (le_n _)) as (R4 & C4).
 split;[exact R4|exact C4].
Qed.
Section Spare.
Variables (ka:nat) (x0:nat->Z) (Uf Kf sf:nat->nat).
Local Notation inv := (priceInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 ka) x0 Uf Kf (fun _=>1)).
Definition spareStep j : Prop :=
 (Kf j<=Uf j)%nat /\ (Kf (S j)<=Uf (S j))%nat /\ (16<=Uf j)%nat /\ (12+4*Uf (S j)<=Uf j)%nat /\
 (1<=sf j)%nat /\ Kf j=(6+2*Uf (S j)+sf j)%nat /\ 3*Z.of_nat (sf j)<=2*lamT (S (S (S j))) /\
 2^40*1*4^Z.of_nat (Kf (S j))<=2^(2*Z.of_nat (sf j)-1)*lamT (S (S (S j)))^Z.of_nat (Uf j-(12+4*Uf (S j))).
Theorem spare_next j : (9<=ka<=17)%nat -> (j<=27)%nat -> inv j -> spareStep j -> inv (S j).
Proof.
 intros K9 J (R & Cb) (HKU & HK1 & H16 & HU & S1 & E & Sm & Sl).
 assert (K6:(6<=ka)%nat) by (clear - K9;lia). destruct (row_shape ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as (c & h & a & b & w & Es).
 pose proof (row_lam ka lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as El.
 pose proof R as (_ & _ & _ & L4 & W0 & _).
 assert (DW:(15*W5 ka | 15*WG ka j)).
 { apply Z.mul_divide_mono_l. exact (WT_div ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 ka) x0 Uf Kf (fun _=>1) j). }
 assert (D2:(mZ (lin3e581_range.childH ka (S (2+j))) | 15*WG ka j)).
 { apply (Z.divide_trans _ (15*W5 ka));[|exact DW]. apply unit_aligned. unfold lin3e581_range.childH,lin3e270_range.span. lia. }
 assert (D1:(mZ (lin3e270_range.span ka (S (2+j))) | 15*WG ka j)).
 { apply (Z.divide_trans _ (mZ (lin3e581_range.childH ka (S (2+j)))));[|exact D2]. apply mZ_div. unfold lin3e581_range.childH. lia. }
 rewrite <-El in Sm,Sl. rewrite E in Cb,R. rewrite E in HKU.
 pose proof (spare_corner _ (Uf j) (6+2*Uf (S j)) (sf j) _ _ L4 S1 HKU Sm W0 Cb) as C.
 pose proof (rect_less _ _ _ _ _ (6+2*Uf (S j)) R ltac:(clear;lia)) as R'.
 pose proof (next_priceX ka (2+j) c h a b w 0 0 0 (WG ka j)
   (XT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x0 j) (Uf j) (6+2*Uf (S j)) (Uf (S j)) (Kf (S j)) (2^(2*Z.of_nat (sf j)-1)) 1) as T.
 cbv zeta in T. rewrite <-Es in T.
 change (towerD ka (S (2+j)) 0 0 0) with (rowG ka (S j)) in T.
 exact (T K6 ltac:(clear - J;lia) R' ltac:(clear - HKU;lia) C ltac:(lia) HK1 Sl D1 D2 H16 HU (le_n _)).
Qed.
End Spare.
