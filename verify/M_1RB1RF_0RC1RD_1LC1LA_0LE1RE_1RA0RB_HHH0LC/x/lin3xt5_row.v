From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3w08_pow lin3w11_mass lin3xg8_pow lin3xg8_reg lin3ex6u_fast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log.
Import ListNotations.
Local Open Scope Z_scope.
(* lin3xt5_row: THE ROW TESTS IN LOGARITHMS.  lent: brackets (lin3xt5_log) of the eight numbers of a table entry of lin3w48_fast.  good e le: they are brackets of the entry's own (rounded) numbers.
   Each test ..L le = true implies the old test ..E e = true.  A test is one or two products of a date by a logarithm instead of two to four power ladders. *)
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Record lent := { lMU:Z; lLU:Z; lMD:Z; lLD:Z; lKU:Z; lKL:Z; lTD:Z; lTU:Z }.
(* short logarithms of small numbers: exponent 2^20 *)
Definition bU (n:positive) (f:fl) : Z := let g:=lin3xg8_pow.powUq f n in snd g+Z.log2 (fst g)+1.
Definition bD (n:positive) (f:fl) : Z := let g:=lin3xg8_pow.powDq f n in snd g+Z.log2 (fst g).
Definition cU (f:fl) : Z := bU 1048576 f.
Definition cD (f:fl) : Z := bD 1048576 f.
Lemma val_top f : 1<=fst f -> 0<=snd f -> val f<=2^(snd f+Z.log2 (fst f)+1).
Proof.
 intros A B. unfold val. pose proof (Z.log2_nonneg (fst f)). replace (snd f+Z.log2 (fst f)+1) with (Z.succ (Z.log2 (fst f))+snd f) by lia. rewrite Z.pow_add_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. pose proof (Z.log2_spec (fst f) ltac:(lia)). lia.
Qed.
Lemma val_bot f : 1<=fst f -> 0<=snd f -> 2^(snd f+Z.log2 (fst f))<=val f.
Proof.
 intros A B. unfold val. pose proof (Z.log2_nonneg (fst f)). rewrite Z.add_comm,Z.pow_add_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. pose proof (Z.log2_spec (fst f) ltac:(lia)). lia.
Qed.
Lemma UB_self f : pos f -> UB (val f) f. Proof. intros (A & B). split;[split;lia|lia]. Qed.
Lemma LB_self f : pos f -> LB (val f) f. Proof. intros (A & B). split;[split;lia|lia]. Qed.
Lemma UBpos x f : 1<=x -> UB x f -> pos f.
Proof. intros X ((A & B) & H). split;[|exact B]. unfold val in H. pose proof (Z.pow_nonneg 2 (snd f) ltac:(lia)). nia. Qed.
Lemma bU_ok n f : pos f -> (val f)^Z.pos n<=2^bU n f.
Proof.
 intro H. unfold bU. cbv zeta. rewrite lin3xg8_pow.powUq_ok. pose proof (powU_ok (val f) f n ltac:(pose proof (val_pos f H);lia) (UB_self f H)) as U.
 assert (O:pos (powU f n)). { refine (UBpos _ _ _ U). rewrite <-(Z.pow_1_l (Z.pos n)) by lia. apply Z.pow_le_mono_l. pose proof (val_pos f H). lia. }
 apply (Z.le_trans _ _ _ (proj2 U)). exact (val_top _ (proj1 O) (proj2 O)).
Qed.
Lemma ladder_pos W f n : 2<=W -> pos f -> pos (powDW W f n).
Proof.
 intros H F. induction n as [q IH|q IH|];cbn [powDW];cbv zeta;[| |exact F].
 - exact (proj1 (dnW_shape W _ H (proj1 (mulF_pos _ _ F (proj1 (dnW_shape W _ H (proj1 (mulF_pos _ _ IH IH)))))))).
 - exact (proj1 (dnW_shape W _ H (proj1 (mulF_pos _ _ IH IH)))).
Qed.
Lemma bD_ok n f : pos f -> 0<=bD n f /\ 2^bD n f<=(val f)^Z.pos n.
Proof.
 intro H. unfold bD. cbv zeta. rewrite lin3xg8_pow.powDq_ok. pose proof (powD_ok (val f) f n (LB_self f H)) as U.
 assert (O:pos (powD f n)). { unfold powD. cbv zeta. apply ladder_pos;[unfold expW;lia|]. exact (proj1 (dnW_shape (expW n) _ ltac:(unfold expW;lia) H)). }
 split;[pose proof (Z.log2_nonneg (fst (powD f n)));destruct O;lia|].
 refine (Z.le_trans _ _ _ (val_bot _ (proj1 O) (proj2 O)) (proj2 U)).
Qed.
Definition c4097 : Z := Eval vm_compute in cU (4097,0).
Definition c4095 : Z := Eval vm_compute in cD (4095,3).
Definition c1022 : Z := Eval vm_compute in cD (1022,24).
Definition c61440 : Z := Eval vm_compute in cU (61440,0).
Definition c360360 : Z := Eval vm_compute in cD (360360,0).
Definition c5 : Z := Eval vm_compute in cU (5,0).
Definition c32771 : Z := Eval vm_compute in cU (32771,0).
Definition c3072 : Z := Eval vm_compute in cD (3072,0).
Definition c16336 : Z := Eval vm_compute in cD (16336,0).
Definition c16336u : Z := Eval vm_compute in cU (16336,4).
Definition c4095l : Z := Eval vm_compute in cD (4095*16336,3).
Section Prec.
Variable p : Z.
Hypothesis p_low0 : 140<=p.
Local Lemma p_low : 130<=p. Proof. lia. Qed.
Hypothesis p_high : p<=1022.
Local Notation P := (2^p).
Local Notation Q := (2^(p-20)).
Local Notation E := (Er p).
Local Notation up := (up p).
Local Notation dn := (dn p).
Local Notation up_mul := (up_mul p p_low p_high).
Local Notation dn_mul := (dn_mul p p_low p_high).
Lemma split_P : P=1048576*Q. Proof. change 1048576 with (2^20). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma Q_pos : 0<Q. Proof. apply Z.pow_pos_nonneg;lia. Qed.
Lemma up_scale n R f : P=Z.pos n*R -> 0<=R -> pos f -> up f (bU n f*R).
Proof.
 intros EP R0 H. split;[exact H|]. pose proof (bU_ok n f H) as B. pose proof (val_pos f H) as V.
 assert (C:0<=bU n f).
 { destruct (Z.lt_ge_cases (bU n f) 0) as [L|L];[|exact L]. exfalso. rewrite (Z.pow_neg_r 2 _ L) in B. pose proof (Z.pow_pos_nonneg (val f) (Z.pos n) ltac:(lia) ltac:(lia)). lia. }
 rewrite EP,Z.pow_mul_r,(Z.pow_mul_r 2) by lia. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B].
Qed.
Lemma dn_scale n R f : P=Z.pos n*R -> 0<=R -> pos f -> dn f (bD n f*R).
Proof.
 intros EP R0 H. split;[exact H|]. destruct (bD_ok n f H) as (C & B).
 rewrite Z.max_r by (apply Z.mul_nonneg_nonneg;assumption). rewrite EP,Z.pow_mul_r,(Z.pow_mul_r _ (Z.pos n)) by lia. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B].
Qed.
Lemma up_small f c : pos f -> c=cU f -> up f (c*Q).
Proof. intros H ->. unfold cU. exact (up_scale 1048576 Q f split_P (Z.lt_le_incl _ _ Q_pos) H). Qed.
Lemma dn_small f c : pos f -> c=cD f -> dn f (c*Q).
Proof. intros H ->. unfold cD. exact (dn_scale 1048576 Q f split_P (Z.lt_le_incl _ _ Q_pos) H). Qed.
Lemma leZ_sum f1 f2 g1 g2 a1 a2 b1 b2 : up f1 a1 -> up f2 a2 -> dn g1 b1 -> dn g2 b2 -> a1+a2+1<=b1+b2-1 -> lin3w48_fast.leZ (mulU f1 f2) (mulD g1 g2)=true.
Proof. intros A B C D L. exact (leZ_log p p_low _ _ _ _ _ _ (up_mul _ _ _ _ A B) (dn_mul _ _ _ _ C D) (proj1 A) (proj1 B) (proj1 C) (proj1 D) L). Qed.
Definition good (e:ent) (l:lent) : Prop :=
 up (eMU e) (lMU l) /\ up (eLU e) (lLU l) /\ dn (eMD e) (lMD l) /\ dn (eLD e) (lLD l) /\ up (eKU e) (lKU l) /\ dn (eKL e) (lKL l) /\ dn (eTD e) (lTD l) /\ up (eTU e) (lTU l).
Definition gUL (l:lent) (U I:Z) : Z := lLU l*U+((lMU l-lLU l-P*2)*I+P*2*I)+2*E+1.
Definition gDL (l:lent) (U I:Z) : Z := lLD l*U+((lMD l-lLD l-P*2)*I+P*2*I)-2*E-1.
Definition inU (U I:Z) : bool := fits p U &&& (0<=?I) &&& (I<=?U).
Definition safeL (l:lent) (H:Z) : bool := inU H (H/2) &&& (c4097*Q+(gUL l H (H/2)+lKU l+1)+1<=?P*10+lTD l-1).
Definition zeroL (l:lent) (U:Z) : bool := fits p U &&& (P*12+(lLU l*U+E+lKU l+1)+1<=?c4095*Q+lTD l-1).
Definition highL (l:lent) (U I:Z) : bool := inU U I &&& (P*4+lTU l+1<=?gDL l U I+lKL l-1).
Definition overL (l:lent) (U I:Z) : bool := inU U I &&& (P+lTU l+1<=?gDL l U I+lKL l-1).
Definition underL (l:lent) (U I:Z) : bool := inU U I &&& (c61440*Q+(gUL l U I+lKU l+1)+1<=?c360360*Q+lTD l-1).
Definition over3L (l:lent) (U I:Z) : bool := inU U I &&& (c5*Q+lTU l+1<=?P*4+(gDL l U I+lKL l-1)-1).
Definition tollL (l:lent) (U I:Z) : bool := inU U I &&& (c32771*Q+lTU l+1<=?c3072*Q+(gDL l U I+lKL l-1)-1).
Definition tightL (l:lent) (U I:Z) : bool := inU U I &&& (c5*Q+(gUL l U I+lKU l+1)+1<=?c16336*Q+lTD l-1).
Definition highLL (l:lent) (U I:Z) : bool := inU U I &&& (c16336u*Q+lTU l+1<=?gDL l U I+lKL l-1).
Definition zeroLL (l:lent) (U:Z) : bool := fits p U &&& (P*12+(lLU l*U+E+lKU l+1)+1<=?c4095l*Q+lTD l-1).
Definition cornL (j:nat) (l l2:lent) (U I X:Z) : bool := inU U I &&&
 (P*39+((7*lLU l+E)+(gUL l2 U I+((lMU l+(3*lLU l+E)+1)+lKU l+1)+1)+1)+1<=?c16336*Q+(P*(36+16*Z.of_nat j)+P*X-1)-1).
Lemma inU_ok U I : inU U I=true -> 0<=I<=U /\ 0<=U /\ Z.log2 U+130<=p /\ Z.log2 I+130<=p /\ Z.log2 (U-I)+130<=p.
Proof.
 unfold inU. intro H. destruct (fits p U) eqn:F;[|discriminate]. destruct (Z.leb_spec 0 I) as [A|A];[|discriminate]. apply Z.leb_le in H. destruct (fits_ok p U F) as (N & L).
 pose proof (Z.log2_le_mono I U H). pose proof (Z.log2_le_mono (U-I) U ltac:(lia)). lia.
Qed.
Lemma two_nn a : 0<=a -> up (1,a) (P*a) /\ dn (1,a) (P*a).
Proof. intro A. rewrite Z.mul_comm. split;[exact (up_two p p_low a A)|exact (dn_two p p_low p_high a A)]. Qed.
Section Tests.
Variables (e:ent) (l:lent).
Hypothesis G : good e l.
Lemma up_g U I : inU U I=true -> up (gUe e U I) (gUL l U I).
Proof.
 intro H. destruct (inU_ok U I H) as (R & N & A & B & C). destruct G as (M & L & _). unfold gUe.
 refine (up_mono p p_low _ _ _ (up_mul _ _ _ _ (up_zp p p_low p_high _ _ I ltac:(lia) B M) (up_zp p p_low p_high _ _ (U-I) ltac:(lia) C L)) _). unfold gUL. ring_simplify. lia.
Qed.
Lemma dn_g U I : inU U I=true -> dn (gDe e U I) (gDL l U I).
Proof.
 intro H. destruct (inU_ok U I H) as (R & N & A & B & C). destruct G as (_ & _ & M & L & _). unfold gDe.
 refine (dn_mono p p_low _ _ _ (dn_mul _ _ _ _ (dn_zp p p_low p_high _ _ I ltac:(lia) B M) (dn_zp p p_low p_high _ _ (U-I) ltac:(lia) C L)) _). unfold gDL. ring_simplify. lia.
Qed.
Ltac both H A := match type of H with (?a &&& ?b)=true => destruct a eqn:A;[|discriminate H] end.
Ltac sm := split;cbn [fst snd];lia.
Ltac cst := match goal with |- lin3xt5_log.up _ (1,?n) _ => exact (proj1 (two_nn n ltac:(lia))) | |- lin3xt5_log.dn _ (1,?n) _ => exact (proj2 (two_nn n ltac:(lia)))
 | |- lin3xt5_log.up _ _ _ => apply up_small;[sm|vm_compute;reflexivity] | |- lin3xt5_log.dn _ _ _ => apply dn_small;[sm|vm_compute;reflexivity] end.
Ltac fin H := rewrite (proj2 (Z.leb_le _ _) H).
Variable X : Z.
Hypothesis X0 : 0<=X.
Lemma X_t : (0<=?X)=true. Proof. apply Z.leb_le. exact X0. Qed.
Lemma safe_l H0 : safeL l H0=true -> safeE e H0 X=true.
Proof.
 intro H. unfold safeL in H. both H A. apply Z.leb_le in H. unfold safeE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);cst.
Qed.
Lemma zp_l U : fits p U=true -> up (zpU (eLU e) U) (lLU l*U+E).
Proof. intro A. destruct (fits_ok p U A) as (N & L). rewrite Z.mul_comm. exact (up_zp p p_low p_high _ _ U N L (proj1 (proj2 G))). Qed.
Lemma zero_l U : zeroL l U=true -> zeroE e U X=true.
Proof.
 intro H. unfold zeroL in H. both H A. apply Z.leb_le in H. unfold zeroE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (zp_l _ A) KU) _ TD H);cst.
Qed.
Lemma high_l U I : highL l U I=true -> highE e U I X=true.
Proof.
 intro H. unfold highL in H. both H A. apply Z.leb_le in H. unfold highE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU (dn_g _ _ A) KL H);cst.
Qed.
Lemma over_l U I : overL l U I=true -> overE e U I X=true.
Proof.
 intro H. unfold overL in H. both H A. apply Z.leb_le in H. unfold overE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU (dn_g _ _ A) KL H).
 split;[sm|]. unfold val. cbn [fst snd]. change (2*2^0) with 2. lia.
Qed.
Lemma under_l U I : underL l U I=true -> underE e U I X=true.
Proof.
 intro H. unfold underL in H. both H A. apply Z.leb_le in H. unfold underE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);cst.
Qed.
Lemma over3_l U I : over3L l U I=true -> over3E e U I X=true.
Proof.
 intro H. unfold over3L in H. both H A. apply Z.leb_le in H. unfold over3E. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU _ (dn_mul _ _ _ _ (dn_g _ _ A) KL) H);[cst|].
 split;[sm|]. unfold val. cbn [fst snd]. change (16*2^0) with (2^4). pose proof (P_nn p p_low). rewrite <-Z.pow_mul_r by lia. rewrite Z.max_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma toll_l U I : tollL l U I=true -> tollE e U I X=true.
Proof.
 intro H. unfold tollL in H. both H A. apply Z.leb_le in H. unfold tollE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU _ (dn_mul _ _ _ _ (dn_g _ _ A) KL) H);cst.
Qed.
Lemma tight_l U I : tightL l U I=true -> lin3ex6u_fast.tightE e U I X=true.
Proof.
 intro H. unfold tightL in H. both H A. apply Z.leb_le in H. unfold lin3ex6u_fast.tightE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);cst.
Qed.
Lemma highL_l U I : highLL l U I=true -> lin3ex6u_fast.highLE e U I X=true.
Proof.
 intro H. unfold highLL in H. both H A. apply Z.leb_le in H. unfold lin3ex6u_fast.highLE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU (dn_g _ _ A) KL H);cst.
Qed.
Lemma zeroL_l U : zeroLL l U=true -> lin3ex6u_fast.zeroLE e U X=true.
Proof.
 intro H. unfold zeroLL in H. both H A. apply Z.leb_le in H. unfold lin3ex6u_fast.zeroLE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (zp_l _ A) KU) _ TD H);cst.
Qed.
End Tests.
Lemma corn_l j e l e2 l2 X U I : good e l -> good e2 l2 -> 0<=X -> cornL j l l2 U I X=true -> lin3ex6u_fast.cornE j e e2 U I X=true.
Proof.
 intros G G2 X0 H. unfold cornL in H. destruct (inU U I) eqn:A;[|discriminate H]. apply Z.leb_le in H. unfold lin3ex6u_fast.cornE. rewrite (proj2 (Z.leb_le _ _) X0).
 pose proof G as (M & L & _ & _ & KU & _).
 pose proof p_low as PL. refine (leZ_sum _ _ _ _ _ _ _ _ (proj1 (two_nn 39 ltac:(lia))) (up_mul _ _ _ _ (up_pow p p_low p_high _ _ 7 _ L) (up_mul _ _ _ _ (up_g e2 l2 G2 U I A) (up_mul _ _ _ _ (up_mul _ _ _ _ M (up_pow p p_low p_high _ _ 3 _ L)) KU)))
  _ (dn_mul _ _ _ _ (proj2 (two_nn _ _)) (proj2 (two_nn X X0))) H).
 all:first [change (Z.log2 7) with 2;lia|change (Z.log2 3) with 1;lia|lia|apply dn_small;[split;cbn [fst snd];lia|vm_compute;reflexivity]].
Qed.
End Prec.
