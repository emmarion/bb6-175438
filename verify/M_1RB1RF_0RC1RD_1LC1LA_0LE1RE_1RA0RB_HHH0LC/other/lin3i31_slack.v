From L3 Require lin3e39_inst lin3e41_fin lin3e41_tow lin3h32_line lin3h41_four lin3h57_corner lin3i27_rect.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e41_fin lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h41_four lin3h57_corner lin3i27_rect.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Open Scope Z_scope.
Lemma p2_weak a a' b b' x : P2 a b x -> (a<=a')%nat -> (b<=b')%nat -> P2 a' b' x.
Proof.
 unfold P2. intros [X0 X1] Ha Hb. split;[exact X0|]. apply (Z.le_trans _ _ _ X1).
 pose proof lam3_one as L.
 apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. lia.
 - apply Z.pow_le_mono_r;lia.
 - apply Z.pow_nonneg. lia.
 - apply Z.pow_le_mono_r;lia.
Qed.
Lemma p2_under a b A B X : P2 a b X -> (a<=A)%nat -> (b<=B)%nat -> X<=2^Z.of_nat A*lam3^Z.of_nat B.
Proof. intros H Ha Hb. exact (proj2 (p2_weak _ _ _ _ _ H Ha Hb)). Qed.
Lemma pow4_one c : (1<=4^c)%nat.
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Lemma lam_p2 k : P2 (2*4^k-2) (4^k) (lamT (S k)).
Proof.
 induction k as [|k IH].
 - exact p2_lam3.
 - rewrite lin3e41_fin.lamT_S.
   pose proof (lin3h41_four.lam_low (S k)) as L.
   apply (p2_weak _ _ _ _ _ (p2_next _ _ (lamT (S k)) ltac:(lia) IH)).
   + rewrite (Nat.pow_succ_r' 4 k). pose proof (pow4_one k). lia.
   + rewrite (Nat.pow_succ_r' 4 k). lia.
Qed.
Lemma lam_p2w k : P2 (2*4^k) (4^k) (lamT (S k)).
Proof. apply (p2_weak _ _ _ _ _ (lam_p2 k));lia. Qed.
Definition UfG (J j:nat) : nat := 18*4^(J-j)-6.
Definition KfG (J j:nat) : nat := 9*4^(J-j).
Definition AxG (J j:nat) : nat := 37*4^(S (S J))+15*(J-j)+13-16*4^(S (S j)).
Definition BxG (J j:nat) : nat := 18*4^(S (S J))-8*4^(S (S j)).
Definition BfG (J j:nat) : Z := 2^Z.of_nat (AxG J j)*lam3^Z.of_nat (BxG J j).
Lemma bf_p2 J j : P2 (AxG J j) (BxG J j) (BfG J j).
Proof.
 unfold P2,BfG. pose proof lam3_one. split;[|apply Z.le_refl].
 apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.
Lemma bf_one J j : 1<=BfG J j.
Proof.
 unfold BfG. pose proof lam3_one as L.
 assert (A:1<=2^Z.of_nat (AxG J j)) by (apply (Z.pow_le_mono_r 2 0);lia).
 assert (B:1<=lam3^Z.of_nat (BxG J j)).
 { apply (Z.le_trans _ (1^Z.of_nat (BxG J j)));[rewrite Z.pow_1_l;lia|apply Z.pow_le_mono_l;lia]. }
 nia.
Qed.
Local Open Scope nat_scope.
Lemma ar1 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(0+(2*(9*p)+(18*p-6)*(2*(4*q)))) <= 37*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (18*S p-6) with (18*p+12) by lia.
 replace ((18*p+12)*(2*(4*q))) with (144*(p*q)+96*q) by ring.
 replace (S p*q) with (p*q+q) by ring. assert (Z:16*p<=p*q) by nia. revert Z. generalize (p*q). intros z Z. lia.
Qed.
Lemma ar2 p q : 1<=p -> 16<=q -> 0+8*q+(0+(0+(18*p-6)*(4*q))) <= 18*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (18*S p-6) with (18*p+12) by lia.
 replace ((18*p+12)*(4*q)) with (72*(p*q)+48*q) by ring.
 replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma ar3 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(37*(4*(p*q))+15*c+13-16*(4*q)+(2*1+4*(2*(4*q)))) <= 37*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma ar4 p q : 1<=p -> 16<=q -> 0+8*q+(18*(4*(p*q))-8*(4*q)+(0+4*(4*q))) <= 18*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Local Close Scope nat_scope.
Lemma slack_one J j : (j<J)%nat ->
 let l:=lamT (S (S (S j))) in let l1:=lamT (S (S (S (S j)))) in
 8192*l^8*(1*cfL l1 (UfG J (S j)) (KfG J (S j)))<=BfG J j /\
 8192*l^8*(BfG J (S j)*cfL l1 4 1)<=BfG J j.
Proof.
 intros Hj l l1.
 pose proof (lin3h41_four.lam_low (S (S (S j)))) as L. pose proof (lin3h41_four.lam_low (S (S (S (S j))))) as L1.
 fold l in L. fold l1 in L1.
 assert (C13:P2 13 0 8192) by (apply p2_const;change (Z.of_nat 13) with 13;lia).
 pose proof (p2_pow 8 _ _ _ (lam_p2w (S (S j)))) as E8. change (Z.of_nat 8) with 8 in E8. fold l in E8.
 pose proof (lam_p2w (S (S (S j)))) as P1. fold l1 in P1.
 set (c:=(J-S j)%nat). assert (EJ:J=(S j+c)%nat) by (unfold c;lia).
 assert (E1:(4^(S (S J))=4*(4^c*4^(S (S j))))%nat).
 { rewrite EJ. replace (S (S (S j+c))) with (S (c+S (S j))) by lia. rewrite Nat.pow_succ_r',Nat.pow_add_r. reflexivity. }
 assert (E2:(4^(J-j)=4*4^c)%nat) by (replace (J-j)%nat with (S c) by lia;apply Nat.pow_succ_r').
 assert (E3:(4^(S (S (S j)))=4*4^(S (S j)))%nat) by apply Nat.pow_succ_r'.
 assert (E4:(4^(J-S j)=4^c)%nat) by reflexivity.
 assert (Q16:(16<=4^(S (S j)))%nat).
 { rewrite !Nat.pow_succ_r'. pose proof (pow4_one j). lia. }
 pose proof (pow4_one c) as P1c.
 split.
 - assert (HK:(KfG J (S j)<=UfG J (S j))%nat) by (unfold KfG,UfG;rewrite E4;lia).
   pose proof (p2_cf _ _ l1 (UfG J (S j)) (KfG J (S j)) ltac:(lia) P1 HK) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ p2_one F)) as X.
   unfold BfG. apply (p2_under _ _ (AxG J j) (BxG J j) _ X).
   + unfold AxG,UfG,KfG. rewrite E1,E3,E4. replace (J-j)%nat with (S c) by lia. exact (ar1 _ _ c P1c Q16).
   + unfold BxG,UfG. rewrite E1,E3,E4. exact (ar2 _ _ P1c Q16).
 - pose proof (p2_cf _ _ l1 4 1 ltac:(lia) P1 ltac:(lia)) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ (bf_p2 J (S j)) F)) as X.
   unfold BfG at 2. apply (p2_under _ _ (AxG J j) (BxG J j) _ X).
   + unfold AxG. rewrite E1,E3. replace (J-j)%nat with (S c) by lia. replace (J-S j)%nat with c by reflexivity.
     exact (ar3 _ _ c P1c Q16).
   + unfold BxG. rewrite E1,E3. exact (ar4 _ _ P1c Q16).
Qed.
Lemma row_lam ka cl h0 kc0 jc0 kk0 fa fb fw j :
 dlam (rowT ka 2 cl h0 kc0 jc0 kk0 fa fb fw j)=lamT (S (S (S j))).
Proof. destruct j;reflexivity. Qed.
Theorem step_ok ka cl h0 kc0 jc0 kk0 fa fb fw J j : (j<J)%nat ->
 stepOK ka 2 cl h0 kc0 jc0 kk0 fa fb fw (UfG J) (KfG J) (BfG J) j.
Proof.
 intro Hj. unfold stepOK. rewrite !row_lam.
 destruct (slack_one J j Hj) as (S1 & S2).
 pose proof (pow4_one (J-S j)) as P1c.
 assert (E2:(4^(J-j)=4*4^(J-S j))%nat) by (replace (J-j)%nat with (S (J-S j)) by lia;apply Nat.pow_succ_r').
 split;[unfold KfG,UfG;lia|]. split;[unfold UfG;lia|]. split;[unfold KfG;lia|].
 split;[unfold UfG;rewrite E2;lia|]. split;[unfold UfG,KfG;rewrite E2;lia|].
 split;[exact (bf_one J (S j))|]. exact (conj S1 S2).
Qed.
