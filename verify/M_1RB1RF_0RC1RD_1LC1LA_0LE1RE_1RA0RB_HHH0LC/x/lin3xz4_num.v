(* lin3xz4_num (stage lin3xz4): A ROW IS NEVER PRICED NEAR ITS TOLL.  Row j of level k, j + 5 <= k (deck rD k j, date rU k j, price k j), floor fr k j = 8 (k + j) + 72:
     row_floor     : lin3xx3_fit.floorOK P (fr k j): 4^fr is above the cost of every register the walk meets;
     row_far       : 3 price + (Wd - 9 P - 20) = 3 toll modulo 2^(16 (k + j + 10)) and is not equal (modulo 3), so the distance |toll - price| is above 8 L_fr;
     row_under     : price < toll gives price + 8 L_fr <= toll.  No level cap, no width, no test. *)
From L3 Require lin3xy4_adic lin3xy4_law lin3xw7_ready lin3xx3_fit lin3xw8b_num lin3xu0_row lin3xx0_root lin3b1_jump lin3e17_law lin3h78_wide lin3e38_lvl lin3e35_kap lin3e83_law lin3e714_train lin3e570_row lin3e227_upper lin3e39_inst lin3ex5_tie.
From Coq Require Import Arith ZArith NArith Lia.
From L3 Require Import lin3e41_tow lin3e20_zone lin3xv6_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation LpN := lin3b1_jump.LpN.
Definition fr (k j:nat) : nat := 8*(k+j)+72.
Lemma div_gap (D z:Z) : (0<D)%Z -> (D | z)%Z -> z<>0%Z -> (D<=Z.abs z)%Z.
Proof. intros P (q & ->) N. rewrite Z.abs_mul,(Z.abs_eq D) by lia. assert (q<>0)%Z by (intros ->;lia). assert (1<=Z.abs q)%Z by lia. nia. Qed.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation u := (rU k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (lin3e570_row.rowPrice (rD k j) (rR k j) (rU k j)).
Local Notation a0 := (Z.of_nat k+Z.of_nat j+10)%Z.
Local Notation Ww := (lin3xy4_adic.Wd k (S j)).
Lemma size_eq : P=lin3e38_lvl.PL k (S (S j)). Proof. exact (lin3xu0_row.row_size k j K J). Qed.
Lemma row_big : (100*(Z.of_nat k+Z.of_nat j)<=Z.of_nat P)%Z.
Proof.
 rewrite size_eq. pose proof (lin3xy4_adic.size_at k (S (S j)) ltac:(lia)) as E.
 assert (G:forall q,(50*(Z.of_nat q+7)<=4^(Z.of_nat q+7))%Z).
 { induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+7)%Z with (Z.succ (Z.of_nat q+7)) by lia. rewrite Z.pow_succ_r by lia. lia. }
 specialize (G (k-7)). replace (Z.of_nat (k-7)+7)%Z with (Z.of_nat k) in G by lia.
 assert (F:(16<=4^Z.of_nat (S (S j)))%Z) by (change 16%Z with (4^2)%Z;apply Z.pow_le_mono_r;lia).
 assert (M:(16*(46*4^Z.of_nat k-8)<=4^Z.of_nat (S (S j))*(46*4^Z.of_nat k-8))%Z) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma room_pk : (16*a0<=lin3e83_law.pK k)%Z.
Proof.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0)%Z with 1%Z in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 assert (G:forall q,(50*(Z.of_nat q+7)<=4^(Z.of_nat q+7))%Z).
 { induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+7)%Z with (Z.succ (Z.of_nat q+7)) by lia. rewrite Z.pow_succ_r by lia. lia. }
 specialize (G (k-7)). replace (Z.of_nat (k-7)+7)%Z with (Z.of_nat k) in G by lia. lia.
Qed.
Lemma date_far : (a0<=2^Z.of_nat (S j)*Z.of_nat (u-u/2))%Z.
Proof.
 pose proof (lin3xw7_ready.floor52 k (k-7) j ltac:(lia) J5) as F.
 assert (D1:23*4^(k-5-j)<=u-u/2) by (pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate));pose proof (Nat.div_mod_eq u 2);lia).
 set (a:=k-5-j) in *.
 assert (G:(a0<=2^Z.of_nat (S j)*(23*Z.of_nat (4^a)))%Z).
 { assert (E1:(Z.of_nat j+1<=2^Z.of_nat j)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
   assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+j) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (E4:(2^Z.of_nat j*1<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
 assert (Tj:(0<=2^Z.of_nat (S j))%Z) by (apply Z.pow_nonneg;lia).
 eapply Z.le_trans;[exact G|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma price_adic : (2^(16*a0) | y-lin3e39_inst.cT k (S j))%Z.
Proof.
 pose proof date_far as D1. pose proof room_pk as R. pose proof (Nat.Div0.mul_div_le u 2) as H2.
 refine (lin3xy4_adic.row_two_adic k j u (u/2) a0 (16*a0) K J _ _ R _);lia.
Qed.
Lemma cone : (exists w,0<=w /\ Ww=3*w)%Z /\ (19*Z.of_nat P<=Ww)%Z /\ (Ww<=Z.of_nat P*Z.of_nat P)%Z /\ (1000<=Z.of_nat P)%Z.
Proof. rewrite size_eq. exact (lin3xy4_adic.wd_cone k K (S j)). Qed.
Theorem row_floor : lin3xx3_fit.floorOK P (fr k j).
Proof.
 pose proof cone as (_ & _ & _ & P0). pose proof row_big as RB. pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. rewrite <-size_eq in Tp.
 split;[lia|]. split;[unfold fr;lia|]. split;[apply Nat.div_le_lower_bound;unfold fr;lia|].
 rewrite lin3e93_sweep.p4_eq,lin3xx0_root.pow4_two by lia. unfold lin3xw8b_num.thinF.
 set (p:=Z.of_nat P) in *. assert (Lm:Z.of_nat (lin3e714_train.limit P)=((4*p+16)^2)%Z) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia). rewrite Lm.
 assert (Pp:(1000*p<=p*p)%Z) by (apply Z.mul_le_mono_nonneg_r;lia). assert (S1:((4*p+16)^2+2<=17*p^2)%Z) by lia.
 assert (S2:(((4*p+16)^2+2)^4<=(17*p^2)^4)%Z) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:((17*p^2)^4=83521*p^8)%Z) by ring.
 set (e:=(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)%Z) in *. assert (E0:(0<=e)%Z) by (clear;unfold e;lia).
 assert (P8:(p^8<=2^(8*e))%Z) by (rewrite (Z.mul_comm 8),(Z.pow_mul_r 2 e 8 E0 ltac:(discriminate));apply Z.pow_le_mono_l;split;[lia|exact Tp]).
 assert (Tw:(2^(2*Z.of_nat (fr k j))=2^80*2^(8*e))%Z) by (clear -E0;rewrite <-Z.pow_add_r by lia;f_equal;unfold e,fr;lia).
 rewrite Tw. rewrite E8 in S2. revert S2 P8. clear. change (2^80)%Z with 1208925819614629174706176%Z. pose proof (Z.pow_nonneg 2 (8*e) ltac:(lia)) as N. revert N.
 generalize (((4*p+16)^2+2)^4)%Z (p^8)%Z (2^(8*e))%Z. intros. lia.
Qed.
(* THE DISTANCE TO THE TOLL *)
Theorem row_far : (8*Z.of_N (LpN (fr k j))<Z.abs (tollL P-y))%Z.
Proof.
 pose proof cone as ((w & W0 & Ew) & W1 & W2 & P0). pose proof price_adic as Dy. pose proof room_pk as R. pose proof row_big as RB.
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia)) as Fx0.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 specialize (Fx0 ltac:(lia) (S j)).
 pose proof (lin3h78_wide.toll_form P (proj1 (lin3xu0_row.row_reg k j K J))) as T.
 assert (Vx:(2^(16*a0) | 4^Z.of_nat P)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
 set (z:=(3*(tollL P-y)-(Ww-9*Z.of_nat P-20))%Z).
 assert (Dz:(2^(16*a0) | z)%Z).
 { replace z with (32*4^Z.of_nat P-3*(y-lin3e39_inst.cT k (S j))-(3*lin3e39_inst.cT k (S j)+Ww))%Z by (unfold z;lia).
   apply Z.divide_sub_r;[apply Z.divide_sub_r;[apply Z.divide_mul_r,Vx|apply Z.divide_mul_r,Dy]|exact Fx0]. }
 assert (Nz:z<>0%Z) by (unfold z;lia).
 pose proof (div_gap (2^(16*a0)) z ltac:(apply Z.pow_pos_nonneg;lia) Dz Nz) as G.
 pose proof (lin3e17_law.LpN_Z (fr k j)) as Lh. rewrite lin3xx0_root.pow4_two in Lh by lia.
 pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. rewrite <-size_eq in Tp. set (p:=Z.of_nat P) in *.
 set (e:=(Z.of_nat k+Z.of_nat j)%Z) in *.
 assert (E1:(2^(16*(e+10))=2^14*2^(16*e+146))%Z) by (rewrite <-Z.pow_add_r by lia;f_equal;unfold e;lia).
 assert (E2:(2^(2*Z.of_nat (S (fr k j)))=2^(16*e+146))%Z) by (f_equal;unfold e,fr;lia).
 assert (P2:(p*p<=2^(16*e+146))%Z).
 { transitivity (2^(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)*2^(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))%Z;[apply Z.mul_le_mono_nonneg;lia|].
   rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold e;lia. }
 rewrite E1 in G. rewrite E2 in Lh. change (2^14)%Z with 16384%Z in G. unfold z in G. revert G Lh P2 W1 W2 P0. generalize (2^(16*e+146))%Z (p*p)%Z. clear. intros. lia.
Qed.
Corollary row_under : (y<tollL P)%Z -> (y+8*Z.of_N (LpN (fr k j))<=tollL P)%Z.
Proof. intro L. pose proof row_far. lia. Qed.
End Row.
