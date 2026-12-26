From L3 Require lin3xt0_reg lin3xt0_fast lin3xt0_rows lin3xt0_num lin3xt0_knum lin3xs4_kid lin3xs4_reg lin3xe2_rows lin3xe2_reg lin3e221_loop lin3e653_start lin3e565_tail lin3e786_test lin3f27_link lin3w48_c_w12_level lin3w48_fast lin3y03_num lin3e83_law lin3e785_join lin3e756_wide lin3e699_guard lin3y03_level.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3w48_fast.
From L3 Require Import lin3xt0_rows lin3xt0_reg lin3xt0_knum.
Import ListNotations.
Local Open Scope nat_scope.
(* lin3xt0_kreg (stage lin3xt0): the ROWS PART of the child product (lin3xs4_kid.KidRows) from the regular tail test lin3xt0_reg.tailTT (fast copy lin3xt0_fast.tailF) with the kinds restricted to paid, met and tall:
   any level k=z+7, any margin 22..23 and any front behind row two, any bounds la, lb.  No checker for a whole child level is made here: a stop part and a head part of lin3xs4_kid complete it (product_kid / product_kid_occ). *)
Theorem kid_rows n z la lb mg fr U2 rows : let k:=level n in k=z+7 -> (Z.of_nat z+16<=1000000)%Z -> Z.of_nat (lin3e653_start.horizonX k)=U2 -> lin3e786_test.secondOK k=true -> (22<=mg<=23)%Z ->
 List.forallb (fun p=>kidKind (snd p)) rows=true -> tailTT k z (lin3y03_num.scaleT k) U2 fr rows=true -> lin3xs4_kid.KidRows n z la lb mg fr.
Proof.
 intros k Kz Zb E2 S2 Mg Kd T. assert (K:7<=k) by (clear - Kz;lia). pose proof (lin3y03_num.scale_ok k) as EX. unfold tailTT in T. destruct rows as [|[U3 k3] us];[discriminate T|]. cbv zeta in T.
 rewrite get_eq in T. rewrite (upTT_ext k (lin3y03_num.scaleT k) (getE k (lin3y03_num.scaleT k) (table k (lin3y03_num.scaleT k) (3+z))) (direct k (lin3y03_num.scaleT k)) (fun j=>get_eq k (lin3y03_num.scaleT k) (3+z) j)) in T.
 apply lin3xe2_num.both in T. destruct T as (T & Tu). apply lin3xe2_num.both in T. destruct T as (T & Te). apply lin3xe2_num.both in T. destruct T as (N9 & T3). apply Z.leb_le in N9.
 assert (EM:Z.of_nat (lin3e565_tail.thirdLength (lin3e653_start.horizonX k))=((U2-9)/4)%Z) by exact (lin3w48_c_w12_level.length_at _ _ E2 ltac:(clear - E2 N9;lia)).
 rewrite <-EM in T3,Te. set (X:=lin3y03_num.scaleT k) in *. set (M3:=Z.of_nat (lin3e565_tail.thirdLength (lin3e653_start.horizonX k))) in *.
 cbn [List.forallb snd] in Kd. apply Bool.andb_true_iff in Kd. destruct Kd as (K3 & Ku).
 assert (Kf:List.forallb (fun p=>kidKind (snd p)) (fillT (S z) ((U3-9)/4)%Z us)=true).
 { clear -Ku. revert us Ku. generalize ((U3-9)/4)%Z. induction (S z) as [|m IH];intros M us Ku;[reflexivity|]. destruct us as [|[U kd] us];cbn [fillT List.forallb snd] in *.
   - exact (IH _ nil eq_refl).
   - apply Bool.andb_true_iff in Ku. destruct Ku as (A & B). rewrite A. exact (IH _ us B). }
 assert (La:List.last (nextT fr U3 M3 k3::upFT (nextT fr U3 M3 k3) ((U3-9)/4) (fillT (S z) ((U3-9)/4)%Z us)) fr=lin3f27_link.F1).
 { pose proof (lin3xe2_reg.end_ok _ _ (fr,3) Te) as E. rewrite last_map in E. exact E. }
 assert (Kb:(Z.of_nat k<=1000000)%Z) by (clear - Kz Zb;lia).
 destruct (tail_rest k z X U3 k3 _ fr Kz Kb EX T3 (fillT_len _ _ _) Tu La) as (O & _).
 split;[exact (lin3xe2_rows.tail_entry k z Kz O)|]. split;[exact S2|]. intros hh cb Sz.
 exact (kid_rest la lb n z hh cb mg fr X U3 k3 _ Kz Kb EX Mg (proj2 (proj2 Sz)) K3 Kf T3 (fillT_len _ _ _) Tu La).
Qed.
(* the same from the fast copy *)
Theorem kid_rows_fast n z la lb mg fr U2 rows m : let k:=level n in let X:=lin3y03_num.scaleT k in k=z+7 -> (Z.of_nat z+16<=1000000)%Z -> Z.of_nat (lin3e653_start.horizonX k)=U2 -> lin3e786_test.secondOK k=true -> (22<=mg<=23)%Z ->
 List.forallb (fun p=>kidKind (snd p)) rows=true -> lin3xt0_fast.tailF k z X U2 fr (lin3xt5_tab.okL k X)
  (lin3xt5_tab.ltab lin3xt5_base.pp lin3xt5_base.a1v lin3xt5_base.m1v lin3xt5_base.b1v lin3xt5_base.n1v lin3xt5_base.m2v lin3xt5_base.n2v k X m) rows=true -> lin3xs4_kid.KidRows n z la lb mg fr.
Proof. intros k X Kz Zb E2 S2 Mg Kd T. unfold X in T. rewrite lin3xt0_fast.tailF_ok in T. exact (kid_rows n z la lb mg fr U2 rows Kz Zb E2 S2 Mg Kd T). Qed.
