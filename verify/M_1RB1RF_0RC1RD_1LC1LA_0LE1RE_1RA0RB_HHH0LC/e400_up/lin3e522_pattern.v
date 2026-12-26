From L3 Require lin3b1_jump lin3e0_fastphi lin3e15_cross lin3e15_ucls lin3e27_merge lin3e28_merge lin3e32_merge lin3e40_cross lin3e40_lvg lin3e503_direct lin3e8_arith lin3e9_inv lin3e9_unit lin3r13_psi lin3s3_fdesc lin3s7_blk lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e27_merge lin3e28_merge lin3e32_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e15_ucls.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR OGc PEc lin3e16_child.FF psi lin3e27_law.CD.
From L3 Require Import lin3e15_cross lin3e40_cross lin3e40_lvg lin3e503_direct.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Section Useful.
Variable P : nat.
Hypothesis HP : (4 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Lemma any_pattern cl k h c d : ClsOb cl ->
 (0<=d)%Z -> LandG cl P (Z.to_N d) -> (4096<=L6)%N ->
 (0<=D0+4*d<=4^Z.of_nat P)%Z -> (d mod 4^Z.of_nat (S h)=c)%Z ->
 mwin false P k h (Z.to_N ((D0+4*c) mod 4^Z.of_nat (S (S h))))=true ->
 merge_test P D0 d.
Proof.
 intros (OK & Run & Ecl) Pos Land Wide Hband Hres Win.
 set (G:=(Z.to_N d+bOf (S P) 0)%N).
 assert (E:(Z.of_N G-Z.of_N (bOf (S P) 0)=d)%Z) by (unfold G;lia).
 assert (HCZ:CrossG [cl] P (Z.of_N G-Z.of_N (bOf (S P) 0)) ([]++[L6])).
 { rewrite E. split;[exact Pos|]. split;[exists cl;split;[left;reflexivity|exact Land]|exact (conj Wide I)]. }
 destruct (crossU_last cl P [] L6 0 0 G OK Run ltac:(lia) ltac:(lia) (N.le_0_l _) HCZ)
   as (Bs & s1 & n1 & HX & Hs1 & ERe & EU & EBl).
 cbv zeta in ERe,EU. cbn [map rAt] in ERe,EU.
 rewrite E,<-HK in ERe,EU.
 assert (HL6:(126<=6*LpN P)%N) by (clear - HP;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia). assert (EL6 : L6 = (6 * LpN P)%N) by (unfold L6; rewrite lin3e0_fastphi.LpF_eq; reflexivity).
  unfold gz in ERe.
  assert (Hb : (Z.of_N (bOf q s1) + (6 * Z.of_N (LpN P) - 4 - Z.of_N (L6 - ue cl)) = K - 4 * d)%Z).
  { unfold q. revert ERe. rewrite EL6. generalize (bOf (S P) s1). revert HL6. generalize (LpN P). clear. intros. lia. }
  assert (Hhb : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < Z.of_N (bOf q s1))%Z).
  { revert Ecl Hhbc Hband Hb. rewrite EL6. revert HL6.
    generalize (ue cl), (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q))%Z,
      (4 ^ Z.of_nat P)%Z, D0, K, (bOf q s1), (LpN P). clear. intros. lia. }
  assert (HG6 : (6 <= L6 - ue cl)%N) by (rewrite EL6; clear - Ecl HL6; lia).
 apply (proj1 (paid_test P s1 n1 (L6-ue cl) K d D0 HP Hs1 HG6 HD Hb Hhb)).
 assert (B:(0<=2*4^Z.of_nat (S P)-(K+Cw q true)+Z.of_N (6*LpN P-6)+4*d<=4^Z.of_nat P)%Z)
   by (rewrite <-HD;exact Hband).
 rewrite HD in Win.
 destruct (mergeG_trail false P k h s1 n1 (L6-ue cl) K d c Hs1 HG6 Hb EU Hhb B Hres Win)
    as (pe & u & m & M & _).
 exists pe,u,m. exact M.
Qed.
End Useful.
