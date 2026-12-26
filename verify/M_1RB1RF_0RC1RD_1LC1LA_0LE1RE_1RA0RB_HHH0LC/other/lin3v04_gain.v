From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_sz lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place lin3e722_cap lin3e722_gap lin3e105_skel lin3e92_inv lin3e92_crossz lin3e35_wok lin3f14_gap lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e83_law lin3e220_merge lin3e220_choice lin3e701_range lin3e93_sweep.
Local Open Scope Z_scope.
Theorem gain_res k i t :
 (3<=k)%nat -> valOKh k i (2+t) -> capK k<=tokJ k i (2+t) ->
 let g:=N.of_nat (countM k i (2+t)+3) in
 rN g=3%nat /\ Z.of_N g=gainM k i (2+t) /\
 (15*deficit k i (2+t)<=352*4^Z.of_nat (PK k) -> Z.of_N g<=64*p4 (upperP k)).
Proof.
 intros K Vh C g.
 destruct (remT_range k K i (2+t) ltac:(lia) (valOKh_exp k K _ _ Vh) C) as (A1 & _).
 pose proof (remT_resH k K i (2+t) ltac:(lia) Vh) as Rs.
 pose proof (clK_m4 k K) as Cm.
 unfold deficit. set (x:=remT k i (2+t)) in *.
 assert (X0:0<=x) by lia.
 assert (X4:x mod 4=1).
 { pose proof (Z.div_mod x (mZ (hK k)) ltac:(pose proof (mZ_pos (hK k));lia)) as Dm.
   rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by lia.
   clear - Cm Dm. lia. }
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (proj1 R) as L. pose proof (A_big _ L) as A.
 pose proof (OGPE_R _ L) as OP. pose proof (og_full _ R) as OG. cbv zeta in OG.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;lia).
 assert (Md:exists w,Z.of_nat (PK k)=4*w).
 { apply Nat.mod_divide in M;[|lia]. destruct M as [w E]. exists (Z.of_nat w). lia. }
 pose proof (paid_space (PK k) ltac:(destruct L;lia)) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 assert (Eg:Z.of_N g=gainM k i (2+t)).
 { unfold g,countM,gainM. fold x.
   assert (0<=4^Z.of_nat (PK k)*x) by (apply Z.mul_nonneg_nonneg;lia).
   assert (0<=4^Z.of_nat (PK k)*4^Z.of_nat (PK k)) by (apply Z.mul_nonneg_nonneg;lia). lia. }
 split;[|split;[exact Eg|]].
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
   rewrite Eg. unfold gainM. fold x. change (Z.of_nat 3) with 3.
   destruct Md as [w Md].
   set (E:=PEc (S (PK k)) (KR (PK k)) true) in *. set (Av:=4^Z.of_nat (PK k)) in *.
   set (L0:=Z.of_N (LpN (PK k))) in *. set (O:=OGc (S (PK k)) (KR (PK k)) true) in *.
   pose proof (Z.div_mod E 4 ltac:(lia)) as D1. pose proof (Z.div_mod x 4 ltac:(lia)) as D2.
   rewrite Pd in D1. rewrite X4 in D2.
   replace ((128*Av+1)*x+O) with (3+(32*(Av*x)+x/4+E/4+2*L0+11*w+10)*4) by lia.
   rewrite Z.mod_add by lia. reflexivity.
 - intro Hd. rewrite Eg. unfold gainM. fold x.
   set (Av:=4^Z.of_nat (PK k)) in *. set (O:=OGc (S (PK k)) (KR (PK k)) true) in *.
   assert (H1:Av*(15*(4*x))<=Av*(352*Av)) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (H2:x<=Av*Av) by nia.
   lia.
Qed.
