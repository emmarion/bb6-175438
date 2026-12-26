From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e252_link lin3e252_amount lin3e252_range lin3e252_poly lin3e39_inst lin3e39_link lin3e40_w4.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shift4 ka n := Nat.iter n (scG (lamT 2) ((kapT ka 2))).
Definition origin4 ka n := Nat.iter n (next4 ka).
Lemma budget_next4 ka u : (3<=ka)%nat ->
 budget4 ka (next4 ka u)=scG (lamT 2) ((kapT ka 2)) (budget4 ka u).
Proof.
 intro K. apply (proj2 (vL_aff (lamT 2) (lamT_ge 2) _ _ _)).
 rewrite !fourth_factor by exact K.
 unfold next4. rewrite vL_T4G,<-lam4_eq.
 rewrite !Z.mul_assoc,(Z.mul_comm _ (lamT 2)),Z.mul_assoc. reflexivity.
Qed.
Local Opaque budget4 next4 scG kapT.
Lemma budget_shift4 ka n u : (3<=ka)%nat ->
 budget4 ka (origin4 ka n u)=shift4 ka n (budget4 ka u).
Proof.
 intro K. unfold origin4,shift4. induction n as [|n IH];[reflexivity|].
 change (budget4 ka (next4 ka (Nat.iter n (next4 ka) u)) =
   scG (lamT 2) ((kapT ka 2)) (Nat.iter n (scG (lamT 2) ((kapT ka 2))) (budget4 ka u))).
 rewrite (budget_next4 _ _ K). exact (f_equal _ IH).
Qed.
Lemma scaled_origin4 ka n u :
 vL lam3 (kap3K ka) (origin4 ka n u)=(lamT 2)^Z.of_nat n*vL lam3 (kap3K ka) u.
Proof.
 unfold origin4. induction n as [|n IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL lam3 (kap3K ka) (T4G lam3 (kap3K ka) (Nat.iter n (next4 ka) u)) =
     (lamT 2)^Z.of_nat (S n)*vL lam3 (kap3K ka) u).
   rewrite vL_T4G,<-lam4_eq,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma scale_price4 n : lamT 2^Z.of_nat n<=lam3^Z.of_nat (5*n).
Proof.
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
 apply Z.pow_le_mono_l. rewrite lam4_eq. unfold lamNext,muL. rewrite lam3_num. lia.
Qed.
